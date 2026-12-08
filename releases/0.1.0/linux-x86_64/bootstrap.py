"""Bootstrap the ontology runtime from a verified release manifest.

This module is two things at once. As ``ontology_graph.bootstrap`` it is the
controller the project's tests import. As the versioned ``bootstrap.py``
release artifact it is executed by the uv-managed Python with ``-I`` before the
ontology wheel is installed, so it imports only the standard library.

Its rules come from the change specification: the install target is explicit,
the platform is preflighted, every executed or installed artifact is pinned by
SHA-256, only prebuilt wheels from one local wheelhouse are installed, the
environment is created in its final version directory, and ``current`` is
switched atomically only after the candidate passes an isolated health check.
Nothing outside the target runtime and the user-level entry is written.
"""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import hashlib
import json
import os
import re
import secrets
import shlex
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any, Callable, Iterable

PROTOCOL_VERSION = 1
MANIFEST_FORMAT_VERSION = 1
BOOTSTRAP_FORMAT_VERSION = 1
LOCK_PROTOCOL_VERSION = 1
TRANSACTION_FORMAT_VERSION = 1
TRANSACTION_NAME = "install-transaction.json"

DEFAULT_MANIFEST_URL = "https://ontology.fatehome.net/releases/stable.json"

RESULT_STATUSES = {"completed", "unchanged", "failed"}
UNKNOWN_RESULT_TEXT = (
    "Ontology install result could not be confirmed\n"
    "  The bootstrap controller returned a result this installer cannot read.\n"
    "  No rollback or environment change was attempted.\n"
    "  Check the installer output and retry the install command.\n"
)

PROJECT_RUNTIME = Path(".ontology") / "runtime"
USER_RUNTIME = Path(".local") / "share" / "ontology"
USER_BIN = Path(".local") / "bin"
ENTRY_NAME = "ontology"

OWNED_TOP_LEVEL = {"current", "versions", "python", "tmp", "install.lock"}
VERSION_DIR_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._+-]*-[0-9a-f]{12}-[0-9a-z]+$")
VERSION_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._+-]*$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
CONTROL_RE = re.compile(r"[\x00-\x1f\x7f]")
NUMBER_VERSION_RE = re.compile(r"^[0-9]+(?:\.[0-9]+)*$")
LOCK_SPEC_RE = re.compile(
    r"^(?P<name>[A-Za-z0-9](?:[A-Za-z0-9._-]*[A-Za-z0-9])?)"
    r"==(?P<version>[A-Za-z0-9][A-Za-z0-9.+!_-]*)$")
LOCK_HASH_RE = re.compile(r"^--hash=sha256:(?P<digest>[0-9a-f]{64})$")

LOOPBACK_HOSTS = {"127.0.0.1", "::1", "localhost"}

#: The release table that ``install.sh`` embeds. The Python side keeps the same
#: floor so a manifest can never weaken it.
SUPPORTED_PLATFORMS = {
    "linux-x86_64": {"system": "Linux", "machine": "x86_64",
                     "minimumSystem": {"glibc": "2.27"}},
    "darwin-arm64": {"system": "Darwin", "machine": "arm64",
                     "minimumSystem": {"macos": "11.0"}},
    "darwin-x86_64": {"system": "Darwin", "machine": "x86_64",
                      "minimumSystem": {"macos": "10.9"}},
}

MANIFEST_KEYS = {"formatVersion", "distributionVersion", "uvVersion",
                 "pythonVersion", "platforms"}
PLATFORM_KEYS = {"minimumSystem", "uvArchive", "wheelhouse", "requirementsLock"}
RESOURCE_KEYS = {"url", "sha256"}
MINIMUM_KEYS = {"glibc", "macos"}
BOOTSTRAP_KEYS = {"formatVersion", "uvVersion", "pythonVersion", "controller",
                  "platforms"}
BOOTSTRAP_PLATFORM_KEYS = {"minimumSystem", "uvArchive", "uvBinary"}
LOCK_ENTRY_LIMIT = 1000


class BootstrapError(Exception):
    """A bootstrap step refused or failed; ``code`` is the stable identifier."""

    def __init__(self, code: str, message: str, details: dict[str, Any] | None = None,
                 exit_code: int = 1):
        super().__init__(message)
        self.code = code
        self.message = message
        self.details = dict(details or {})
        self.exit_code = exit_code

    def payload(self) -> dict[str, Any]:
        return {"code": self.code, "message": self.message, "details": self.details}


class InstallResultUnknown(Exception):
    """The captured controller result cannot be read without guessing."""


class InstallInterrupted(SystemExit):
    """A handled SIGTERM after the transaction guard ran.

    ``bootstrap_state`` tells the controller entry whether the interrupted
    transaction had already passed its commit point, so the result can report
    ``committed`` honestly instead of looking like an ordinary controller
    failure.
    """

    def __init__(self, signum: int, state: dict):
        super().__init__(128 + signum)
        self.signum = signum
        self.bootstrap_state = dict(state)


@dataclasses.dataclass(frozen=True)
class Platform:
    key: str
    system: str
    machine: str
    os_version: str
    minimum_system: dict[str, str]

    @property
    def family(self) -> str:
        return "glibc" if self.system == "Linux" else "macos"


@dataclasses.dataclass(frozen=True)
class Target:
    source: str          # user / project
    root: Path           # install root (home or project root)
    runtime: Path        # runtime directory
    entry: Path          # user bin entry, or runtime/current/bin/ontology


@dataclasses.dataclass(frozen=True)
class LockEntry:
    name: str
    version: str
    hashes: tuple[str, ...]


# ---------------------------------------------------------------------------
# small shared helpers


def _invalid(code: str, message: str, **details: Any) -> BootstrapError:
    return BootstrapError(code, message, details)


def _is_int(value: Any) -> bool:
    return type(value) is int


def _require_object(value: Any, label: str, code: str = "MANIFEST_INVALID") -> dict:
    if not isinstance(value, dict):
        raise _invalid(code, f"{label} must be a JSON object", field=label)
    return value


def _require_string(value: Any, label: str, code: str = "MANIFEST_INVALID") -> str:
    if not isinstance(value, str) or not value.strip():
        raise _invalid(code, f"{label} must be a non-empty string", field=label)
    if CONTROL_RE.search(value):
        raise _invalid(code, f"{label} contains control characters", field=label)
    return value


def _require_exact_keys(document: dict, allowed: set[str], label: str,
                        code: str = "MANIFEST_INVALID") -> None:
    extra = sorted(set(document) - allowed)
    missing = sorted(allowed - set(document))
    if extra or missing:
        raise _invalid(code, f"{label} has unexpected or missing fields",
                       field=label, extra=extra, missing=missing)


def _require_sha256(value: Any, label: str, code: str = "MANIFEST_INVALID") -> str:
    text = _require_string(value, label, code).lower()
    if not SHA256_RE.fullmatch(text):
        raise _invalid(code, f"{label} must be a 64-character SHA-256", field=label)
    return text


def version_tuple(value: str) -> tuple[int, ...]:
    """A dotted numeric version as a comparable tuple, with trailing zeros kept."""
    if not NUMBER_VERSION_RE.fullmatch(value):
        raise _invalid("VERSION_INVALID", f"not a dotted numeric version: {value!r}",
                       version=value)
    return tuple(int(part) for part in value.split("."))


def version_at_least(actual: str, minimum: str) -> bool:
    left, right = version_tuple(actual), version_tuple(minimum)
    width = max(len(left), len(right))
    return left + (0,) * (width - len(left)) >= right + (0,) * (width - len(right))


# ---------------------------------------------------------------------------
# trust and platform


def _loopback_host(host: str | None) -> bool:
    if not host:
        return False
    if host in LOOPBACK_HOSTS:
        return True
    try:
        import ipaddress
        return ipaddress.ip_address(host).is_loopback
    except ValueError:
        return False


def check_url(url: str, test_mode: bool = False) -> str:
    """An install resource URL: HTTPS, or loopback HTTP only with the test switch."""
    if not isinstance(url, str) or not url.strip():
        raise _invalid("MANIFEST_INVALID", "resource URL must be a non-empty string")
    if CONTROL_RE.search(url):
        raise _invalid("MANIFEST_INVALID", "resource URL contains control characters")
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme not in {"https", "http"}:
        raise _invalid("MANIFEST_INVALID", f"unsupported resource URL scheme: {parsed.scheme!r}",
                       url=url)
    if parsed.username is not None or parsed.password is not None:
        raise _invalid("MANIFEST_INVALID", "resource URL must not contain credentials", url=url)
    if parsed.fragment:
        raise _invalid("MANIFEST_INVALID", "resource URL must not contain a fragment", url=url)
    if not parsed.hostname:
        raise _invalid("MANIFEST_INVALID", "resource URL has no host", url=url)
    if parsed.scheme == "http":
        if not test_mode:
            raise _invalid("MANIFEST_INVALID", "resource URL must use HTTPS", url=url)
        if not _loopback_host(parsed.hostname):
            raise _invalid("MANIFEST_INVALID", "plain HTTP is allowed only for loopback",
                           url=url)
    return url


def detect_platform(*, system: str | None = None, machine: str | None = None,
                    libc_version: tuple[str, str] | None = None,
                    macos_version: str | None = None) -> Platform:
    """The supported platform this host is, or an ``UNSUPPORTED_PLATFORM`` error."""
    import platform as platform_module

    system = system if system is not None else platform_module.system()
    machine = machine if machine is not None else platform_module.machine()
    machine = {"amd64": "x86_64", "aarch64": "arm64"}.get(machine.lower(), machine.lower())
    if system == "Linux":
        libc_version = libc_version if libc_version is not None else platform_module.libc_ver()
        name, version = libc_version
        if name != "glibc" or not version:
            raise _invalid("UNSUPPORTED_PLATFORM",
                           "Linux support requires glibc; musl and other libc are unsupported",
                           system=system, libc=list(libc_version))
        minimum = SUPPORTED_PLATFORMS["linux-x86_64"]["minimumSystem"]
        if machine != "x86_64":
            raise _invalid("UNSUPPORTED_PLATFORM",
                           f"unsupported Linux architecture: {machine}",
                           system=system, machine=machine)
        if not version_at_least(version, minimum["glibc"]):
            raise _invalid("UNSUPPORTED_PLATFORM",
                           f"glibc {version} is below the required {minimum['glibc']}",
                           system=system, glibc=version)
        return Platform("linux-x86_64", system, machine, version, dict(minimum))
    if system == "Darwin":
        if machine not in {"arm64", "x86_64"}:
            raise _invalid("UNSUPPORTED_PLATFORM",
                           f"unsupported macOS architecture: {machine}",
                           system=system, machine=machine)
        key = "darwin-arm64" if machine == "arm64" else "darwin-x86_64"
        minimum = SUPPORTED_PLATFORMS[key]["minimumSystem"]
        macos_version = macos_version if macos_version is not None else platform_module.mac_ver()[0]
        if not macos_version:
            raise _invalid("UNSUPPORTED_PLATFORM", "cannot determine the macOS version",
                           system=system, machine=machine)
        if not version_at_least(macos_version, minimum["macos"]):
            raise _invalid("UNSUPPORTED_PLATFORM",
                           f"macOS {macos_version} is below the required {minimum['macos']}",
                           system=system, macos=macos_version)
        return Platform(key, system, machine, macos_version, dict(minimum))
    raise _invalid("UNSUPPORTED_PLATFORM", f"unsupported operating system: {system}",
                   system=system, machine=machine)


def check_minimum_system(platform: Platform, minimum: dict[str, str]) -> None:
    """A manifest minimum may be stricter than the release floor, never weaker."""
    if not isinstance(minimum, dict) or set(minimum) != {platform.family}:
        raise _invalid("MANIFEST_INVALID",
                       f"minimumSystem must declare exactly {platform.family!r}",
                       minimum=minimum)
    value = _require_string(minimum[platform.family], "minimumSystem")
    try:
        version_tuple(value)
    except BootstrapError as exc:
        raise _invalid("MANIFEST_INVALID", f"minimumSystem is not a numeric version: {value!r}",
                       minimum=minimum) from exc
    floor = platform.minimum_system[platform.family]
    if not version_at_least(value, floor):
        raise _invalid("MANIFEST_INVALID",
                       f"minimumSystem {value} is weaker than the release floor {floor}",
                       minimum=minimum, floor=floor)
    if not version_at_least(platform.os_version, value):
        raise _invalid("UNSUPPORTED_PLATFORM",
                       f"{platform.family} {platform.os_version} is below the manifest "
                       f"minimum {value}", system=platform.system, minimum=value)


# ---------------------------------------------------------------------------
# target


def _validate_no_symlink_components(path: Path, label: str) -> None:
    current = path
    while True:
        if os.path.lexists(current):
            if os.path.islink(current):
                raise _invalid("TARGET_LINK_CONFLICT",
                               f"{label} path component is a symlink: {current}",
                               path=str(current), component=str(current), target=label)
            if not os.path.isdir(current):
                raise _invalid("TARGET_NOT_DIRECTORY",
                               f"{label} path component is not a directory: {current}",
                               path=str(current), component=str(current), target=label)
        if current.parent == current:
            return
        current = current.parent


def resolve_target(*, env: dict[str, str] | None = None, cwd: Path | None = None,
                   home: Path | None = None) -> Target:
    """Resolve ``ONTOLOGY`` or the user home; an empty or unusable target is refused."""
    environment = dict(os.environ if env is None else env)
    cwd = Path(cwd) if cwd is not None else Path.cwd()
    home = Path(home) if home is not None else Path.home()
    if "ONTOLOGY" in environment:
        value = environment["ONTOLOGY"]
        if not isinstance(value, str) or not value:
            raise _invalid("TARGET_INVALID", "ONTOLOGY is set but empty")
        if CONTROL_RE.search(value):
            raise _invalid("TARGET_INVALID", "ONTOLOGY contains control characters")
        path = Path(value)
        if not path.is_absolute():
            path = cwd / path
        root = Path(os.path.normpath(str(path)))
        if str(root) == os.sep:
            raise _invalid("TARGET_INVALID", "the installation root cannot be /")
        if CONTROL_RE.search(str(root)):
            raise _invalid("TARGET_INVALID", "the installation root contains control characters")
        runtime = root / PROJECT_RUNTIME
        entry = runtime / "current" / "bin" / ENTRY_NAME
        _validate_no_symlink_components(runtime, "runtime")
        return Target(source="project", root=root, runtime=runtime, entry=entry)
    if str(home) in {"", "."}:
        raise _invalid("TARGET_INVALID", "HOME is not set and ONTOLOGY is not set")
    if CONTROL_RE.search(str(home)):
        raise _invalid("TARGET_INVALID", "HOME contains control characters")
    runtime = home / USER_RUNTIME
    entry_dir = home / USER_BIN
    _validate_no_symlink_components(runtime, "runtime")
    _validate_no_symlink_components(entry_dir, "entry directory")
    return Target(source="user", root=home, runtime=runtime,
                  entry=entry_dir / ENTRY_NAME)


# ---------------------------------------------------------------------------
# manifest and bootstrap table


def _validate_resource(document: Any, label: str, test_mode: bool) -> dict:
    resource = _require_object(document, label)
    _require_exact_keys(resource, RESOURCE_KEYS, label)
    url = check_url(_require_string(resource["url"], f"{label}.url"), test_mode)
    digest = _require_sha256(resource["sha256"], f"{label}.sha256")
    return {"url": url, "sha256": digest}


def _validate_minimum(document: Any, platform_key: str, label: str) -> dict[str, str]:
    minimum = _require_object(document, label)
    expected = "glibc" if platform_key.startswith("linux-") else "macos"
    if set(minimum) != {expected}:
        raise _invalid("MANIFEST_INVALID",
                       f"{label} must declare exactly {expected!r}", field=label,
                       minimum=minimum)
    value = _require_string(minimum[expected], f"{label}.{expected}")
    try:
        version_tuple(value)
    except BootstrapError as exc:
        raise _invalid("MANIFEST_INVALID", f"{label} is not a numeric version", field=label,
                       minimum=minimum) from exc
    return {expected: value}


def validate_manifest(document: Any, platform_key: str, bootstrap_table: dict,
                      test_mode: bool = False) -> dict:
    """Validate a release manifest and return the requested platform entry."""
    manifest = _require_object(document, "manifest")
    _require_exact_keys(manifest, MANIFEST_KEYS, "manifest")
    format_version = manifest["formatVersion"]
    if not _is_int(format_version):
        raise _invalid("MANIFEST_INVALID", "manifest formatVersion must be an integer")
    if format_version > MANIFEST_FORMAT_VERSION:
        raise _invalid("MANIFEST_PROTOCOL_UNSUPPORTED",
                       f"manifest formatVersion {format_version} is newer than "
                       f"{MANIFEST_FORMAT_VERSION}", formatVersion=format_version)
    if format_version != MANIFEST_FORMAT_VERSION:
        raise _invalid("MANIFEST_INVALID", "manifest formatVersion must be 1",
                       formatVersion=format_version)
    distribution_version = _require_string(manifest["distributionVersion"],
                                           "manifest distributionVersion")
    if not VERSION_RE.fullmatch(distribution_version):
        raise _invalid("MANIFEST_INVALID", "distributionVersion contains a path separator",
                       distributionVersion=distribution_version)
    uv_version = _require_string(manifest["uvVersion"], "manifest uvVersion")
    python_version = _require_string(manifest["pythonVersion"], "manifest pythonVersion")
    if uv_version != bootstrap_table.get("uvVersion"):
        raise _invalid("MANIFEST_INVALID",
                       "manifest uvVersion differs from the bootstrap resource table",
                       manifest=uv_version, bootstrap=bootstrap_table.get("uvVersion"))
    if python_version != bootstrap_table.get("pythonVersion"):
        raise _invalid("MANIFEST_INVALID",
                       "manifest pythonVersion differs from the bootstrap resource table",
                       manifest=python_version, bootstrap=bootstrap_table.get("pythonVersion"))
    platforms = _require_object(manifest["platforms"], "manifest platforms")
    if not platforms:
        raise _invalid("MANIFEST_INVALID", "manifest declares no platforms")
    for key, entry in platforms.items():
        if key not in SUPPORTED_PLATFORMS:
            raise _invalid("MANIFEST_INVALID", f"unsupported platform in manifest: {key}",
                           platform=key)
        platform_entry = _require_object(entry, f"platforms.{key}")
        _require_exact_keys(platform_entry, PLATFORM_KEYS, f"platforms.{key}")
        _validate_minimum(platform_entry["minimumSystem"], key, f"platforms.{key}.minimumSystem")
        _validate_resource(platform_entry["uvArchive"], f"platforms.{key}.uvArchive", test_mode)
        _validate_resource(platform_entry["wheelhouse"], f"platforms.{key}.wheelhouse", test_mode)
        _validate_resource(platform_entry["requirementsLock"],
                           f"platforms.{key}.requirementsLock", test_mode)
    if platform_key not in platforms:
        raise _invalid("MANIFEST_INVALID", f"manifest has no resources for {platform_key}",
                       platform=platform_key, available=sorted(platforms))
    selected = platforms[platform_key]
    _validate_minimum(selected["minimumSystem"], platform_key,
                      f"platforms.{platform_key}.minimumSystem")
    boot_platform = (bootstrap_table.get("platforms") or {}).get(platform_key) or {}
    boot_uv = boot_platform.get("uvArchive")
    if boot_uv is not None and (selected["uvArchive"].get("url") != boot_uv.get("url")
                                or selected["uvArchive"].get("sha256", "").lower()
                                != str(boot_uv.get("sha256", "")).lower()):
        raise _invalid("MANIFEST_INVALID",
                       "manifest uvArchive differs from the bootstrap resource table",
                       platform=platform_key)
    minimum = selected["minimumSystem"]
    floor = boot_platform.get("minimumSystem") or SUPPORTED_PLATFORMS[platform_key]["minimumSystem"]
    family = "glibc" if platform_key.startswith("linux-") else "macos"
    if family in minimum and family in floor and not version_at_least(minimum[family], floor[family]):
        raise _invalid("MANIFEST_INVALID",
                       f"minimumSystem {minimum[family]} is weaker than the release floor "
                       f"{floor[family]}", platform=platform_key)
    return selected


def validate_bootstrap_resources(document: Any, test_mode: bool = False) -> dict:
    """The versioned table ``install.sh`` embeds: pinned uv, controller and floors."""
    table = _require_object(document, "bootstrap resources")
    _require_exact_keys(table, BOOTSTRAP_KEYS, "bootstrap resources")
    if not _is_int(table["formatVersion"]) or table["formatVersion"] != BOOTSTRAP_FORMAT_VERSION:
        raise _invalid("BOOTSTRAP_RESOURCES_INVALID", "bootstrap resources formatVersion must be 1")
    _require_string(table["uvVersion"], "bootstrap uvVersion")
    _require_string(table["pythonVersion"], "bootstrap pythonVersion")
    _validate_resource(table["controller"], "bootstrap controller", test_mode)
    platforms = _require_object(table["platforms"], "bootstrap platforms")
    if set(platforms) != set(SUPPORTED_PLATFORMS):
        raise _invalid("BOOTSTRAP_RESOURCES_INVALID",
                       "bootstrap resources must declare every supported platform",
                       platforms=sorted(platforms))
    for key, entry in platforms.items():
        platform_entry = _require_object(entry, f"bootstrap platforms.{key}",
                                         code="BOOTSTRAP_RESOURCES_INVALID")
        _require_exact_keys(platform_entry, BOOTSTRAP_PLATFORM_KEYS,
                            f"bootstrap platforms.{key}", code="BOOTSTRAP_RESOURCES_INVALID")
        minimum = _validate_minimum(platform_entry["minimumSystem"], key,
                                    f"bootstrap platforms.{key}.minimumSystem")
        floor = SUPPORTED_PLATFORMS[key]["minimumSystem"]
        family = "glibc" if key.startswith("linux-") else "macos"
        if not version_at_least(minimum[family], floor[family]):
            raise _invalid("BOOTSTRAP_RESOURCES_INVALID",
                           f"bootstrap minimum {minimum[family]} is weaker than the built-in "
                           f"floor {floor[family]}", platform=key)
        _validate_resource(platform_entry["uvArchive"],
                           f"bootstrap platforms.{key}.uvArchive", test_mode)
        binary = _require_object(platform_entry["uvBinary"],
                                 f"bootstrap platforms.{key}.uvBinary",
                                 code="BOOTSTRAP_RESOURCES_INVALID")
        _require_exact_keys(binary, {"sha256"}, f"bootstrap platforms.{key}.uvBinary",
                            code="BOOTSTRAP_RESOURCES_INVALID")
        _require_sha256(binary["sha256"], f"bootstrap platforms.{key}.uvBinary.sha256",
                        code="BOOTSTRAP_RESOURCES_INVALID")
    return table


# ---------------------------------------------------------------------------
# requirement lock


def _normalise_name(name: str) -> str:
    return re.sub(r"[-_.]+", "-", name).lower()


def parse_lock(text: Any, limit: int = LOCK_ENTRY_LIMIT) -> list[LockEntry]:
    """Parse a requirements lock that contains only pinned wheels with SHA-256 hashes."""
    if not isinstance(text, str):
        raise _invalid("LOCK_INVALID", "the requirement lock must be text")
    entries: list[LockEntry] = []
    seen: set[tuple[str, str]] = set()
    for number, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("-"):
            raise _invalid("LOCK_INVALID", f"requirement lock line {number} is a directive",
                           line=number)
        tokens = line.split()
        spec = tokens[0]
        match = LOCK_SPEC_RE.fullmatch(spec)
        if match is None:
            raise _invalid("LOCK_INVALID",
                           f"requirement lock line {number} is not name==version", line=number)
        hashes = []
        for token in tokens[1:]:
            digest = LOCK_HASH_RE.fullmatch(token)
            if digest is None:
                raise _invalid("LOCK_INVALID",
                               f"requirement lock line {number} has a non-wheel hash/directive",
                               line=number)
            hashes.append(digest.group("digest"))
        if not hashes:
            raise _invalid("LOCK_INVALID",
                           f"requirement lock line {number} has no SHA-256 hash", line=number)
        key = (_normalise_name(match.group("name")), match.group("version"))
        if key in seen:
            raise _invalid("LOCK_INVALID", f"requirement lock repeats {key[0]}=={key[1]}",
                           line=number)
        seen.add(key)
        entries.append(LockEntry(match.group("name"), match.group("version"), tuple(hashes)))
        if len(entries) > limit:
            raise _invalid("LOCK_INVALID", "requirement lock is too large", limit=limit)
    if not entries:
        raise _invalid("LOCK_INVALID", "the requirement lock is empty")
    return entries


# ---------------------------------------------------------------------------
# verified download and archive extraction

DEFAULT_DOWNLOAD_LIMIT = 512 * 1024 * 1024
UV_MEMBER_NAMES = ("uv", "uvx")


def _open_request(url: str, test_mode: bool, timeout: float):
    request = urllib.request.Request(url, headers={"User-Agent": "ontology-bootstrap/1"})
    parsed = urllib.parse.urlsplit(url)
    if test_mode and parsed.scheme == "http":
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        return request, opener.open(request, timeout=timeout)
    return request, urllib.request.urlopen(request, timeout=timeout)


def download(url: str, destination: Path, expected_sha256: str, *,
             test_mode: bool = False, timeout: float = 60,
             max_bytes: int = DEFAULT_DOWNLOAD_LIMIT) -> Path:
    """Fetch one pinned resource; the destination appears only after a hash match."""
    check_url(url, test_mode)
    expected = _require_sha256(expected_sha256, "expected sha256", code="CHECKSUM_INVALID")
    destination = Path(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_name(destination.name + f".part-{secrets.token_hex(4)}")
    try:
        _request, response = _open_request(url, test_mode, timeout)
        try:
            final = response.geturl()
            check_url(final, test_mode)
            digest = hashlib.sha256()
            total = 0
            with temporary.open("wb") as handle:
                while True:
                    chunk = response.read(1 << 20)
                    if not chunk:
                        break
                    total += len(chunk)
                    if total > max_bytes:
                        raise BootstrapError("DOWNLOAD_FAILED",
                                             f"download exceeded {max_bytes} bytes", {"url": url})
                    digest.update(chunk)
                    handle.write(chunk)
        finally:
            response.close()
        actual = digest.hexdigest()
        if actual != expected:
            raise BootstrapError("CHECKSUM_MISMATCH",
                                 f"SHA-256 mismatch for {url}", {
                                     "url": url, "expected": expected, "actual": actual})
        os.replace(temporary, destination)
        return destination
    except BootstrapError:
        temporary.unlink(missing_ok=True)
        raise
    except (urllib.error.URLError, OSError, ValueError) as exc:
        temporary.unlink(missing_ok=True)
        raise BootstrapError("DOWNLOAD_FAILED",
                             f"download failed for {url}; retry the command",
                             {"url": url, "reason": f"{type(exc).__name__}: {exc}"}) from exc


def _control_free_tar_name(name: str) -> bool:
    if not name or CONTROL_RE.search(name) or name.startswith("/"):
        return False
    parts = [part for part in name.replace("\\", "/").split("/") if part not in ("", ".")]
    return bool(parts) and all(part != ".." for part in parts)


def _open_tar(archive: Path, label: str) -> tarfile.TarFile:
    try:
        return tarfile.open(archive, "r:gz")
    except (tarfile.TarError, OSError) as exc:
        raise BootstrapError("ARCHIVE_UNSAFE", f"{label} is not a readable gzip tar archive",
                             {"archive": str(archive),
                              "reason": f"{type(exc).__name__}: {exc}"}) from exc


def _common_tar_members(archive: Path, label: str) -> list[tarfile.TarInfo]:
    with _open_tar(archive, label) as tar:
        members = tar.getmembers()
    seen: set[str] = set()
    for member in members:
        if not _control_free_tar_name(member.name):
            raise BootstrapError("ARCHIVE_UNSAFE",
                                 f"{label} contains an absolute or traversing entry",
                                 {"archive": str(archive), "entry": member.name})
        if member.issym() or member.islnk() or member.ischr() or member.isblk() \
                or member.isfifo() or member.isdev() or not (member.isdir() or member.isreg()):
            raise BootstrapError("ARCHIVE_UNSAFE",
                                 f"{label} contains a link, device or unsupported entry",
                                 {"archive": str(archive), "entry": member.name})
        if member.name in seen:
            raise BootstrapError("ARCHIVE_UNSAFE", f"{label} repeats an entry",
                                 {"archive": str(archive), "entry": member.name})
        seen.add(member.name)
    return members


def _extract_members(archive: Path, destination: Path, members: list[tarfile.TarInfo]) -> None:
    destination.mkdir(parents=True, exist_ok=True)
    with _open_tar(archive, "archive") as tar:
        try:
            tar.extractall(destination, members=members, filter="data")
        except TypeError:  # Python before PEP 706's extraction filter
            tar.extractall(destination, members=members)


def extract_uv_archive(archive: Path, destination: Path) -> Path:
    """Extract exactly ``<top>/uv`` and ``<top>/uvx``; anything else is refused."""
    members = _common_tar_members(Path(archive), "the uv archive")
    if len(members) != 3:
        raise BootstrapError("ARCHIVE_UNSAFE", "the uv archive must contain only uv and uvx",
                             {"archive": str(archive), "entries": [m.name for m in members]})
    top = members[0]
    if not top.isdir() or "/" in top.name or top.name in {"", ".", ".."}:
        raise BootstrapError("ARCHIVE_UNSAFE", "the uv archive has no single top directory",
                             {"archive": str(archive), "entries": [m.name for m in members]})
    expected = {top.name, f"{top.name}/uv", f"{top.name}/uvx"}
    actual = {member.name for member in members}
    if actual != expected:
        raise BootstrapError("ARCHIVE_UNSAFE", "the uv archive has unexpected entries",
                             {"archive": str(archive), "expected": sorted(expected),
                              "actual": sorted(actual)})
    by_name = {member.name: member for member in members}
    for name in (f"{top.name}/uv", f"{top.name}/uvx"):
        if not by_name[name].isreg():
            raise BootstrapError("ARCHIVE_UNSAFE", "a uv archive member is not a regular file",
                                 {"archive": str(archive), "entry": name})
    destination = Path(destination)
    _extract_members(Path(archive), destination, members)
    uv = destination / top.name / "uv"
    if not uv.is_file():
        raise BootstrapError("ARCHIVE_UNSAFE", "the uv archive did not produce the uv binary",
                             {"archive": str(archive), "path": str(uv)})
    uv.chmod(0o755)
    (destination / top.name / "uvx").chmod(0o755)
    return uv


def extract_wheelhouse(archive: Path, destination: Path) -> list[Path]:
    """Extract a flat wheelhouse: only top-level ``.whl`` regular files."""
    members = _common_tar_members(Path(archive), "the wheelhouse")
    if not members:
        raise BootstrapError("ARCHIVE_UNSAFE", "the wheelhouse is empty",
                             {"archive": str(archive)})
    for member in members:
        if not member.isreg() or "/" in member.name or not member.name.endswith(".whl"):
            raise BootstrapError("ARCHIVE_UNSAFE",
                                 "the wheelhouse may contain only top-level .whl files",
                                 {"archive": str(archive), "entry": member.name})
    destination = Path(destination)
    _extract_members(Path(archive), destination, members)
    paths = sorted(destination / member.name for member in members)
    for path in paths:
        if not path.is_file():
            raise BootstrapError("ARCHIVE_UNSAFE", "a wheelhouse member was not extracted",
                                 {"archive": str(archive), "path": str(path)})
    return paths


def _wheel_identity(path: Path) -> tuple[str, str]:
    name = path.name
    if not name.endswith(".whl"):
        raise BootstrapError("WHEELHOUSE_MISMATCH", f"not a wheel: {path.name}",
                             {"file": name})
    parts = name[:-4].split("-")
    if len(parts) < 5:
        raise BootstrapError("WHEELHOUSE_MISMATCH", f"cannot read a wheel filename: {name}",
                             {"file": name})
    return _normalise_name(parts[0]), parts[1]


def verify_wheelhouse_matches_lock(wheel_dir: Path, entries: list[LockEntry]) -> None:
    """Every wheel in the directory is in the lock and vice versa, by name, version and hash."""
    wheel_dir = Path(wheel_dir)
    wheel_pairs: set[tuple[str, str]] = set()
    wheel_hashes: set[str] = set()
    for path in sorted(wheel_dir.iterdir()):
        if not path.is_file() or path.suffix != ".whl":
            raise BootstrapError("WHEELHOUSE_MISMATCH",
                                 "the wheelhouse contains a non-wheel file", {"path": str(path)})
        wheel_pairs.add(_wheel_identity(path))
        wheel_hashes.add(hashlib.sha256(path.read_bytes()).hexdigest())
    lock_pairs = {(_normalise_name(entry.name), entry.version) for entry in entries}
    lock_hashes = {digest for entry in entries for digest in entry.hashes}
    if wheel_pairs != lock_pairs or wheel_hashes != lock_hashes:
        raise BootstrapError("WHEELHOUSE_MISMATCH",
                             "the wheelhouse does not match the requirement lock", {
                                 "missing": sorted(lock_pairs - wheel_pairs),
                                 "extra": sorted(wheel_pairs - lock_pairs),
                                 "hashMissing": sorted(lock_hashes - wheel_hashes),
                                 "hashExtra": sorted(wheel_hashes - lock_hashes)})


# ---------------------------------------------------------------------------
# dedicated managed-Python environment

UV_ENV_ALLOWLIST = (
    "PATH", "LANG", "LC_ALL", "LC_CTYPE", "TZ", "SSL_CERT_FILE", "SSL_CERT_DIR",
    "HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "http_proxy", "https_proxy", "no_proxy",
    "SYSTEMROOT", "WINDIR",
)


def environment_variables(runtime: Path, staging: Path) -> dict[str, str]:
    """A minimal uv environment; every writable uv path is inside the runtime."""
    runtime = Path(runtime)
    staging = Path(staging)
    environment = {key: value for key, value in os.environ.items()
                   if key in UV_ENV_ALLOWLIST}
    environment.update({
        "HOME": str(staging / "uv-home"),
        "TMPDIR": str(staging / "tmp"),
        "TMP": str(staging / "tmp"),
        "TEMP": str(staging / "tmp"),
        "UV_CACHE_DIR": str(runtime / "tmp" / "uv-cache"),
        "UV_PYTHON_INSTALL_DIR": str(runtime / "python"),
        "UV_PYTHON_PREFERENCE": "only-managed",
        "UV_NO_CONFIG": "1",
        "UV_TOOL_DIR": str(runtime / "tmp" / "uv-tool"),
        "PYTHONNOUSERSITE": "1",
        "PIP_NO_INPUT": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    })
    return environment


def runtime_document(*, distribution_version: str, source: str, python_version: str,
                     platform_key: str, manifest_digest: str, lock_digest: str,
                     identity: str) -> dict:
    """The phase-one ``runtime.json`` plus the identity this installer compares."""
    return {
        "formatVersion": 1,
        "distributionVersion": distribution_version,
        "source": source,
        "pythonVersion": python_version,
        "platform": platform_key,
        "manifestDigest": manifest_digest,
        "dependencyLockDigest": lock_digest,
        "installIdentity": identity,
    }


def write_runtime_manifest(version_dir: Path, document: dict) -> Path:
    path = Path(version_dir) / "runtime.json"
    path.write_text(json.dumps(document, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
                    encoding="utf-8")
    return path


WRAPPER_SOURCE = """#!/bin/sh
# Stable ontology entry: follow this script's symlinks, then the venv beside it.
self=$0
while [ -L "$self" ]; do
    dir=$(CDPATH= cd -- "$(dirname "$self")" && pwd -P) || exit 1
    link=$(readlink "$self") || exit 1
    case $link in
        /*) self=$link ;;
        *) self=$dir/$link ;;
    esac
done
dir=$(CDPATH= cd -- "$(dirname "$self")" && pwd -P) || exit 1
exec "$dir/../venv/bin/ontology" "$@"
"""


def write_entry_wrapper(version_dir: Path) -> Path:
    path = Path(version_dir) / "bin" / ENTRY_NAME
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(WRAPPER_SOURCE, encoding="utf-8")
    path.chmod(0o755)
    return path


def _run_command(runner: Callable, command: list[str], environment: dict,
                 label: str) -> subprocess.CompletedProcess:
    completed = runner(command, env=environment, capture_output=True, text=True,
                       timeout=900)
    if completed.returncode != 0:
        output = ((completed.stdout or "") + (completed.stderr or "")).strip()
        raise BootstrapError("ENVIRONMENT_BUILD_FAILED",
                             f"{label} failed: {output[:2000]}", {
                                 "command": command[:3], "exit": completed.returncode,
                                 "output": output[:4000]})
    return completed


def build_environment(version_dir: Path, *, uv: Path, managed_python: Path,
                      python_version: str, wheel_dir: Path, lock_path: Path,
                      distribution_version: str, source: str, platform_key: str,
                      manifest_digest: str, lock_digest: str, identity: str,
                      staging: Path, runner: Callable = subprocess.run) -> Path:
    """Create the venv in its final directory and install only the locked wheels."""
    version_dir = Path(version_dir)
    uv = Path(uv)
    managed_python = Path(managed_python)
    wheel_dir = Path(wheel_dir)
    lock_path = Path(lock_path)
    staging = Path(staging)
    for path, label in ((uv, "uv"), (managed_python, "managed Python")):
        if not path.is_file() or not os.access(path, os.X_OK):
            raise BootstrapError("ENVIRONMENT_BUILD_FAILED",
                                 f"the {label} is missing or not executable: {path}",
                                 {"path": str(path)})
    if not wheel_dir.is_dir():
        raise BootstrapError("ENVIRONMENT_BUILD_FAILED",
                             f"the wheelhouse is missing: {wheel_dir}",
                             {"path": str(wheel_dir)})
    if not lock_path.is_file():
        raise BootstrapError("ENVIRONMENT_BUILD_FAILED",
                             f"the requirement lock is missing: {lock_path}",
                             {"path": str(lock_path)})
    runtime = version_dir.parent.parent
    owned = (runtime / "python", runtime / "tmp" / "uv-cache",
             runtime / "tmp" / "uv-tool")
    for path in owned:
        _check_owner_chain(path, runtime)
    for path, label in ((owned[0], "managed Python directory"),
                        (owned[1], "uv cache"), (owned[2], "uv tool"),
                        (version_dir.parent, "versions"), (staging, "staging")):
        _ensure_owned_directory(path, runtime, label)
    for path, label in ((owned[0], "managed Python"), (owned[1], "uv cache"),
                        (owned[2], "uv tool")):
        _check_owned_tree_links(path, label)
    _ensure_owned_directory(staging / "uv-home", runtime, "uv home")
    _ensure_owned_directory(staging / "tmp", runtime, "staging tmp")
    environment = environment_variables(runtime, staging)
    version_dir.parent.mkdir(parents=True, exist_ok=True)
    try:
        version_dir.mkdir(exist_ok=False)
    except FileExistsError as exc:
        raise BootstrapError("ENVIRONMENT_BUILD_FAILED",
                             f"the version directory already exists: {version_dir}",
                             {"path": str(version_dir)}) from exc
    venv = version_dir / "venv"
    _run_command(runner, [str(uv), "--no-python-downloads", "venv", "--python",
                          str(managed_python), str(venv)],
                 environment, "uv venv")
    venv_python = venv / "bin" / "python"
    if not venv_python.is_file():
        raise BootstrapError("ENVIRONMENT_BUILD_FAILED",
                             f"uv venv produced no interpreter: {venv_python}",
                             {"path": str(venv_python)})
    _run_command(runner, [str(uv), "--no-python-downloads", "pip", "install",
                          "--python", str(venv_python), "--no-index",
                          "--find-links", str(wheel_dir), "--only-binary", ":all:",
                          "--require-hashes", "-r", str(lock_path)],
                 environment, "uv pip install")
    document = runtime_document(distribution_version=distribution_version, source=source,
                                python_version=python_version, platform_key=platform_key,
                                manifest_digest=manifest_digest, lock_digest=lock_digest,
                                identity=identity)
    write_runtime_manifest(version_dir, document)
    write_entry_wrapper(version_dir)
    return version_dir


# ---------------------------------------------------------------------------
# lifecycle: lock, inspect, activate

class InstallLock:
    """An exclusive advisory lock on the runtime's own lock file.

    ``flock`` is released by the kernel when the process exits, including a
    ``SIGKILL``, so a killed installer never leaves a lock a later run has to
    guess about.
    """

    def __init__(self, path: Path):
        self.path = Path(path)
        self._fd: int | None = None

    def __enter__(self):
        import fcntl

        if os.path.lexists(self.path) and (self.path.is_symlink() or not self.path.is_file()):
            raise BootstrapError("RUNTIME_CONFLICT",
                                 "the install lock is not a regular file",
                                 {"path": str(self.path)})
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self._fd = os.open(self.path, os.O_RDWR | os.O_CREAT, 0o644)
        try:
            fcntl.flock(self._fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            os.close(self._fd)
            self._fd = None
            raise BootstrapError("INSTALL_LOCKED",
                                 "another installation holds this runtime's lock",
                                 {"path": str(self.path)}) from exc
        except BaseException:
            os.close(self._fd)
            self._fd = None
            raise
        return self

    def __exit__(self, *exc_info):
        if self._fd is not None:
            import fcntl

            try:
                fcntl.flock(self._fd, fcntl.LOCK_UN)
            finally:
                os.close(self._fd)
                self._fd = None
        return False


def _absolute_lexical(path: Path) -> Path:
    raw = Path(str(path))
    if any(part == ".." for part in raw.parts):
        raise BootstrapError("RUNTIME_CONFLICT", "an owned path contains '..'",
                             {"path": str(path)})
    return Path(os.path.normpath(os.path.abspath(str(raw))))


def _is_lexically_under(path: Path, directory: Path) -> bool:
    """Lexical containment only; no symlink resolution can widen the owner."""
    path = _absolute_lexical(path)
    directory = _absolute_lexical(directory)
    return path == directory or directory in path.parents


def _check_owner_chain(path: Path, owner: Path) -> None:
    """Every existing component from ``path`` up to ``owner`` must be a real directory."""
    path = _absolute_lexical(path)
    owner = _absolute_lexical(owner)
    if not _is_lexically_under(path, owner):
        raise BootstrapError("RUNTIME_CONFLICT", "an owned path escapes its owner",
                             {"path": str(path), "owner": str(owner)})
    current = path
    while True:
        if os.path.lexists(current):
            if os.path.islink(current):
                raise BootstrapError("RUNTIME_CONFLICT",
                                     "an owned path component is a symlink",
                                     {"path": str(current), "owner": str(owner)})
            if not os.path.isdir(current):
                raise BootstrapError("RUNTIME_CONFLICT",
                                     "an owned path parent is not a directory",
                                     {"path": str(current), "owner": str(owner)})
        if current == owner or current.parent == current:
            break
        current = current.parent


def _lexical_link_target(path: Path) -> Path:
    """Resolve one link lexically, without following the links it names."""
    link = os.readlink(path)
    target = Path(link)
    if not target.is_absolute():
        target = Path(path).parent / target
    return Path(os.path.normpath(os.path.abspath(str(target))))


def _check_owned_tree_links(root: Path, label: str) -> None:
    """No existing link inside an owned tree may resolve outside that tree.

    uv writes its managed Python, cache and tool layout below these roots, so a
    pre-placed nested link would make uv write outside the runtime before any
    later ownership check could see it. Links uv itself creates stay inside the
    tree and are allowed.
    """
    root = _absolute_lexical(root)
    if not os.path.lexists(root):
        return
    if os.path.islink(root) or not os.path.isdir(root):
        raise BootstrapError("RUNTIME_CONFLICT", f"{label} is not a directory",
                             {"path": str(root)})
    for directory, dirnames, filenames in os.walk(root, followlinks=False):
        for name in dirnames + filenames:
            path = Path(directory) / name
            if not os.path.islink(path):
                continue
            target = _lexical_link_target(path)
            if not _is_lexically_under(target, root):
                raise BootstrapError(
                    "RUNTIME_CONFLICT",
                    f"{label} contains a symlink that escapes its owned tree",
                    {"path": str(path), "target": str(target), "owner": str(root)})


def _ensure_owned_directory(path: Path, owner: Path, label: str) -> Path:
    path = _absolute_lexical(path)
    owner = _absolute_lexical(owner)
    _check_owner_chain(path, owner)
    if os.path.lexists(path):
        if os.path.islink(path) or not os.path.isdir(path):
            raise BootstrapError("RUNTIME_CONFLICT", f"{label} is not a directory",
                                 {"path": str(path), "owner": str(owner)})
        return path
    try:
        path.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        raise BootstrapError("TARGET_NOT_WRITABLE", f"{label} cannot be created",
                             {"path": str(path),
                              "reason": f"{type(exc).__name__}: {exc}"}) from exc
    _check_owner_chain(path, owner)
    if os.path.islink(path) or not os.path.isdir(path):
        raise BootstrapError("RUNTIME_CONFLICT", f"{label} is not a directory",
                             {"path": str(path), "owner": str(owner)})
    return path


def _check_owned_file(path: Path, owner: Path, label: str) -> Path:
    path = _absolute_lexical(path)
    owner = _absolute_lexical(owner)
    _check_owner_chain(path.parent, owner)
    if os.path.islink(path) or not os.path.isfile(path):
        raise BootstrapError("RUNTIME_CONFLICT", f"{label} is not a regular file",
                             {"path": str(path), "owner": str(owner)})
    return path


def _fsync_directory(path: Path) -> bool:
    """Flush a directory entry and report whether the durability step succeeded."""
    try:
        descriptor = os.open(path, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
    except OSError:
        return False
    try:
        os.fsync(descriptor)
    except OSError:
        return False
    finally:
        os.close(descriptor)
    return True


def _runtime_conflicts(runtime: Path) -> list[dict]:
    if not os.path.lexists(runtime):
        return []
    if runtime.is_symlink() or not runtime.is_dir():
        return [{"path": str(runtime), "reason": "the runtime is not a directory"}]
    conflicts = []
    for entry in sorted(runtime.iterdir(), key=lambda item: item.name):
        name = entry.name
        if name not in OWNED_TOP_LEVEL:
            conflicts.append({"path": str(entry), "reason": "unknown runtime entry"})
            continue
        if name in {"tmp", "versions", "python"} and (entry.is_symlink() or not entry.is_dir()):
            conflicts.append({"path": str(entry), "reason": f"{name} is not a directory"})
        if name == "install.lock" and (entry.is_symlink() or not entry.is_file()):
            conflicts.append({"path": str(entry), "reason": "install.lock is not a regular file"})
        if name == "current" and not entry.is_symlink():
            conflicts.append({"path": str(entry), "reason": "current is not a symlink"})
    return conflicts


def ensure_runtime(runtime: Path) -> None:
    runtime = Path(runtime)
    conflicts = _runtime_conflicts(runtime)
    if conflicts:
        raise BootstrapError("RUNTIME_CONFLICT",
                             "the runtime contains a layout this installer does not own",
                             {"conflicts": conflicts})
    try:
        runtime.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        raise BootstrapError("TARGET_NOT_WRITABLE", "the runtime cannot be created",
                             {"path": str(runtime),
                              "reason": f"{type(exc).__name__}: {exc}"}) from exc
    _check_owner_chain(runtime, runtime)
    for relative, label in (("tmp", "runtime tmp"), ("versions", "runtime versions"),
                            ("python", "runtime python"),
                            ("tmp/uv-cache", "uv cache"), ("tmp/uv-tool", "uv tool")):
        _ensure_owned_directory(runtime / relative, runtime, label)
    for relative, label in (("python", "managed Python"),
                            ("tmp/uv-cache", "uv cache"), ("tmp/uv-tool", "uv tool")):
        _check_owned_tree_links(runtime / relative, label)


@dataclasses.dataclass(frozen=True)
class CurrentState:
    kind: str                       # absent / healthy / damaged
    version_dir: Path | None = None
    manifest: dict | None = None
    reason: str | None = None


@dataclasses.dataclass(frozen=True)
class EntryState:
    kind: str                       # not-applicable / correct / missing / repairable / conflict
    reason: str | None = None


def _read_runtime_manifest(version_dir: Path) -> dict | None:
    path = version_dir / "runtime.json"
    try:
        document = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(document, dict):
        return None
    if not _is_int(document.get("formatVersion")) or document.get("formatVersion") != 1:
        return None
    for key in ("distributionVersion", "pythonVersion"):
        if not isinstance(document.get(key), str) or not document[key]:
            return None
    if document.get("source") not in {"user", "project"}:
        return None
    if document.get("platform") not in SUPPORTED_PLATFORMS:
        return None
    if not isinstance(document.get("installIdentity"), str) \
            or not re.fullmatch(r"[0-9a-f]{12}", document["installIdentity"]):
        return None
    for key in ("manifestDigest", "dependencyLockDigest"):
        if not isinstance(document.get(key), str) or not SHA256_RE.fullmatch(document[key]):
            return None
    return document


def inspect_current(runtime: Path) -> CurrentState:
    """Classify ``current`` without changing it; foreign ownership is a conflict."""
    runtime = Path(runtime)
    versions = runtime / "versions"
    if os.path.lexists(versions):
        if versions.is_symlink() or not versions.is_dir():
            raise BootstrapError("RUNTIME_CONFLICT", "the versions path is not a directory",
                                 {"path": str(versions)})
        for entry in sorted(versions.iterdir(), key=lambda item: item.name):
            if entry.is_symlink() or not entry.is_dir() or not VERSION_DIR_RE.fullmatch(entry.name):
                raise BootstrapError("RUNTIME_CONFLICT",
                                     "the versions subtree contains an unknown entry",
                                     {"path": str(entry)})
    current = runtime / "current"
    if not os.path.lexists(current):
        if versions.is_dir() and any(versions.iterdir()):
            return CurrentState("damaged", reason="versions exist without a current link")
        return CurrentState("absent", reason="no current link")
    if not current.is_symlink():
        raise BootstrapError("RUNTIME_CONFLICT", "current is not a symlink",
                             {"path": str(current)})
    link = os.readlink(current)
    target = Path(link) if Path(link).is_absolute() else current.parent / link
    target = Path(os.path.normpath(str(target)))
    versions_path = Path(os.path.normpath(str(versions)))
    if target == versions_path or versions_path not in target.parents:
        raise BootstrapError("RUNTIME_CONFLICT", "current escapes the versions subtree",
                             {"path": str(current), "target": str(target)})
    if not VERSION_DIR_RE.fullmatch(target.name):
        raise BootstrapError("RUNTIME_CONFLICT", "current names an unknown version directory",
                             {"path": str(current), "target": str(target)})
    if not target.exists():
        return CurrentState("damaged", version_dir=target,
                            reason="current is a dangling link")
    if not target.is_dir():
        return CurrentState("damaged", version_dir=target,
                            reason="current does not point at a directory")
    manifest = _read_runtime_manifest(target)
    if manifest is None:
        return CurrentState("damaged", version_dir=target,
                            reason="runtime manifest is missing or invalid")
    return CurrentState("healthy", version_dir=target, manifest=manifest)


def inspect_entry(target: Target) -> EntryState:
    """Whether the user-level entry is ours, missing, repairable or foreign."""
    if target.source != "user":
        return EntryState("not-applicable")
    entry = target.entry
    if not os.path.lexists(entry):
        return EntryState("missing", reason="the user entry does not exist")
    if not entry.is_symlink():
        return EntryState("conflict", reason="the user entry is a regular file or directory")
    link = os.readlink(entry)
    resolved = Path(link) if Path(link).is_absolute() else entry.parent / link
    resolved = Path(os.path.normpath(str(resolved)))
    expected = Path(os.path.normpath(str(target.runtime / "current" / "bin" / ENTRY_NAME)))
    if resolved == expected:
        return EntryState("correct")
    runtime_path = Path(os.path.normpath(str(target.runtime)))
    if runtime_path in resolved.parents:
        return EntryState("repairable", reason="the entry points inside the runtime")
    return EntryState("conflict", reason="the user entry points outside the runtime")


def transaction_path(runtime: Path) -> Path:
    """The write-ahead record lives in the runtime's own transient directory."""
    return Path(runtime) / "tmp" / TRANSACTION_NAME


def _current_snapshot(runtime: Path) -> dict:
    current = Path(runtime) / "current"
    if not os.path.lexists(current):
        return {"kind": "absent", "target": None}
    if not current.is_symlink():
        raise BootstrapError("RUNTIME_CONFLICT", "current is not a symlink",
                             {"path": str(current)})
    return {"kind": "link", "target": os.readlink(current)}


def _entry_snapshot(target: Target) -> dict:
    if target.source != "user":
        return {"applicable": False, "kind": "not-applicable", "target": None}
    state = inspect_entry(target)
    if state.kind == "conflict":
        raise BootstrapError("ENTRY_CONFLICT",
                             "the existing user-level entry does not belong to this installation",
                             {"path": str(target.entry), "reason": state.reason})
    previous = os.readlink(target.entry) if state.kind in {"repairable", "correct"} else None
    return {"applicable": True, "kind": state.kind, "target": previous}


def _write_transaction(runtime: Path, record: dict) -> bool:
    path = transaction_path(runtime)
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
    except OSError:
        return False
    temporary = path.parent / f".{TRANSACTION_NAME}.{secrets.token_hex(4)}"
    try:
        payload = json.dumps(record, sort_keys=True).encode("utf-8")
        descriptor = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        try:
            with os.fdopen(descriptor, "wb") as handle:
                handle.write(payload)
                handle.flush()
                os.fsync(handle.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
        os.rename(temporary, path)
    except OSError:
        temporary.unlink(missing_ok=True)
        return False
    return _fsync_directory(path.parent)


def _remove_transaction(runtime: Path) -> bool:
    path = transaction_path(runtime)
    try:
        path.unlink()
    except FileNotFoundError:
        return True
    except OSError:
        return False
    return _fsync_directory(path.parent)


def _read_transaction(runtime: Path) -> dict | None:
    path = transaction_path(runtime)
    try:
        document = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return None
    except (OSError, ValueError) as exc:
        raise BootstrapError("RECOVERY_CONFLICT",
                             "the write-ahead transaction record cannot be read and is refused",
                             {"path": str(path)}) from exc
    if not isinstance(document, dict) \
            or document.get("formatVersion") != TRANSACTION_FORMAT_VERSION:
        raise BootstrapError("RECOVERY_CONFLICT",
                             "the write-ahead transaction record has an unknown format",
                             {"path": str(path)})
    for key in ("runtime", "source", "entryOnly", "current", "entry", "versionDir"):
        if key not in document:
            raise BootstrapError("RECOVERY_CONFLICT",
                                 "the write-ahead transaction record is incomplete",
                                 {"path": str(path), "missing": key})
    if not isinstance(document.get("entryOnly"), bool) \
            or not isinstance(document.get("entry"), dict) \
            or not isinstance(document.get("current"), dict) \
            or document.get("source") not in {"user", "project"}:
        raise BootstrapError("RECOVERY_CONFLICT",
                             "the write-ahead transaction record has unknown field shapes",
                             {"path": str(path)})
    return document


def begin_transaction(runtime: Path, target: Target, *, version_dir: Path | None,
                      entry_only: bool) -> dict:
    """Persist the original entry/current state before any entry write."""
    runtime = Path(runtime)
    record = {
        "formatVersion": TRANSACTION_FORMAT_VERSION,
        "id": secrets.token_hex(8),
        "phase": "prepared",
        "committed": False,
        "runtime": str(_absolute_lexical(runtime)),
        "source": target.source,
        "versionDir": str(_absolute_lexical(Path(version_dir)))
        if version_dir is not None else None,
        "entryOnly": bool(entry_only),
        "current": _current_snapshot(runtime),
        "entry": _entry_snapshot(target),
    }
    if not _write_transaction(runtime, record):
        _remove_transaction(runtime)
        raise BootstrapError("TRANSACTION_FAILED",
                             "the write-ahead transaction record cannot be persisted; "
                             "no entry was changed",
                             {"path": str(transaction_path(runtime))})
    return record


def mark_transaction_committed(runtime: Path, record: dict) -> bool:
    updated = dict(record)
    updated["phase"] = "committed"
    updated["committed"] = True
    durable = _write_transaction(Path(runtime), updated)
    record.update(updated)
    return durable


def _entry_expected(target: Target) -> Path:
    return Path(target.runtime) / "current" / "bin" / ENTRY_NAME


def _restore_entry_from_snapshot(target: Target, snapshot: dict | None) -> dict:
    """Return the entry to its recorded original state, never touching a foreign one.

    ``durability`` reports the directory fsync of a restore this call performed.
    A false value means the entry was restored in memory but is not guaranteed on
    disk, so the caller must keep the transaction record for a retry.
    """
    unchanged = {"restored": True, "durability": True}
    failed = {"restored": False, "durability": True}
    if not snapshot or not snapshot.get("applicable") or target.source != "user":
        return unchanged
    entry = target.entry
    expected = _entry_expected(target)
    original_kind = snapshot.get("kind")
    original_target = snapshot.get("target")
    if not os.path.lexists(entry):
        return {"restored": original_kind in {"missing", "not-applicable"},
                "durability": True}
    if not entry.is_symlink():
        return failed
    if original_kind == "missing":
        if not _entry_resolves_to(entry, expected):
            return failed
        try:
            entry.unlink()
        except OSError:
            return failed
        return {"restored": True, "durability": _fsync_directory(entry.parent)}
    if original_kind == "repairable":
        if not isinstance(original_target, str) or not original_target:
            return failed
        if _entry_resolves_to(entry, Path(original_target)):
            return unchanged
        if not _entry_resolves_to(entry, expected):
            return failed
        temporary = entry.parent / f".ontology.{secrets.token_hex(4)}"
        try:
            os.symlink(original_target, temporary)
            try:
                os.replace(temporary, entry)
            except OSError:
                temporary.unlink(missing_ok=True)
                raise
        except OSError:
            return failed
        return {"restored": True, "durability": _fsync_directory(entry.parent)}
    if original_kind == "correct":
        return {"restored": _entry_resolves_to(entry, expected), "durability": True}
    return failed


def _transaction_committed(record: dict, target: Target) -> bool:
    """The commit point is the entry replace alone, or the current replace."""
    if record.get("entryOnly"):
        if target.source != "user":
            return True
        return _entry_resolves_to(target.entry, _entry_expected(target))
    version_dir = record.get("versionDir")
    return bool(version_dir) and _current_targets_version(target.runtime, Path(version_dir))


def _transaction_state_matches_commit(record: dict, target: Target) -> bool:
    if not _transaction_committed(record, target):
        return False
    if target.source != "user" or not record.get("entry", {}).get("applicable"):
        return True
    entry = target.entry
    if not os.path.lexists(entry):
        return True
    return _entry_resolves_to(entry, _entry_expected(target))


def recover_transaction(runtime: Path, target: Target) -> dict:
    """Finish or restore the transaction a killed installer left behind.

    A committed transaction is confirmed, never reactivated. An uncommitted one
    restores only state this installer wrote; anything else is a conflict.
    """
    runtime = Path(runtime)
    record = _read_transaction(runtime)
    if record is None:
        return {"action": "none", "committed": False}
    if record.get("runtime") != str(_absolute_lexical(runtime)):
        raise BootstrapError("RECOVERY_CONFLICT",
                             "the transaction record belongs to another runtime",
                             {"path": str(transaction_path(runtime)),
                              "recorded": record.get("runtime")})
    if record.get("source") != target.source:
        raise BootstrapError("RECOVERY_CONFLICT",
                             "the transaction record belongs to another install source",
                             {"recorded": record.get("source"),
                              "actual": target.source})
    if _transaction_committed(record, target):
        if not _transaction_state_matches_commit(record, target):
            raise BootstrapError("RECOVERY_CONFLICT",
                                 "a committed transaction conflicts with an unknown "
                                 "current or user entry; it is not overwritten",
                                 {"path": str(transaction_path(runtime))})
        durability = mark_transaction_committed(runtime, record)
        removed = _remove_transaction(runtime) if durability else False
        return {"action": "confirmed-committed", "committed": True,
                "durability": durability, "confirmation": bool(durability and removed)}
    if _current_snapshot(runtime) != record.get("current"):
        raise BootstrapError("RECOVERY_CONFLICT",
                             "current changed during an uncommitted transaction; "
                             "the unknown state is not overwritten",
                             {"path": str(runtime / "current")})
    restore = _restore_entry_from_snapshot(target, record.get("entry"))
    if not restore["restored"]:
        raise BootstrapError("RECOVERY_CONFLICT",
                             "the user entry changed during an uncommitted transaction; "
                             "the unknown state is not overwritten",
                             {"path": str(target.entry)})
    if not restore["durability"]:
        raise BootstrapError("RECOVERY_CONFLICT",
                             "the uncommitted entry restore could not be made durable; "
                             "the transaction record is kept for a retry",
                             {"path": str(transaction_path(runtime))})
    _remove_transaction(runtime)
    return {"action": "restored-uncommitted", "committed": False}


def activate_current(runtime: Path, version_dir: Path) -> bool:
    """Atomically replace a relative ``current`` link with the healthy version.

    The returned value reports the directory fsync, a durability signal. Once
    the replace succeeded the candidate is committed and is never rolled back.
    """
    runtime = Path(runtime)
    version_dir = Path(version_dir)
    temporary = runtime / "tmp" / f".current.{secrets.token_hex(4)}"
    try:
        os.symlink(Path("versions") / version_dir.name, temporary)
        os.replace(temporary, runtime / "current")
    except OSError as exc:
        temporary.unlink(missing_ok=True)
        raise BootstrapError("ACTIVATION_FAILED",
                             "the runtime current link could not be replaced",
                             {"path": str(runtime / "current"),
                              "reason": f"{type(exc).__name__}: {exc}"}) from exc
    return _fsync_directory(runtime)


def install_user_entry(target: Target) -> bool:
    """Point the user-level entry at ``runtime/current/bin/ontology``."""
    entry = target.entry
    bin_dir = entry.parent
    bin_dir.mkdir(parents=True, exist_ok=True)
    expected = target.runtime / "current" / "bin" / ENTRY_NAME
    temporary = bin_dir / f".ontology.{secrets.token_hex(4)}"
    try:
        os.symlink(expected, temporary)
        os.replace(temporary, entry)
    except OSError as exc:
        temporary.unlink(missing_ok=True)
        raise BootstrapError("ENTRY_CONFLICT",
                             "the user-level entry could not be written",
                             {"path": str(entry),
                              "reason": f"{type(exc).__name__}: {exc}"}) from exc
    return _fsync_directory(bin_dir)


def _fingerprint(root: Path) -> dict[str, str]:
    result: dict[str, str] = {}
    if not root.exists():
        return result
    for path in sorted(root.rglob("*")):
        relative = path.relative_to(root).as_posix()
        if path.is_symlink():
            result[relative] = "link:" + os.readlink(path)
        elif path.is_file():
            result[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
        elif path.is_dir():
            result[relative] = "dir"
    return result


def _health_failure(message: str, **details: Any) -> BootstrapError:
    return BootstrapError("HEALTH_CHECK_FAILED", message, details)


def check_health(version_dir: Path, *, distribution_version: str, python_version: str,
                 source: str, staging: Path) -> None:
    """Run the candidate through its real entry in an isolated fixture, read-only."""
    version_dir = Path(version_dir)
    staging = Path(staging)
    manifest = _read_runtime_manifest(version_dir)
    if manifest is None:
        raise _health_failure("the candidate runtime manifest is missing or invalid",
                              path=str(version_dir))
    for key, expected in (("distributionVersion", distribution_version),
                          ("pythonVersion", python_version), ("source", source)):
        if manifest.get(key) != expected:
            raise _health_failure(f"the candidate manifest {key} does not match",
                                  key=key, expected=expected, actual=manifest.get(key))
    wrapper = version_dir / "bin" / ENTRY_NAME
    venv_entry = version_dir / "venv" / "bin" / ENTRY_NAME
    venv_python = version_dir / "venv" / "bin" / "python"
    for path in (wrapper, venv_entry, venv_python):
        if not path.is_file() or not os.access(path, os.X_OK):
            raise _health_failure("the candidate entry or interpreter is missing",
                                  path=str(path))
    fixture = Path(tempfile.mkdtemp(prefix="health-", dir=staging))
    home = fixture / "home"
    temporary = fixture / "tmp"
    project = fixture / "project"
    outside = fixture / "outside"
    for directory in (home, temporary, project, outside):
        directory.mkdir(parents=True, exist_ok=True)
    link = fixture / "entry"
    link.symlink_to(wrapper)
    environment = {key: value for key, value in os.environ.items()
                   if key in UV_ENV_ALLOWLIST}
    environment.update({"HOME": str(home), "TMPDIR": str(temporary),
                        "PYTHONDONTWRITEBYTECODE": "1", "PYTHONNOUSERSITE": "1"})
    before = {"project": _fingerprint(project), "home": _fingerprint(home)}

    def invoke(arguments: list[str]) -> subprocess.CompletedProcess:
        try:
            return subprocess.run([str(link), *arguments], capture_output=True, text=True,
                                  timeout=120, env=environment, cwd=str(outside))
        except OSError as exc:
            raise _health_failure("the candidate entry cannot start",
                                  reason=f"{type(exc).__name__}: {exc}") from exc

    version_run = invoke(["version", "--json", "--root", str(project)])
    if version_run.returncode != 0:
        raise _health_failure("the candidate version command failed",
                              output=(version_run.stdout + version_run.stderr)[:4000])
    try:
        version_payload = json.loads(version_run.stdout)
    except ValueError as exc:
        raise _health_failure("the candidate version command did not print JSON",
                              output=version_run.stdout[:4000]) from exc
    if version_payload.get("version") != distribution_version:
        raise _health_failure("the candidate reports a different distribution version",
                              expected=distribution_version,
                              actual=version_payload.get("version"))
    if version_payload.get("pythonVersion") != python_version:
        raise _health_failure("the candidate reports a different Python version",
                              expected=python_version,
                              actual=version_payload.get("pythonVersion"))
    if version_payload.get("runtimeSource") != "standalone":
        raise _health_failure("the isolated candidate must report the standalone runtime",
                              actual=version_payload.get("runtimeSource"))
    runtime_path = version_payload.get("runtimePath")
    if not isinstance(runtime_path, str) or not _is_lexically_under(Path(runtime_path),
                                                          version_dir / "venv"):
        raise _health_failure("the candidate is not the installed package in its venv",
                              runtimePath=runtime_path)

    doctor_run = invoke(["doctor", "--json", "--root", str(project)])
    if doctor_run.returncode != 0:
        raise _health_failure("the candidate doctor command failed",
                              output=(doctor_run.stdout + doctor_run.stderr)[:4000])
    try:
        doctor_payload = json.loads(doctor_run.stdout)
    except ValueError as exc:
        raise _health_failure("the candidate doctor command did not print JSON",
                              output=doctor_run.stdout[:4000]) from exc
    if doctor_payload.get("status") != "available":
        raise _health_failure("the candidate doctor reports unavailable",
                              payload=doctor_payload)
    checks = doctor_payload.get("checks")
    if not isinstance(checks, list) or not checks \
            or any(not isinstance(check, dict) or check.get("status") != "pass"
                   for check in checks):
        raise _health_failure("the candidate doctor checks did not all pass",
                              checks=checks)
    after = {"project": _fingerprint(project), "home": _fingerprint(home)}
    if before != after:
        raise _health_failure("the health check changed its fixture", before=before, after=after)


# ---------------------------------------------------------------------------
# install orchestration

def compute_identity(manifest_digest: str, platform_key: str, python_version: str,
                     lock_digest: str) -> str:
    material = "\n".join((manifest_digest, platform_key, python_version, lock_digest)).encode()
    return hashlib.sha256(material).hexdigest()[:12]


def _identity_matches(current: CurrentState, *, distribution_version: str, platform_key: str,
                      python_version: str, identity: str, source: str,
                      manifest_digest: str, lock_digest: str) -> bool:
    if current.kind != "healthy" or current.manifest is None:
        return False
    manifest = current.manifest
    return (manifest.get("distributionVersion") == distribution_version
            and manifest.get("platform") == platform_key
            and manifest.get("pythonVersion") == python_version
            and manifest.get("source") == source
            and manifest.get("installIdentity") == identity
            and manifest.get("manifestDigest") == manifest_digest
            and manifest.get("dependencyLockDigest") == lock_digest)


def _result(status: str, *, target: Target, platform: Platform, version_dir: Path | None,
            distribution_version: str, repaired: list[str] | None = None) -> dict:
    if target.source == "user":
        entry = target.entry
    else:
        entry = Path(target.runtime) / "current" / "bin" / ENTRY_NAME
    next_steps = [f"{entry} init --root <project>"]
    notes = []
    if target.source == "user" and str(entry.parent) not in os.environ.get("PATH", "").split(
            os.pathsep):
        notes.append("the entry directory is not on PATH; use the full path above or add it "
                     "without changing this installer")
    result = {
        "status": status,
        "target": str(target.runtime),
        "source": target.source,
        "platform": platform.key,
        "version": distribution_version,
        "runtimePath": str(version_dir) if version_dir is not None else None,
        "entry": str(entry),
        "nextSteps": next_steps,
    }
    if repaired:
        result["repaired"] = repaired
    if notes:
        result["notes"] = notes
    return result


def _commit_fields(result: dict, *, committed: bool, durability: bool,
                   confirmation: bool, recovery: dict) -> dict:
    result["committed"] = committed
    result["durability"] = bool(durability and recovery.get("durability", True))
    result["confirmation"] = bool(confirmation and recovery.get("confirmation", True))
    if recovery.get("action") not in (None, "none"):
        result["recovered"] = recovery["action"]
    return result


def prepare_user_entry(target: Target) -> dict | None:
    """Write or repair the user entry before any current switch.

    The entry points at ``current``, so on an upgrade it keeps resolving to the
    old version until activation, and on a first install it is dangling only
    until activation. A failed write therefore happens while the old current is
    still in place.
    """
    if target.source != "user":
        return None
    state = inspect_entry(target)
    if state.kind == "conflict":
        raise BootstrapError("ENTRY_CONFLICT",
                             "the existing user-level entry does not belong to this installation",
                             {"path": str(target.entry), "reason": state.reason})
    if state.kind == "correct":
        return {"written": False, "previous": None, "durability": True}
    previous = os.readlink(target.entry) if state.kind == "repairable" else None
    durability = install_user_entry(target)
    return {"written": True, "was_missing": previous is None, "previous": previous,
            "durability": durability}


def _entry_resolves_to(entry: Path, expected: Path) -> bool:
    try:
        if not entry.is_symlink():
            return False
        link = os.readlink(entry)
        resolved = Path(link) if Path(link).is_absolute() else entry.parent / link
        return _absolute_lexical(resolved) == _absolute_lexical(expected)
    except (OSError, BootstrapError):
        return False


def _current_targets_version(runtime: Path, version_dir: Path) -> bool:
    current = Path(runtime) / "current"
    try:
        if not current.is_symlink():
            return False
        link = os.readlink(current)
        target = Path(link) if Path(link).is_absolute() else current.parent / link
        return _absolute_lexical(target) == _absolute_lexical(Path(version_dir))
    except (OSError, BootstrapError):
        return False


@contextlib.contextmanager
def _transaction_guard(target: Target, runtime: Path, record: dict, state: dict):
    """Restore the entry only while the transaction is still uncommitted.

    The snapshot was persisted before the entry write, so a ``KeyboardInterrupt``
    inside ``install_user_entry`` (after its ``os.replace`` but before it
    returned) can still restore the original state. The commit point is read
    from the filesystem: a new-version transaction commits when ``current``
    points at the candidate, and an entry-only transaction commits when its
    ``os.replace`` succeeded. After that the entry and current are never undone;
    the interruption is reported with ``committed: true`` instead.
    """
    def committed_now() -> bool:
        return _transaction_committed(record, target)

    def abandon_unknown() -> None:
        """Roll back what this run wrote; leave the record when it cannot."""
        restore = _restore_entry_from_snapshot(target, record.get("entry"))
        if restore["restored"] and restore["durability"]:
            _remove_transaction(runtime)

    def record_state(committed: bool) -> None:
        state["committed"] = committed
        if committed:
            state["confirmation"] = False
            state["durability"] = False
        else:
            state["durability"] = False
            state["confirmation"] = False

    installed = False
    previous_handler = None
    if hasattr(signal, "SIGTERM") \
            and threading.current_thread() is threading.main_thread():
        previous_handler = signal.getsignal(signal.SIGTERM)

        def handle(signum, _frame):
            committed = committed_now()
            if not committed:
                abandon_unknown()
            record_state(committed)
            signal.signal(signal.SIGTERM, previous_handler)
            raise InstallInterrupted(signum, state)

        signal.signal(signal.SIGTERM, handle)
        installed = True
    try:
        yield
    except InstallInterrupted:
        raise
    except BaseException as exc:
        committed = committed_now()
        if not committed:
            abandon_unknown()
        record_state(committed)
        setattr(exc, "bootstrap_state", state)
        raise
    finally:
        if installed:
            signal.signal(signal.SIGTERM, previous_handler)


def revalidate_before_write(runtime: Path, target: Target) -> None:
    """Re-check ownership immediately before the current/entry write window."""
    runtime = Path(runtime)
    conflicts = _runtime_conflicts(runtime)
    if conflicts:
        raise BootstrapError("RUNTIME_CONFLICT",
                             "the runtime layout changed before activation",
                             {"conflicts": conflicts})
    for relative, label in (("python", "runtime python"),
                            ("tmp/uv-cache", "uv cache"), ("tmp/uv-tool", "uv tool")):
        _check_owner_chain(runtime / relative, runtime)
    for relative, label in (("python", "managed Python"),
                            ("tmp/uv-cache", "uv cache"), ("tmp/uv-tool", "uv tool")):
        _check_owned_tree_links(runtime / relative, label)
    inspect_current(runtime)
    state = inspect_entry(target)
    if state.kind == "conflict":
        raise BootstrapError("ENTRY_CONFLICT",
                             "the user-level entry changed before activation",
                             {"path": str(target.entry), "reason": state.reason})


def install(*, manifest_path: Path, manifest_url: str, target: Target, platform: Platform,
            uv: Path, managed_python: Path, python_version: str, uv_sha256: str,
            bootstrap_table: dict, test_mode: bool = False, downloader: Callable = download,
            builder: Callable = build_environment, health: Callable = check_health,
            runner: Callable = subprocess.run) -> dict:
    """Install or repair one runtime; returns completed, unchanged or raises."""
    check_url(manifest_url, test_mode)
    expected_uv = _require_sha256(uv_sha256, "uv binary sha256", code="CHECKSUM_INVALID")
    uv = _check_owned_file(Path(uv), Path(target.runtime), "uv")
    managed_python = _check_owned_file(Path(managed_python),
                                       Path(target.runtime) / "python", "managed Python")
    for path, label in ((uv, "uv"), (managed_python, "managed Python")):
        if not os.access(path, os.X_OK):
            raise BootstrapError("BOOTSTRAP_INVALID",
                                 f"the {label} is not executable: {path}",
                                 {"path": str(path)})
    actual_uv = hashlib.sha256(uv.read_bytes()).hexdigest()
    if actual_uv != expected_uv:
        raise BootstrapError("CHECKSUM_MISMATCH",
                             "the uv binary does not match the bootstrap resource table",
                             {"path": str(uv), "expected": expected_uv,
                              "actual": actual_uv})
    try:
        manifest_bytes = Path(manifest_path).read_bytes()
    except OSError as exc:
        raise BootstrapError("MANIFEST_INVALID", "the release manifest cannot be read",
                             {"path": str(manifest_path)}) from exc
    if len(manifest_bytes) > 2 * 1024 * 1024:
        raise BootstrapError("MANIFEST_INVALID", "the release manifest is too large",
                             {"bytes": len(manifest_bytes)})
    try:
        document = json.loads(manifest_bytes)
    except ValueError as exc:
        raise BootstrapError("MANIFEST_INVALID", "the release manifest is not JSON") from exc
    selected = validate_manifest(document, platform.key, bootstrap_table, test_mode)
    check_minimum_system(platform, selected["minimumSystem"])
    distribution_version = document["distributionVersion"]
    manifest_digest = hashlib.sha256(manifest_bytes).hexdigest()
    runtime = Path(target.runtime)
    ensure_runtime(runtime)
    staging = Path(tempfile.mkdtemp(prefix="install-", dir=runtime / "tmp"))
    try:
        with InstallLock(runtime / "install.lock"):
            recovery = recover_transaction(runtime, target)
            current = inspect_current(runtime)
            entry_state = inspect_entry(target)
            if entry_state.kind == "conflict":
                raise BootstrapError("ENTRY_CONFLICT",
                                     "the existing user-level entry does not belong to this "
                                     "installation",
                                     {"path": str(target.entry), "reason": entry_state.reason})
            lock_resource = selected["requirementsLock"]
            lock_path = staging / "requirements.lock"
            downloader(lock_resource["url"], lock_path, lock_resource["sha256"],
                       test_mode=test_mode)
            lock_bytes = lock_path.read_bytes()
            try:
                lock_entries = parse_lock(lock_bytes.decode("utf-8"))
            except UnicodeDecodeError as exc:
                raise BootstrapError("LOCK_INVALID",
                                     "the requirement lock is not UTF-8 text") from exc
            lock_digest = hashlib.sha256(lock_bytes).hexdigest()
            identity = compute_identity(manifest_digest, platform.key, python_version,
                                        lock_digest)
            if _identity_matches(current, distribution_version=distribution_version,
                                 platform_key=platform.key, python_version=python_version,
                                 identity=identity, source=target.source,
                                 manifest_digest=manifest_digest, lock_digest=lock_digest):
                try:
                    health(current.version_dir, distribution_version=distribution_version,
                           python_version=python_version, source=target.source,
                           staging=staging)
                except BootstrapError:
                    health_ok = False
                else:
                    health_ok = True
                if health_ok:
                    if entry_state.kind in {"correct", "not-applicable"}:
                        return _commit_fields(
                            _result("unchanged", target=target, platform=platform,
                                    version_dir=current.version_dir,
                                    distribution_version=distribution_version),
                            committed=True, durability=True, confirmation=True,
                            recovery=recovery)
                    revalidate_before_write(runtime, target)
                    record = begin_transaction(runtime, target,
                                               version_dir=current.version_dir,
                                               entry_only=True)
                    state = {"committed": False, "durability": True,
                             "confirmation": True,
                             "versionDir": str(current.version_dir)}
                    with _transaction_guard(target, runtime, record, state):
                        change = prepare_user_entry(target)
                        durability = bool(change and change.get("durability", True))
                        state["durability"] = durability
                        if change and change.get("written"):
                            confirmed = mark_transaction_committed(runtime, record)
                        else:
                            confirmed = True
                        state["confirmation"] = confirmed
                        if confirmed:
                            _remove_transaction(runtime)
                        result = _result("completed", target=target, platform=platform,
                                         version_dir=current.version_dir,
                                         distribution_version=distribution_version,
                                         repaired=["entry"])
                        _commit_fields(result, committed=True, durability=durability,
                                       confirmation=confirmed, recovery=recovery)
                    return result
            wheel_resource = selected["wheelhouse"]
            wheel_archive = staging / "wheelhouse.tar.gz"
            downloader(wheel_resource["url"], wheel_archive, wheel_resource["sha256"],
                       test_mode=test_mode)
            wheel_dir = staging / "wheelhouse"
            extract_wheelhouse(wheel_archive, wheel_dir)
            verify_wheelhouse_matches_lock(wheel_dir, lock_entries)
            version_name = f"{distribution_version}-{identity}-{secrets.token_hex(4)}"
            version_dir = runtime / "versions" / version_name
            builder(version_dir, uv=uv, managed_python=managed_python,
                    python_version=python_version, wheel_dir=wheel_dir,
                    lock_path=lock_path, distribution_version=distribution_version,
                    source=target.source, platform_key=platform.key,
                    manifest_digest=manifest_digest, lock_digest=lock_digest,
                    identity=identity, staging=staging, runner=runner)
            health(version_dir, distribution_version=distribution_version,
                   python_version=python_version, source=target.source, staging=staging)
            revalidate_before_write(runtime, target)
            record = begin_transaction(runtime, target, version_dir=version_dir,
                                       entry_only=False)
            state = {"committed": False, "durability": True, "confirmation": True,
                     "versionDir": str(version_dir)}
            with _transaction_guard(target, runtime, record, state):
                change = prepare_user_entry(target)
                # A project-source install writes no user entry, so the absent
                # change is not an unfinished entry write.
                entry_durability = bool(change.get("durability", True)) if change else True
                current_durability = activate_current(runtime, version_dir)
                state["committed"] = True
                durability = bool(entry_durability and current_durability)
                state["durability"] = durability
                confirmed = mark_transaction_committed(runtime, record)
                state["confirmation"] = confirmed
                if confirmed:
                    _remove_transaction(runtime)
                result = _result("completed", target=target, platform=platform,
                                 version_dir=version_dir,
                                 distribution_version=distribution_version)
                _commit_fields(result, committed=True, durability=durability,
                               confirmation=confirmed, recovery=recovery)
            return result
    finally:
        shutil.rmtree(staging, ignore_errors=True)


# ---------------------------------------------------------------------------
# result formatter


def _safe_line(value: str) -> str:
    """Escape control characters so a dynamic value cannot drive the terminal."""
    return CONTROL_RE.sub(lambda match: f"\\x{ord(match.group()):02x}", value)


def _quoted(value: str) -> str:
    return shlex.quote(_safe_line(value))


def _required_text(document: dict, field: str) -> str:
    value = document.get(field)
    if not isinstance(value, str) or not value:
        raise InstallResultUnknown(f"the install result has no usable {field}")
    return _safe_line(value)


def _error_fields(document: dict, field: str) -> tuple[str, str]:
    payload = document.get(field)
    if not isinstance(payload, dict):
        raise InstallResultUnknown(f"the install result has no {field} object")
    code = payload.get("code")
    message = payload.get("message")
    if not isinstance(code, str) or not code:
        raise InstallResultUnknown(f"the install result {field} has no code")
    if not isinstance(message, str) or not message:
        raise InstallResultUnknown(f"the install result {field} has no message")
    return _safe_line(code), _safe_line(message)


def _optional_text(document: dict, field: str) -> str | None:
    value = document.get(field)
    if value is None:
        return None
    if not isinstance(value, str) or not value:
        raise InstallResultUnknown(f"the install result {field} is not text")
    return _safe_line(value)


def _optional_list(document: dict, field: str) -> list[str]:
    value = document.get(field)
    if value is None:
        return []
    if not isinstance(value, list):
        raise InstallResultUnknown(f"the install result {field} is not a list")
    return [_safe_line(item) for item in value if isinstance(item, str) and item]


def _interrupted_signal(document: dict) -> str | None:
    interrupted = document.get("interrupted")
    if interrupted is None:
        return None
    if not isinstance(interrupted, dict):
        raise InstallResultUnknown("the install result interrupted field is not an object")
    signal = interrupted.get("signal")
    if not isinstance(signal, str) or not signal:
        raise InstallResultUnknown("the install result interrupted field has no signal")
    return _safe_line(signal)


def _identity_lines(document: dict) -> list[str]:
    lines = [
        f"  Version: {_required_text(document, 'version')}",
        f"  Source: {_required_text(document, 'source')}",
        f"  Target: {_required_text(document, 'target')}",
        f"  Platform: {_required_text(document, 'platform')}",
        f"  Runtime: {_required_text(document, 'runtimePath')}",
        f"  Command: {_quoted(_required_text(document, 'entry'))}",
    ]
    return lines


def _detail_lines(document: dict) -> list[str]:
    lines: list[str] = []
    repaired = _optional_list(document, "repaired")
    if repaired:
        lines.append("  Repaired: " + ", ".join(repaired))
    recovered = _optional_text(document, "recovered")
    if recovered:
        lines.append("  Recovered: " + recovered)
    for note in _optional_list(document, "notes"):
        lines.append("  Note: " + note)
    return lines


def _next_step_lines(document: dict) -> list[str]:
    return ["", "Next step:", f"  {_quoted(_required_text(document, 'entry'))} init"]


def format_install_result(text: str) -> str:
    """Turn one captured controller JSON object into a concise text summary.

    This is a pure formatter: it reads no file, starts no install, and never
    recovers or changes an environment. A result it cannot read raises
    ``InstallResultUnknown`` so the shell can report an unconfirmed status
    instead of guessing.
    """
    if not isinstance(text, str):
        raise InstallResultUnknown("the install result is not text")
    stripped = text.strip()
    if not stripped:
        raise InstallResultUnknown("the install result is empty")
    try:
        document = json.loads(stripped)
    except ValueError as exc:
        raise InstallResultUnknown("the install result is not JSON") from exc
    if not isinstance(document, dict):
        raise InstallResultUnknown("the install result is not an object")
    status = document.get("status")
    if status not in RESULT_STATUSES:
        raise InstallResultUnknown("the install result has no known status")
    committed = document.get("committed")
    durability = document.get("durability")
    confirmation = document.get("confirmation")
    if not isinstance(committed, bool):
        raise InstallResultUnknown("the install result has no committed flag")
    if not isinstance(durability, bool) or not isinstance(confirmation, bool):
        raise InstallResultUnknown("the install result has no completion flags")
    target = _required_text(document, "target")
    platform = _required_text(document, "platform")
    signal = _interrupted_signal(document)

    if status == "failed":
        if committed:
            code, message = _error_fields(document, "warning")
            return _partial_summary(document, code, message, durability, confirmation,
                                    signal)
        code, message = _error_fields(document, "error")
        lines = [
            "Ontology was not installed",
            f"  Target: {target}",
            f"  Platform: {platform}",
            f"  Error: {code}",
            f"  Message: {message}",
        ]
        if signal is not None:
            lines.append(f"  Interrupted by {signal}.")
        lines.extend(["  No new version was activated.",
                      "  Correct the problem and retry the install command."])
        return "\n".join(lines) + "\n"

    if not committed:
        raise InstallResultUnknown("a successful status without a commit flag")
    if not durability or not confirmation or signal is not None:
        return _partial_summary(document, None, None, durability, confirmation, signal)

    if status == "unchanged":
        title = "Ontology is already up to date"
        detail = ["  No update was needed."]
    else:
        title = "Ontology installed successfully"
        detail = []
    lines = [title, *_identity_lines(document), *detail, *_detail_lines(document)]
    lines.extend(_next_step_lines(document))
    return "\n".join(lines) + "\n"


def _partial_summary(document: dict, code: str | None, message: str | None,
                     durability: bool, confirmation: bool, signal: str | None) -> str:
    lines = ["Ontology version was activated, but the install did not finish"]
    for field in ("version", "source"):
        if isinstance(document.get(field), str) and document[field]:
            label = {"version": "Version", "source": "Source"}[field]
            lines.append(f"  {label}: {_required_text(document, field)}")
    lines.append(f"  Target: {_required_text(document, 'target')}")
    lines.append(f"  Platform: {_required_text(document, 'platform')}")
    for field in ("runtimePath", "entry"):
        if isinstance(document.get(field), str) and document[field]:
            value = _required_text(document, field)
            label = {"runtimePath": "Runtime", "entry": "Command"}[field]
            if field == "entry":
                value = _quoted(value)
            lines.append(f"  {label}: {value}")
    missing = []
    if not durability:
        missing.append("durability")
    if not confirmation:
        missing.append("confirmation")
    if missing:
        lines.append("  Not completed: " + ", ".join(missing))
    if signal is not None:
        lines.append(f"  Interrupted by {signal}.")
    if code is not None and message is not None:
        lines.append(f"  Error: {code}")
        lines.append(f"  Message: {message}")
    lines.extend(_detail_lines(document))
    lines.extend(["  The new version is active; do not roll back manually.",
                  "  Retry the same install command to finish confirmation."])
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# controller entry


def _signal_name(signum: int) -> str:
    try:
        return signal.Signals(signum).name
    except ValueError:
        return str(signum)


def _interrupted_result(args, signum: int, state: dict) -> dict:
    committed = bool(state.get("committed"))
    result = {
        "status": "completed" if committed else "failed",
        "committed": committed,
        "durability": bool(state.get("durability")) if committed else False,
        "confirmation": False,
        "target": str(args.target),
        "platform": args.platform,
        "interrupted": {"signal": _signal_name(signum)},
    }
    if state.get("versionDir"):
        result["runtimePath"] = state["versionDir"]
    if not committed:
        result["error"] = {
            "code": "INSTALL_INTERRUPTED",
            "message": "the install was interrupted before its commit point",
            "details": {"signal": _signal_name(signum)},
        }
    return result


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="ontology-bootstrap")
    subparsers = parser.add_subparsers(dest="command", required=True)
    install_parser = subparsers.add_parser("install", help="prepare and activate one runtime")
    install_parser.add_argument("--manifest", type=Path, required=True)
    install_parser.add_argument("--manifest-url", required=True)
    install_parser.add_argument("--target", type=Path, required=True)
    install_parser.add_argument("--source", choices=("user", "project"), required=True)
    install_parser.add_argument("--project-root", type=Path, required=True)
    install_parser.add_argument("--platform", required=True)
    install_parser.add_argument("--uv", type=Path, required=True)
    install_parser.add_argument("--managed-python", type=Path, required=True)
    install_parser.add_argument("--python-version", required=True)
    install_parser.add_argument("--uv-version", required=True)
    install_parser.add_argument("--bootstrap-uv-url", required=True)
    install_parser.add_argument("--bootstrap-uv-sha256", required=True)
    install_parser.add_argument("--bootstrap-uv-binary-sha256", required=True)
    subparsers.add_parser("render-result",
                          help="format one captured install result as text")
    args = parser.parse_args(list(argv) if argv is not None else None)
    if args.command == "render-result":
        try:
            summary = format_install_result(sys.stdin.read())
        except InstallResultUnknown:
            sys.stdout.write(UNKNOWN_RESULT_TEXT)
            return 1
        sys.stdout.write(summary)
        return 0
    try:
        result = run_install_from_args(args)
    except InstallInterrupted as exc:
        print(json.dumps(_interrupted_result(args, exc.signum, exc.bootstrap_state),
                         ensure_ascii=False))
        return int(exc.code)
    except KeyboardInterrupt as exc:
        state = getattr(exc, "bootstrap_state", None) or {"committed": False}
        print(json.dumps(_interrupted_result(args, 2, state), ensure_ascii=False))
        return 130
    except BootstrapError as exc:
        state = getattr(exc, "bootstrap_state", None) or {}
        committed = bool(state.get("committed"))
        payload = {
            "status": "completed" if committed else "failed",
            "committed": committed,
            "durability": bool(state.get("durability")) if committed else False,
            "confirmation": False if committed else bool(state.get("confirmation", False)),
            "target": str(args.target),
            "platform": args.platform,
        }
        if committed:
            payload["warning"] = exc.payload()
        else:
            payload["error"] = exc.payload()
        print(json.dumps(payload, ensure_ascii=False))
        return 1
    print(json.dumps(result, ensure_ascii=False))
    if result.get("status") not in ("completed", "unchanged"):
        return 1
    if result.get("committed") and (not result.get("durability", True)
                                    or not result.get("confirmation", True)):
        return 1
    return 0


def run_install_from_args(args) -> dict:
    """Resolve the shell-provided target and platform, then install."""
    test_mode = os.environ.get("ONTOLOGY_TEST_ALLOW_HTTP") == "1"
    check_url(args.manifest_url, test_mode)
    target = resolve_target()
    expected_target = Path(os.path.normpath(os.path.abspath(str(args.target))))
    if str(target.runtime) != str(expected_target) or target.source != args.source:
        raise BootstrapError("TARGET_INVALID",
                             "the shell target does not match ONTOLOGY/HOME resolution",
                             {"expected": str(target.runtime), "passed": str(expected_target),
                              "source": target.source, "passedSource": args.source})
    try:
        project_root_matches = Path(args.project_root).resolve() == target.root.resolve()
    except OSError:
        project_root_matches = False
    if not project_root_matches:
        raise BootstrapError("TARGET_INVALID", "the shell project root does not match",
                             {"passed": str(args.project_root), "resolved": str(target.root)})
    platform = detect_platform()
    if platform.key != args.platform:
        raise BootstrapError("UNSUPPORTED_PLATFORM",
                             "the shell platform does not match the detected host",
                             {"passed": args.platform, "detected": platform.key})
    table = {
        "uvVersion": args.uv_version,
        "pythonVersion": args.python_version,
        "platforms": {
            platform.key: {
                "minimumSystem": dict(SUPPORTED_PLATFORMS[platform.key]["minimumSystem"]),
                "uvArchive": {"url": args.bootstrap_uv_url,
                              "sha256": str(args.bootstrap_uv_sha256).lower()},
                "uvBinary": {"sha256": str(args.bootstrap_uv_binary_sha256).lower()},
            },
        },
    }
    return install(manifest_path=args.manifest, manifest_url=args.manifest_url,
                   target=target, platform=platform, uv=args.uv,
                   managed_python=args.managed_python, python_version=args.python_version,
                   uv_sha256=args.bootstrap_uv_binary_sha256,
                   bootstrap_table=table, test_mode=test_mode)


if __name__ == "__main__":  # pragma: no cover - standalone controller artifact
    raise SystemExit(main())