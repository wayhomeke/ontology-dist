#!/usr/bin/env bash
# Ontology runtime bootstrap entry.
#
# This shell script is the part of the installer that must work before Python,
# uv or the ontology wheel exist. It preflights the host, the install target and
# the tools the bootstrap needs, then (in the completed installer) fetches the
# pinned uv archive and the release manifest. It never uses eval, never asks for
# sudo, and never writes outside the target runtime or the user-level entry.
#
# Exit status: 0 for completed/unchanged, 1 for a failed install, 2 for usage.
set -eu
shopt -s nullglob
export LC_ALL=C

# Output mode is decided before any download or target write. The default is
# the human-readable summary; ONTOLOGY_OUTPUT=json is the explicit machine
# protocol. No TTY is consulted because the installer is normally piped.
output_mode=text
if [ "${ONTOLOGY_OUTPUT+x}" = "x" ]; then
    case "$ONTOLOGY_OUTPUT" in
        text|json) output_mode=$ONTOLOGY_OUTPUT ;;
        *)
            printf 'usage error: ONTOLOGY_OUTPUT must be text or json\n' >&2
            exit 2
            ;;
    esac
fi

safe_text() {
    # Remove terminal control characters from a dynamic value before printing it.
    if command -v tr >/dev/null 2>&1; then
        printf '%s' "$1" | tr -d '\000-\037\177'
    else
        printf '%s' "$1"
    fi
}

json_fail() {
    # $1 = stable code, $2 = fixed message (no quotes); dynamic values go to stderr.
    if [ "$output_mode" = "json" ]; then
        printf '{"status":"failed","committed":false,"stage":"preflight","error":{"code":"%s","message":"%s"}}\n' \
            "$1" "$2"
        exit 1
    fi
    printf 'Ontology was not installed\n'
    printf '  Error: %s\n' "$(safe_text "$1")"
    printf '  Message: %s\n' "$(safe_text "$2")"
    printf '  No new version was activated.\n'
    printf '  Correct the problem and retry the install command.\n'
    exit 1
}

finish_controller() {
    # $1 = controller stdout, $2 = controller exit status, $3 = controller stderr file.
    # A non-zero controller result is kept, so a committed-but-not-confirmed
    # result is never flattened to success. Text mode formats a copy of the
    # captured JSON; the formatter never installs, recovers or rolls back.
    local output=$1 status=$2 error_file=$3 rendered render_status
    if [ -s "$error_file" ]; then
        cat "$error_file" >&2
    fi
    if [ "$output_mode" = "json" ]; then
        if [ -z "$output" ]; then
            json_fail CONTROLLER_FAILED "the bootstrap controller produced no result"
        fi
        printf '%s\n' "$output"
        exit "$status"
    fi
    if [ -z "$output" ]; then
        printf 'Ontology install result could not be confirmed\n'
        printf '  The bootstrap controller produced no result.\n'
        printf '  No rollback was attempted.\n'
        printf '  Retry the install command.\n'
        exit 1
    fi
    render_status=0
    rendered=$(printf '%s\n' "$output" \
        | "$managed_python" -I -B "$controller_script" render-result) || render_status=$?
    if [ "$render_status" -ne 0 ] || [ -z "$rendered" ]; then
        printf 'Ontology install result could not be confirmed\n'
        printf '  The bootstrap controller result could not be read.\n'
        printf '  No rollback was attempted.\n'
        if [ "$status" -ne 0 ]; then
            exit "$status"
        fi
        exit 1
    fi
    printf '%s\n' "$rendered"
    exit "$status"
}

note() {
    printf '%s\n' "$*" >&2
}

require_tool() {
    if ! command -v "$1" >/dev/null 2>&1; then
        json_fail MISSING_TOOL "required tool not found: $1"
    fi
}

version_at_least() {
    # $1 = actual dotted version, $2 = required dotted version.
    local actual=$1 required=$2
    local actual_major actual_minor required_major required_minor
    IFS=. read -r actual_major actual_minor _ <<<"$actual"
    IFS=. read -r required_major required_minor _ <<<"$required"
    if [ "${actual_major:-0}" -gt "${required_major:-0}" ]; then
        return 0
    fi
    if [ "${actual_major:-0}" -eq "${required_major:-0}" ] \
        && [ "${actual_minor:-0}" -ge "${required_minor:-0}" ]; then
        return 0
    fi
    return 1
}

normalize_path() {
    # Lexically normalise an absolute path without following symlinks.
    local input=$1 part joined=""
    local -a parts=() output=()
    IFS=/ read -r -a parts <<<"$input"
    for part in "${parts[@]}"; do
        case "$part" in
            ''|.) ;;
            ..) [ "${#output[@]}" -gt 0 ] && unset 'output[${#output[@]}-1]' || true ;;
            *) output+=("$part") ;;
        esac
    done
    for part in "${output[@]}"; do
        joined="$joined/$part"
    done
    printf '%s' "${joined:-/}"
}

check_path_components() {
    # Reject a symlink, a dangling link or a non-directory at any existing level.
    local path=$1 label=$2
    while :; do
        if [ -L "$path" ]; then
            json_fail TARGET_LINK_CONFLICT "symlink component in $label"
        fi
        if [ -e "$path" ] && [ ! -d "$path" ]; then
            json_fail TARGET_NOT_DIRECTORY "non-directory component in $label"
        fi
        [ "$path" = "/" ] && break
        path=$(dirname "$path")
    done
}

check_owned_tree_links() {
    # Every existing link inside an owned tree must resolve inside that tree, so
    # uv cannot write through a pre-placed nested link to the outside. Links
    # uv creates inside its own layout stay inside and are allowed.
    local root=$1 label=$2 link target resolved
    if [ ! -e "$root" ]; then
        return 0
    fi
    if [ -L "$root" ]; then
        json_fail RUNTIME_CONFLICT "owned root in $label is a symlink"
    fi
    while IFS= read -r -d '' link; do
        target=$(readlink "$link") || json_fail RUNTIME_CONFLICT "unreadable symlink in $label"
        case "$target" in
            /*) resolved=$target ;;
            *) resolved=$(dirname "$link")/$target ;;
        esac
        resolved=$(normalize_path "$resolved")
        case "$resolved" in
            "$root"|"$root"/*) ;;
            *) json_fail RUNTIME_CONFLICT "$label contains a symlink escaping its owned tree" ;;
        esac
    done < <(find "$root" -type l -print0 2>/dev/null)
}

nearest_existing_dir() {
    local path=$1
    while [ ! -e "$path" ] && [ "$path" != "/" ]; do
        path=$(dirname "$path")
    done
    printf '%s' "$path"
}

require_writable() {
    local path=$1 label=$2 existing
    existing=$(nearest_existing_dir "$path")
    if [ ! -d "$existing" ] || [ ! -w "$existing" ]; then
        json_fail TARGET_NOT_WRITABLE "$label is not writable"
    fi
}

check_owned_file() {
    local path=$1 root=$2 label=$3 parent
    case "$path" in
        "$root"/*) ;;
        *) json_fail RUNTIME_CONFLICT "$label is outside its runtime" ;;
    esac
    case "/$path/" in
        */../*) json_fail RUNTIME_CONFLICT "$label contains '..'" ;;
    esac
    if [ -L "$path" ] || [ ! -f "$path" ]; then
        json_fail RUNTIME_CONFLICT "$label is not a regular file"
    fi
    parent=$(dirname "$path")
    check_path_components "$parent" "$label parent"
}

check_manifest_url() {
    local url=$1 authority hostport host
    if [ -z "$url" ]; then
        json_fail MANIFEST_URL_INVALID "manifest URL is empty"
    fi
    case "$url" in
        *[[:cntrl:]]*) json_fail MANIFEST_URL_INVALID "manifest URL contains control characters" ;;
    esac
    authority=${url#*://}
    authority=${authority%%/*}
    case "$authority" in
        *@*) json_fail MANIFEST_URL_INVALID "manifest URL must not contain credentials" ;;
    esac
    case "$url" in
        https://*)
            ;;
        http://*)
            if [ "${ONTOLOGY_TEST_ALLOW_HTTP:-}" != "1" ]; then
                json_fail MANIFEST_URL_INVALID "manifest URL must use HTTPS unless ONTOLOGY_TEST_ALLOW_HTTP=1"
            fi
            hostport=${url#http://}
            hostport=${hostport%%/*}
            host=${hostport%%:*}
            case "$host" in
                127.0.0.1|localhost|'[::1]'|::1) ;;
                *) json_fail MANIFEST_URL_INVALID "plain HTTP is allowed only for loopback" ;;
            esac
            ;;
        *)
            json_fail MANIFEST_URL_INVALID "manifest URL scheme must be HTTPS"
            ;;
    esac
}

# --- tool preflight --------------------------------------------------------

for tool in curl tar gzip readlink mkdir mktemp rm ln chmod dirname uname grep head find tr; do
    require_tool "$tool"
done
if ! command -v sha256sum >/dev/null 2>&1; then
    require_tool shasum
fi

# --- platform preflight ----------------------------------------------------

BOOTSTRAP_GLIBC_MIN="2.27"
BOOTSTRAP_MACOS_ARM64_MIN="11.0"
BOOTSTRAP_MACOS_X86_64_MIN="10.9"

system=$(uname -s 2>/dev/null || true)
machine=$(uname -m 2>/dev/null || true)
case "$machine" in
    amd64|AMD64) machine=x86_64 ;;
    aarch64|AARCH64) machine=arm64 ;;
esac
platform=
case "$system" in
    Linux)
        [ "$machine" = "x86_64" ] || json_fail UNSUPPORTED_PLATFORM "unsupported Linux architecture"
        libc="$(getconf GNU_LIBC_VERSION 2>/dev/null || true)"
        if [ -z "$libc" ]; then
            libc="$(ldd --version 2>&1 | head -n 1 || true)"
        fi
        glibc=$(printf '%s\n' "$libc" | grep -oE '[0-9]+\.[0-9]+' | head -n 1 || true)
        if [ -z "$glibc" ]; then
            json_fail UNSUPPORTED_PLATFORM "Linux support requires glibc"
        fi
        if ! version_at_least "$glibc" "$BOOTSTRAP_GLIBC_MIN"; then
            json_fail UNSUPPORTED_PLATFORM "glibc is below the required $BOOTSTRAP_GLIBC_MIN"
        fi
        platform=linux-x86_64
        ;;
    Darwin)
        case "$machine" in
            arm64)
                minimum_macos=$BOOTSTRAP_MACOS_ARM64_MIN
                platform=darwin-arm64
                ;;
            x86_64)
                minimum_macos=$BOOTSTRAP_MACOS_X86_64_MIN
                platform=darwin-x86_64
                ;;
            *)
                json_fail UNSUPPORTED_PLATFORM "unsupported macOS architecture"
                ;;
        esac
        macos=$(sw_vers -productVersion 2>/dev/null || true)
        if [ -z "$macos" ]; then
            json_fail UNSUPPORTED_PLATFORM "cannot determine the macOS version"
        fi
        if ! version_at_least "$macos" "$minimum_macos"; then
            json_fail UNSUPPORTED_PLATFORM "macOS is below the required version"
        fi
        ;;
    *)
        json_fail UNSUPPORTED_PLATFORM "unsupported platform"
        ;;
esac
note "platform: $platform"

# --- target preflight ------------------------------------------------------

cwd=$(pwd -P)
if [ "${ONTOLOGY+x}" = "x" ]; then
    value=$ONTOLOGY
    if [ -z "$value" ]; then
        json_fail TARGET_INVALID "ONTOLOGY is set but empty"
    fi
    case "$value" in
        *[[:cntrl:]]*) json_fail TARGET_INVALID "ONTOLOGY contains control characters" ;;
    esac
    case "$value" in
        /*) root=$value ;;
        *) root=$cwd/$value ;;
    esac
    root=$(normalize_path "$root")
    if [ "$root" = "/" ]; then
        json_fail TARGET_INVALID "the installation root cannot be /"
    fi
    runtime=$root/.ontology/runtime
    source=project
    entry=$runtime/current/bin/ontology
    check_path_components "$runtime" "runtime"
else
    if [ -z "${HOME:-}" ]; then
        json_fail TARGET_INVALID "HOME is not set and ONTOLOGY is not set"
    fi
    case "$HOME" in
        *[[:cntrl:]]*) json_fail TARGET_INVALID "HOME contains control characters" ;;
    esac
    home=$(normalize_path "$HOME")
    root=$home
    runtime=$home/.local/share/ontology
    entry_dir=$home/.local/bin
    entry=$entry_dir/ontology
    source=user
    check_path_components "$runtime" "runtime"
    check_path_components "$entry_dir" "entry directory"
fi
note "target: $runtime ($source)"
note "entry: $entry"

# Owned subpaths must be real directories before any managed Python or cache
# write; a symlinked python/tmp/uv-cache/uv-tool would let uv write outside.
check_path_components "$runtime/python" "managed Python"
check_path_components "$runtime/tmp/uv-cache" "uv cache"
check_path_components "$runtime/tmp/uv-tool" "uv tool"
check_owned_tree_links "$runtime/python" "managed Python"
check_owned_tree_links "$runtime/tmp/uv-cache" "uv cache"
check_owned_tree_links "$runtime/tmp/uv-tool" "uv tool"
require_writable "$runtime" "runtime"
if [ "$source" = "user" ]; then
    require_writable "$entry_dir" "entry directory"
fi

# --- versioned bootstrap resource table ------------------------------------
# Generated at release time from distribution/bootstrap-resources.json. The
# Python controller hash pins the file that is executed by the managed Python.
BOOTSTRAP_UV_VERSION="0.10.9"
BOOTSTRAP_PYTHON_VERSION="3.12.13"
BOOTSTRAP_CONTROLLER_URL="https://wayhomeke.github.io/ontology-dist/releases/0.1.0/linux-x86_64/bootstrap.py"
BOOTSTRAP_CONTROLLER_SHA256="9440037986b91c07cfca4601e5277799af9568b67ee88a909aab3b68b0147de6"
BOOTSTRAP_UV_LINUX_X86_64_URL="https://wayhomeke.github.io/ontology-dist/releases/0.1.0/linux-x86_64/uv.tar.gz"
BOOTSTRAP_UV_LINUX_X86_64_SHA256="20d79708222611fa540b5c9ed84f352bcd3937740e51aacc0f8b15b271c57594"
BOOTSTRAP_UV_LINUX_X86_64_BINARY_SHA256="8f8aa2a27b00bf3b35880b2e943bb8fd58714abe0981f8467b90e75faab41131"
BOOTSTRAP_UV_DARWIN_ARM64_URL="https://github.com/astral-sh/uv/releases/download/0.10.9/uv-aarch64-apple-darwin.tar.gz"
BOOTSTRAP_UV_DARWIN_ARM64_SHA256="a92f61e9ac9b0f29668c15f56152e4a60143fca148ff5bfadb86718472c3f376"
BOOTSTRAP_UV_DARWIN_ARM64_BINARY_SHA256="bc50ab0e90f24491f0e794f5b8649722f8fd2bf483c53490c012b41b89151ef9"
BOOTSTRAP_UV_DARWIN_X86_64_URL="https://github.com/astral-sh/uv/releases/download/0.10.9/uv-x86_64-apple-darwin.tar.gz"
BOOTSTRAP_UV_DARWIN_X86_64_SHA256="9cc2de7d195fa157f98b306a8a1cb151ded93f488939b93363cebc8b9d598c28"
BOOTSTRAP_UV_DARWIN_X86_64_BINARY_SHA256="f72b816cfd0456de584e496d95bbb3b6a74b17f83719efafa0ba17e245649f74"

check_url_policy() {
    local url=$1 label=$2 authority hostport host
    if [ -z "$url" ]; then
        json_fail MANIFEST_URL_INVALID "$label is empty"
    fi
    case "$url" in
        *[[:cntrl:]]*) json_fail MANIFEST_URL_INVALID "$label contains control characters" ;;
    esac
    authority=${url#*://}
    authority=${authority%%/*}
    case "$authority" in
        *@*) json_fail MANIFEST_URL_INVALID "$label must not contain credentials" ;;
    esac
    case "$url" in
        https://*)
            ;;
        http://*)
            if [ "${ONTOLOGY_TEST_ALLOW_HTTP:-}" != "1" ]; then
                json_fail MANIFEST_URL_INVALID "$label must use HTTPS unless ONTOLOGY_TEST_ALLOW_HTTP=1"
            fi
            hostport=${url#http://}
            hostport=${hostport%%/*}
            case "$hostport" in
                \[*\]:*) host=${hostport%%]*}; host=${host#[} ;;
                *) host=${hostport%%:*} ;;
            esac
            case "$host" in
                127.0.0.1|localhost|::1) ;;
                *) json_fail MANIFEST_URL_INVALID "$label allows plain HTTP only for loopback" ;;
            esac
            ;;
        *)
            json_fail MANIFEST_URL_INVALID "$label scheme must be HTTPS"
            ;;
    esac
}

check_manifest_url() {
    check_url_policy "$1" "manifest URL"
}

fetch() {
    local url=$1 destination=$2 label=$3
    if ! curl -fsSL --proto "$curl_proto" --max-redirs 5 --retry 2 --retry-delay 1 \
        --connect-timeout 30 --max-time 600 -o "$destination" "$url"; then
        json_fail DOWNLOAD_FAILED "$label download failed; retry the command"
    fi
}

sha256_file() {
    local output
    if command -v sha256sum >/dev/null 2>&1; then
        output=$(sha256sum "$1")
    else
        output=$(shasum -a 256 "$1")
    fi
    printf '%s' "${output%% *}"
}

verify_hash() {
    local actual expected
    actual=$(sha256_file "$1" || true)
    actual=$(printf '%s' "$actual" | tr 'A-F' 'a-f')
    expected=$(printf '%s' "$2" | tr 'A-F' 'a-f')
    if [ -z "$actual" ] || [ "$actual" != "$expected" ]; then
        json_fail CHECKSUM_MISMATCH "$3 SHA-256 mismatch"
    fi
}

validate_uv_archive() {
    local archive=$1 list=$2 details=$3
    local top name detail first
    local -a entries=()
    if ! tar -tzf "$archive" > "$list" 2>/dev/null; then
        json_fail UV_ARCHIVE_UNSAFE "uv archive cannot be listed"
    fi
    if ! tar -tvzf "$archive" > "$details" 2>/dev/null; then
        json_fail UV_ARCHIVE_UNSAFE "uv archive cannot be inspected"
    fi
    entries=()
    while IFS= read -r name; do
        entries+=("$name")
    done < "$list"
    if [ "${#entries[@]}" -ne 3 ]; then
        json_fail UV_ARCHIVE_UNSAFE "uv archive has unexpected entries"
    fi
    top=${entries[0]}
    case "$top" in
        */) top=${top%/} ;;
        *) json_fail UV_ARCHIVE_UNSAFE "uv archive top entry is not a directory" ;;
    esac
    case "$top" in
        ''|*/*) json_fail UV_ARCHIVE_UNSAFE "uv archive has no single top directory" ;;
    esac
    local seen_top=0 seen_uv=0 seen_uvx=0
    for name in "${entries[@]}"; do
        case "$name" in
            /*|..|../*|*/../*|*/..)
                json_fail UV_ARCHIVE_UNSAFE "uv archive contains a traversing entry" ;;
        esac
        case "$name" in
            "$top"|"$top/") seen_top=1 ;;
            "$top/uv") seen_uv=1 ;;
            "$top/uvx") seen_uvx=1 ;;
            *) json_fail UV_ARCHIVE_UNSAFE "uv archive has unexpected entries" ;;
        esac
    done
    if [ "$seen_top$seen_uv$seen_uvx" != "111" ]; then
        json_fail UV_ARCHIVE_UNSAFE "uv archive is missing uv or uvx"
    fi
    while IFS= read -r detail; do
        first=${detail:0:1}
        case "$first" in
            d|-) ;;
            *) json_fail UV_ARCHIVE_UNSAFE "uv archive contains a link or device entry" ;;
        esac
    done < "$details"
}

check_runtime_layout() {
    local entry name
    if [ ! -e "$runtime" ]; then
        return 0
    fi
    if [ ! -d "$runtime" ]; then
        json_fail TARGET_NOT_DIRECTORY "the runtime path is not a directory"
    fi
    for entry in "$runtime"/* "$runtime"/.[!.]* "$runtime"/..?*; do
        name=${entry##*/}
        case "$name" in
            current|versions|python|tmp|install.lock) ;;
            *) json_fail RUNTIME_CONFLICT "existing runtime contains an unknown entry: $name" ;;
        esac
    done
}

# --- manifest URL preflight -------------------------------------------------

manifest_url=${ONTOLOGY_MANIFEST_URL:-https://ontology.fatehome.net/releases/stable.json}
check_manifest_url "$manifest_url"

# --- resource bootstrap -----------------------------------------------------

case "$platform" in
    linux-x86_64)
        uv_url=$BOOTSTRAP_UV_LINUX_X86_64_URL
        uv_sha=$BOOTSTRAP_UV_LINUX_X86_64_SHA256
        uv_binary_sha=$BOOTSTRAP_UV_LINUX_X86_64_BINARY_SHA256
        ;;
    darwin-arm64)
        uv_url=$BOOTSTRAP_UV_DARWIN_ARM64_URL
        uv_sha=$BOOTSTRAP_UV_DARWIN_ARM64_SHA256
        uv_binary_sha=$BOOTSTRAP_UV_DARWIN_ARM64_BINARY_SHA256
        ;;
    darwin-x86_64)
        uv_url=$BOOTSTRAP_UV_DARWIN_X86_64_URL
        uv_sha=$BOOTSTRAP_UV_DARWIN_X86_64_SHA256
        uv_binary_sha=$BOOTSTRAP_UV_DARWIN_X86_64_BINARY_SHA256
        ;;
esac
python_version=$BOOTSTRAP_PYTHON_VERSION
controller_url=$BOOTSTRAP_CONTROLLER_URL
controller_sha=$BOOTSTRAP_CONTROLLER_SHA256
curl_proto="=https"
if [ "${ONTOLOGY_TEST_ALLOW_HTTP:-}" = "1" ]; then
    uv_url=${ONTOLOGY_TEST_BOOTSTRAP_UV_URL:-$uv_url}
    uv_sha=${ONTOLOGY_TEST_BOOTSTRAP_UV_SHA256:-$uv_sha}
    uv_binary_sha=${ONTOLOGY_TEST_BOOTSTRAP_UV_BINARY_SHA256:-$uv_binary_sha}
    controller_url=${ONTOLOGY_TEST_BOOTSTRAP_CONTROLLER_URL:-$controller_url}
    controller_sha=${ONTOLOGY_TEST_BOOTSTRAP_CONTROLLER_SHA256:-$controller_sha}
    python_version=${ONTOLOGY_TEST_BOOTSTRAP_PYTHON_VERSION:-$python_version}
    curl_proto="=http,https"
fi
check_url_policy "$uv_url" "bootstrap uv URL"
check_url_policy "$controller_url" "bootstrap controller URL"

check_runtime_layout
if [ -L "$runtime/tmp" ] || { [ -e "$runtime/tmp" ] && [ ! -d "$runtime/tmp" ]; }; then
    json_fail RUNTIME_CONFLICT "runtime tmp is not a directory"
fi
if ! mkdir -p "$runtime/tmp"; then
    json_fail TARGET_NOT_WRITABLE "runtime tmp cannot be created"
fi
staging=$(mktemp -d "$runtime/tmp/install-sh.XXXXXX") || json_fail STAGING_FAILED "cannot create a staging directory"
cleanup() {
    [ -n "${staging:-}" ] && rm -rf "$staging"
}
trap cleanup EXIT
# Bash defers a trapped signal until the foreground command returns. During the
# controller stage the controller handles a caught INT/TERM itself and prints
# the result, so this trap must not exit and discard it; finish_controller then
# propagates the controller's own status and JSON. Before that stage a signal
# still aborts the bootstrap with 130.
controller_stage=0
trap 'if [ "${controller_stage:-0}" = "1" ]; then :; else cleanup; exit 130; fi' INT TERM HUP

fetch "$uv_url" "$staging/uv.tar.gz" "uv archive"
verify_hash "$staging/uv.tar.gz" "$uv_sha" "uv archive"
validate_uv_archive "$staging/uv.tar.gz" "$staging/uv.list" "$staging/uv.details"
mkdir "$staging/uv"
tar -xzf "$staging/uv.tar.gz" -C "$staging/uv"
uv_binary=$(find "$staging/uv" -mindepth 2 -maxdepth 2 -type f -name uv | head -n 1)
if [ -z "$uv_binary" ] || [ ! -x "$uv_binary" ]; then
    json_fail UV_ARCHIVE_UNSAFE "uv archive did not produce an executable uv"
fi
check_owned_file "$uv_binary" "$runtime" "uv binary"
verify_hash "$uv_binary" "$uv_binary_sha" "uv binary"

fetch "$controller_url" "$staging/bootstrap.py" "bootstrap controller"
verify_hash "$staging/bootstrap.py" "$controller_sha" "bootstrap controller"

# --- managed Python and controller -----------------------------------------

fetch "$manifest_url" "$staging/stable.json" "release manifest"

if [ "${ONTOLOGY+x}" = "x" ]; then
    export ONTOLOGY
fi
if ! mkdir -p "$staging/uv-home" "$staging/uv-tmp" "$runtime/python" \
    "$runtime/tmp/uv-cache" "$runtime/tmp/uv-tool"; then
    json_fail TARGET_NOT_WRITABLE "an owned runtime directory cannot be created"
fi

uv_run() {
    HOME="$staging/uv-home" TMPDIR="$staging/uv-tmp" TMP="$staging/uv-tmp" \
    TEMP="$staging/uv-tmp" UV_CACHE_DIR="$runtime/tmp/uv-cache" \
    UV_PYTHON_INSTALL_DIR="$runtime/python" UV_PYTHON_PREFERENCE=only-managed \
    UV_NO_CONFIG=1 UV_TOOL_DIR="$runtime/tmp/uv-tool" PIP_NO_INPUT=1 \
    PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1 "$@"
}

if ! uv_run "$uv_binary" python install --no-bin "$python_version" >&2; then
    json_fail PYTHON_INSTALL_FAILED "managed Python installation failed"
fi
managed_python=$(uv_run "$uv_binary" python find "$python_version" | head -n 1 || true)
case "/$managed_python/" in
    */../*) json_fail PYTHON_INSTALL_FAILED "uv returned a managed Python containing '..'" ;;
esac
case "$managed_python" in
    "$runtime/python/"*) ;;
    *) json_fail PYTHON_INSTALL_FAILED "uv returned a managed Python outside the runtime" ;;
esac
check_owned_file "$managed_python" "$runtime/python" "managed Python"
if [ ! -x "$managed_python" ]; then
    json_fail PYTHON_INSTALL_FAILED "the managed Python is not executable"
fi
managed_version=$("$managed_python" -c 'import sys; print(".".join(str(part) for part in sys.version_info[:3]))' 2>/dev/null || true)
if [ "$managed_version" != "$python_version" ]; then
    json_fail PYTHON_VERSION_MISMATCH "managed Python is not the pinned version"
fi

controller_script="$staging/bootstrap.py"
set +e
controller_stage=1
controller_output=$("$managed_python" -I -B "$staging/bootstrap.py" install \
    --manifest "$staging/stable.json" \
    --manifest-url "$manifest_url" \
    --target "$runtime" \
    --source "$source" \
    --project-root "$root" \
    --platform "$platform" \
    --uv "$uv_binary" \
    --managed-python "$managed_python" \
    --python-version "$python_version" \
    --uv-version "$BOOTSTRAP_UV_VERSION" \
    --bootstrap-uv-url "$uv_url" \
    --bootstrap-uv-sha256 "$uv_sha" \
    --bootstrap-uv-binary-sha256 "$uv_binary_sha" 2>"$staging/controller.err")
controller_status=$?
set -e
finish_controller "$controller_output" "$controller_status" "$staging/controller.err"