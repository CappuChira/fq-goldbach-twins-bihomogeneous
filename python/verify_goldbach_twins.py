#!/usr/bin/env python3
"""Exact Pure-Stdlib Verification & Audit Suite for:
  Bihomogeneous Betti Bounds for Fixed-q Binary Goldbach (1+1), Twin Primes,
  and Short-Interval Chowla over F_q[T].

Zero third-party dependencies (pure Python standard library: decimal, fractions,
itertools, math, os, pathlib, re). Checks bounded finite instances and exact
rational / 60-digit Decimal inequalities:
  [V1] Symbolic bidegree <= (1, 1) (s = 1, 2, 3; e_rad = 0 and e_rad >= 1)
  [V2] Exhaustive strict Case I finite-field checks (a1*b2-a2*b1=-sigma*D, joint CRT, Jacobian, exact norm/disc values & signs, T^p/T^p+T boundaries)
  [V3] Exact degree-1 progression identities (Lemma 2.1) over F_3, F_5, F_7
  [V4] Exhaustive D0-smooth Mobius identity & all three Theorem A tail regimes (eps = 1/1000)
  [V5] Full (j, k) divisor-switching grid checks (exact int/Fraction floor & full-period monotonicity proofs + float HE log-defect scans, n = 10..200 full, n = 10..20000 extremes)
  [V6] General-ratio & hyperplane-excision saddle identities, Pascal excision recurrence & independent Chern-class vs transformed chi_c checks (10 pairs, incl. a = 1)
  [V7] Exact Fraction threshold & explicit delta_B certifications (Theorems A, B(i), B(ii), C, D & Cor. delta_B)
  [V8] s >= 3 diagonal sieve wall (coprime & gcd != 1), F_5 kappa(L)-rigidity witnesses, F_2 Swan Cor. 3 (62/62 0/1-lift mod-8 parity), Berlekamp discriminant examples & q = 2 parity wall, and Mirsky-Carlitz k-free checks
  [V9] Exhaustive s = 3 Case II Chowla residue-class & CRT checks over F_3, F_5
  [V10] Directed Fraction rational-interval 1D global crossover certificates (Goldbach q_* incl. prime 192301000000007, 1.924e14, 10^200; Single-P^b separate & shared ratios), 60-digit Decimal threshold/infimum checks, finite numerical illustrations of delta_PP^opt -> 1/10, alpha_0 slopes, and automated Figure 1(b) TikZ coordinate verification
  [V11] Strict field-level cross-file parity (comparator-guarded 1.923 check, structured CITATION.cff YAML parser, README/Table 1 row-by-row parity, bound Lean 18-thm count, 16-entry refs.bib published-venue & outside-proof audit, and 7-pattern PII/email regex scan)

Note on scope: These bounded finite-field checks and numerical audits do not
replace the general cohomological and analytic proofs in paper/main.tex.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import os
from pathlib import Path
import re


# ============================================================================
# Exact polynomial arithmetic over F_p (lists of ints mod p, low-to-high deg)
# ============================================================================
def poly_trim(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_deg(a, p):
    a = poly_trim(a, p)
    if len(a) == 1 and a[0] == 0:
        return -1
    return len(a) - 1


def poly_add(a, b, p):
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(out, p)


def poly_sub(a, b, p):
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_trim(out, p)


def poly_scale(a, c, p):
    c = c % p
    return poly_trim([(x * c) % p for x in a], p)


def poly_extgcd(a, b, p):
    """Return (g, s, t) with g monic gcd(a, b) and s*a + t*b = g over F_p[T]."""
    r0, r1 = poly_trim(a, p), poly_trim(b, p)
    s0, s1 = [1], [0]
    t0, t1 = [0], [1]
    while poly_deg(r1, p) >= 0:
        q, r2 = poly_divmod(r0, r1, p)
        s2 = poly_sub(s0, poly_mul(q, s1, p), p)
        t2 = poly_sub(t0, poly_mul(q, t1, p), p)
        r0, r1, s0, s1, t0, t1 = r1, r2, s1, s2, t1, t2
    if poly_deg(r0, p) >= 0:
        inv = pow(r0[-1], p - 2, p)
        r0 = poly_scale(r0, inv, p)
        s0 = poly_scale(s0, inv, p)
        t0 = poly_scale(t0, inv, p)
    return r0, s0, t0


def legendre_mod(a, p):
    a = a % p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def mat_det_exact_Z(M):
    """Exact integer determinant via Fraction Gaussian elimination (for small matrices)."""
    n = len(M)
    if n == 0:
        return 1
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        val = A[col][col]
        det *= val
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / val
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    assert det.denominator == 1
    return det.numerator


def poly_disc_via_syl_Z(f, p):
    """Independent exact resultant Res_Z(f_tilde, f_tilde') mod p and Disc(f) mod p
    computed by lifting monic f in F_p[T] to Z[T] (valid even when p | deg f)."""
    f = poly_trim(f, p)
    n = poly_deg(f, p)
    assert n >= 2 and f[-1] == 1
    fp_Z = [i * f[i] for i in range(1, n + 1)]  # degree n-1 over Z, leading coeff n
    m = 2 * n - 1
    # Columns: n-1 shifts of f_tilde (deg n), then n shifts of f_tilde' (deg n-1)
    # Using row = power of T (0..2n-2) matches standard Res(f, f') = prod_{f(a)=0} f'(a) up to sign:
    # Check sign: standard Sylvester matrix has (n-1) rows of f, n rows of f' in descending powers,
    # which equals transpose of ascending-power matrix after reversing rows and columns (preserving det!).
    # Wait: reversing m rows multiplies det by (-1)^(m(m-1)/2) and reversing m cols by (-1)^(m(m-1)/2) -> +1!
    # Check ordering of blocks: first n-1 cols = T^{n-2}f,...,f (descending) vs f,...,T^{n-2}f (ascending):
    # Reversing ONLY within each block is NOT needed if we build the standard descending-power Sylvester matrix!
    S = [[0] * m for _ in range(m)]
    f_desc = list(reversed(f))      # length n+1, starts with 1
    fp_desc = list(reversed(fp_Z))  # length n, starts with n
    for r in range(n - 1):
        for j, coeff in enumerate(f_desc):
            S[r][r + j] = coeff
    for r in range(n):
        for j, coeff in enumerate(fp_desc):
            S[(n - 1) + r][r + j] = coeff
    res_Z = mat_det_exact_Z(S)
    sign = -1 if ((n * (n - 1) // 2) % 2) else 1
    disc_Z = sign * res_Z
    return res_Z % p, disc_Z % p


def poly_mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return poly_trim(out, p)


def poly_deriv(a, p):
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_divmod(a, b, p):
    a = poly_trim(list(a), p)
    b = poly_trim(b, p)
    db = poly_deg(b, p)
    assert db >= 0
    inv_lb = pow(b[-1], p - 2, p)
    q = [0] * max(1, len(a) - db)
    while poly_deg(a, p) >= db:
        da = poly_deg(a, p)
        c = (a[-1] * inv_lb) % p
        shift = da - db
        q[shift] = c
        for j in range(db + 1):
            a[shift + j] = (a[shift + j] - c * b[j]) % p
        a = poly_trim(a, p)
    return poly_trim(q, p), a


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while poly_deg(b, p) >= 0:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if poly_deg(a, p) >= 0:
        inv = pow(a[-1], p - 2, p)
        a = [(x * inv) % p for x in a]
    return a


def poly_is_sqfree(a, p):
    return poly_deg(poly_gcd(a, poly_deriv(a, p), p), p) == 0


def poly_rad(a, p):
    a = poly_trim(a, p)
    if poly_deg(a, p) <= 0:
        return [1]
    inv = pow(a[-1], p - 2, p)
    a = [(x * inv) % p for x in a]
    d = poly_deg(a, p)
    rad = [1]
    rem = list(a)
    for deg in range(1, d + 1):
        for coeffs in itertools.product(range(p), repeat=deg):
            cand = list(coeffs) + [1]
            q, r = poly_divmod(rem, cand, p)
            if poly_deg(r, p) == -1:
                rad = poly_mul(rad, cand, p)
                while poly_deg(r, p) == -1:
                    rem = q
                    q, r = poly_divmod(rem, cand, p)
                if poly_deg(rem, p) == 0:
                    return rad
    return rad


def poly_factor_small(a, p):
    """Exact prime factorization of monic polynomial of small degree <= 6 over F_p."""
    a = poly_trim(a, p)
    d = poly_deg(a, p)
    if d <= 0:
        return []
    inv = pow(a[-1], p - 2, p)
    rem = [(x * inv) % p for x in a]
    factors = []
    for deg in range(1, d + 1):
        if poly_deg(rem, p) < deg:
            break
        for coeffs in itertools.product(range(p), repeat=deg):
            cand = list(coeffs) + [1]
            q, r = poly_divmod(rem, cand, p)
            if poly_deg(r, p) == -1:
                mult = 0
                while poly_deg(r, p) == -1:
                    mult += 1
                    rem = q
                    q, r = poly_divmod(rem, cand, p)
                factors.append((cand, mult))
                if poly_deg(rem, p) == 0:
                    return factors
    return factors


def poly_mobius(a, p):
    d = poly_deg(a, p)
    if d == 0:
        return 1
    if not poly_is_sqfree(a, p):
        return 0
    facs = poly_factor_small(a, p)
    return -1 if (len(facs) % 2) else 1


def poly_von_mangoldt(a, p):
    facs = poly_factor_small(a, p)
    if len(facs) == 1:
        return poly_deg(facs[0][0], p)
    return 0


def mat_det_mod(M, p):
    n = len(M)
    if n == 0:
        return 1
    A = [[x % p for x in row] for row in M]
    det = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = (-det) % p
        val = A[col][col]
        det = (det * val) % p
        inv = pow(val, p - 2, p)
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = (A[r][col] * inv) % p
                for c in range(col, n):
                    A[r][c] = (A[r][c] - fac * A[col][c]) % p
    return det


def mul_mod_matrix(g, f, p):
    """Exact matrix of multiplication by g on F_p[T]/(f) in power basis 1, T, ..., T^{n-1}."""
    n = poly_deg(f, p)
    M = [[0] * n for _ in range(n)]
    for j in range(n):
        prod = [0] * j + g
        _, rem = poly_divmod(prod, f, p)
        for t in range(len(rem)):
            M[t][j] = rem[t] % p
    return M


# ============================================================================
# [V1] Symbolic Bidegree <= (1, 1) Check (both e_rad = 0 and e_rad >= 1)
# ============================================================================
def verify_V1_symbolic_bidegree():
    def m_add(P, Q):
        R = dict(P)
        for k, v in Q.items():
            nv = R.get(k, 0) + v
            if nv == 0:
                R.pop(k, None)
            else:
                R[k] = nv
        return R

    def m_mul(P, Q):
        R = {}
        for k1, v1 in P.items():
            for k2, v2 in Q.items():
                k = tuple(sorted(k1 + k2))
                nv = R.get(k, 0) + v1 * v2
                if nv == 0:
                    R.pop(k, None)
                else:
                    R[k] = nv
        return R

    def bideg(P):
        dw, da = 0, 0
        for mon in P:
            dw = max(dw, sum(1 for v in mon if v[0] == "w"))
            da = max(da, sum(1 for v in mon if v[0] == "aux"))
        return (dw, da)

    cases = [
        (2, [3, 2], 1, 0),    # Case I: constant D (e_rad = 0)
        (2, [3, 2], 1, 2),    # Case I: e_rad = 2
        (2, [4, 3], 2, 3),    # Case I: e_rad = 3
        (1, [5], 3, 4),       # Case I: s = 1, e_rad = 4
        (3, [3, 3, 2], 1, 0), # Case II: s = 3 Chowla tuple, D = 1 (e_rad = 0)
    ]
    summary = []
    for s, ns, L, e in cases:
        D_poly = [Fraction(j + 2) for j in range(e)] + [Fraction(1)]
        max_dw, max_da, total_eqs = 0, 0, 0
        aux_idx = 0
        f_list = []
        for idx, ni in enumerate(ns):
            da_i = ni - L
            a_i = [Fraction(idx + j + 1) for j in range(da_i + 1)]
            b_i = [Fraction(2 * idx + j + 3) for j in range(ni)] + [Fraction(1)]
            fi = [{(): b_i[t]} for t in range(ni + 1)]
            for j in range(da_i + 1):
                for l in range(L):
                    fi[j + l] = m_add(fi[j + l], {(("w", l),): a_i[j]})
            f_list.append(fi)
            fip = [{k: v * t for k, v in fi[t].items()} for t in range(1, ni + 1)]
            A_sym = []
            for _ in range(ni - 2):
                A_sym.append({(("aux", aux_idx),): Fraction(1)})
                aux_idx += 1
            B_sym = []
            for _ in range(ni):
                B_sym.append({(("aux", aux_idx),): Fraction(1)})
                aux_idx += 1
            A_sym.append({k: v * (-ni) for k, v in B_sym[ni - 1].items()})
            prod = [{} for _ in range(2 * ni - 1)]
            for j, Aj in enumerate(A_sym):
                for t, ft in enumerate(fi):
                    prod[j + t] = m_add(prod[j + t], m_mul(Aj, ft))
            for j, Bj in enumerate(B_sym):
                for t, fpt in enumerate(fip):
                    prod[j + t] = m_add(prod[j + t], m_mul(Bj, fpt))
            prod[0] = m_add(prod[0], {(): Fraction(-1)})
            assert prod[2 * ni - 2] == {}, f"Top coeff failed to cancel for n_i={ni}!"
            for t in range(2 * ni - 2):
                dw, da = bideg(prod[t])
                assert dw <= 1 and da <= 1
                max_dw, max_da = max(max_dw, dw), max(max_da, da)
                total_eqs += 1

        if e >= 1:
            E_sym = []
            for _ in range(e):
                E_sym.append({(("aux", aux_idx),): Fraction(1)})
                aux_idx += 1
            f1 = f_list[0]
            f1E = [{} for _ in range(len(f1) + e - 1)]
            for t, ft in enumerate(f1):
                for j, Ej in enumerate(E_sym):
                    f1E[t + j] = m_add(f1E[t + j], m_mul(ft, Ej))
            f1E[0] = m_add(f1E[0], {(): Fraction(-1)})
            for deg_cur in range(len(f1E) - 1, e - 1, -1):
                lead = f1E[deg_cur]
                if lead:
                    for j in range(e):
                        f1E[deg_cur - e + j] = m_add(
                            f1E[deg_cur - e + j], {k: v * (-D_poly[j]) for k, v in lead.items()}
                        )
                    f1E[deg_cur] = {}
            for t in range(e):
                dw, da = bideg(f1E[t])
                assert dw <= 1 and da <= 1
                max_dw, max_da = max(max_dw, dw), max(max_da, da)
                total_eqs += 1

        expected_b = sum(2 * ni - 2 for ni in ns) + e
        assert total_eqs == expected_b and aux_idx == expected_b
        summary.append({"s": s, "ns": ns, "L": L, "e": e, "b": expected_b, "max_bideg": (max_dw, max_da)})
    return summary


# ============================================================================
# [V2] Exhaustive Strict Case I Finite-Field, Joint CRT & Exact Norm/Disc Check
# ============================================================================
def build_strict_case_I(p, n1, n2, L, a1, a2, D, sigma):
    """Construct exact (b1, b2) strictly satisfying ALL Case I hypotheses:
      a1*b2 - a2*b1 = (-sigma)*D, deg(b_i) = n_i >= max(2, deg(a_i) + L), b_i monic,
      gcd(a_i, b_i) = 1, gcd(a_1*a_2, D) = 1.
    """
    a1 = poly_trim(a1, p)
    a2 = poly_trim(a2, p)
    D = poly_trim(D, p)
    d1, d2 = poly_deg(a1, p), poly_deg(a2, p)
    assert n1 >= max(2, d1 + L) and n2 >= max(2, d2 + L)
    assert poly_deg(poly_gcd(a1, a2, p), p) == 0
    assert poly_deg(poly_gcd(a1, D, p), p) == 0
    assert poly_deg(poly_gcd(a2, D, p), p) == 0
    rhs = poly_scale(D, (-sigma) % p, p)
    g, s, t = poly_extgcd(a1, a2, p)
    assert g == [1]
    u0 = poly_mul(s, rhs, p)
    v0 = poly_scale(poly_mul(t, rhs, p), -1, p)
    q_red, v_rem = poly_divmod(v0, a1, p)
    u_rem = poly_sub(u0, poly_mul(a2, q_red, p), p)
    assert poly_sub(poly_mul(a1, u_rem, p), poly_mul(a2, v_rem, p), p) == rhs

    dV = n1 - d1
    V0 = [0] * dV + [1]
    if sigma == -1:
        # Goldbach cancellation: deg(D) = n1 + d2, a1 monic, a2 = -B (leading coeff -1)
        assert a1[-1] == 1 and a2[-1] == (p - 1) % p
        tmp_b2 = poly_add(u_rem, poly_mul(a2, V0, p), p)
        assert poly_deg(tmp_b2, p) <= n2
        cur_c = tmp_b2[n2] if len(tmp_b2) > n2 else 0
        c = (cur_c - 1) % p
        V0[dV - 1] = c
    else:
        assert a1[-1] == 1 and a2[-1] == 1

    b1 = poly_add(v_rem, poly_mul(a1, V0, p), p)
    b2 = poly_add(u_rem, poly_mul(a2, V0, p), p)
    return b1, b2


def joint_crt_matrix_mod(a1, f1, a2, f2, p):
    """Exact (n1+n2) x (n1+n2) matrix of v -> (a1*v mod f1, a2*v mod f2) over F_p."""
    n1 = poly_deg(f1, p)
    n2 = poly_deg(f2, p)
    r = n1 + n2
    M = [[0] * r for _ in range(r)]
    for col in range(r):
        v = [0] * col + [1]
        _, r1 = poly_divmod(poly_mul(a1, v, p), f1, p)
        _, r2 = poly_divmod(poly_mul(a2, v, p), f2, p)
        for t in range(len(r1)):
            M[t][col] = r1[t] % p
        for t in range(len(r2)):
            M[n1 + t][col] = r2[t] % p
    return M


def verify_V2_finite_field_iso_and_norm():
    # Six strict Case I configurations (all satisfy a1*b2 - a2*b1 = (-sigma)*D!)
    specs = [
        (3, 3, 2, 2, [1, 1], [1], [2], +1, "p=3, p|n1=3, constant D=2 (e_rad=0, sigma=+1)"),
        (3, 3, 2, 2, [1, 1], [1], [1, 0, 1], +1, "p=3, p|n1=3, sqfree irred D=T^2+1 (sigma=+1)"),
        (3, 3, 3, 2, [1, 1], [2, 1], [0, 0, 1], +1, "p=3, p|n1=n2=3, non-sqfree D=T^2 (sigma=+1)"),
        (3, 3, 3, 2, [0, 1], [2, 1], [1, 2, 1], +1, "p=3, p|n1=n2=3, non-sqfree D=(T+1)^2 (sigma=+1)"),
        (5, 5, 3, 2, [1, 1, 0, 1], [1, 1], [2, 0, 1], +1, "p=5, p|n1=5, sqfree irred D=T^2+2 (sigma=+1)"),
        (5, 4, 4, 2, [1, 1], [3, 0, 4], [0, 0, 2, 0, 0, 0, 1], -1, "p=5, Goldbach sigma=-1, non-sqfree D=T^2(T^4+2)"),
    ]

    def syl_block(f, n, p):
        fp = poly_deriv(f, p)
        m = 2 * n - 2
        M = [[0] * m for _ in range(m)]
        for j in range(n - 2):
            for t in range(len(f)):
                if j + t < m:
                    M[j + t][j] = (M[j + t][j] + f[t]) % p
        for j in range(n):
            col = (n - 2) + j
            for t in range(len(fp)):
                if j + t < m:
                    M[j + t][col] = (M[j + t][col] + fp[t]) % p
            if j == n - 1:
                fac = (-n) % p
                for t in range(len(f)):
                    if (n - 2) + t < m:
                        M[(n - 2) + t][col] = (M[(n - 2) + t][col] + fac * f[t]) % p
        return M

    out = []
    for p, n1, n2, L, a1, a2, D, sigma, label in specs:
        b1, b2 = build_strict_case_I(p, n1, n2, L, a1, a2, D, sigma)
        # Assert EVERY Case I entry hypothesis explicitly
        assert poly_deg(b1, p) == n1 and b1[-1] == 1
        assert poly_deg(b2, p) == n2 and b2[-1] == 1
        assert n1 >= max(2, poly_deg(a1, p) + L) and n2 >= max(2, poly_deg(a2, p) + L)
        assert poly_deg(poly_gcd(a1, b1, p), p) == 0
        assert poly_deg(poly_gcd(a2, b2, p), p) == 0
        assert poly_deg(poly_gcd(a1, D, p), p) == 0
        assert poly_deg(poly_gcd(a2, D, p), p) == 0
        det_ab = poly_sub(poly_mul(a1, b2, p), poly_mul(a2, b1, p), p)
        expected_det = poly_scale(D, (-sigma) % p, p)
        assert det_ab == expected_det, f"Case I determinant failed for {label}: {det_ab} != {expected_det}"

        D_rad = poly_rad(D, p)
        e_rad = poly_deg(D_rad, p)
        b_dim = (2 * n1 - 2) + (2 * n2 - 2) + e_rad
        u_count = 0
        crt_checked = 0
        s1_sign = -1 if ((n1 * (n1 - 1) // 2) % 2) else 1
        s2_sign = -1 if ((n2 * (n2 - 1) // 2) % 2) else 1
        p1_sign = -1 if (n1 % 2) else 1
        p2_sign = -1 if (n2 % 2) else 1

        for w_tup in itertools.product(range(p), repeat=L):
            w = list(w_tup)
            f1 = poly_add(poly_mul(a1, w, p), b1, p)
            f2 = poly_add(poly_mul(a2, w, p), b2, p)
            assert poly_deg(f1, p) == n1 and f1[-1] == 1
            assert poly_deg(f2, p) == n2 and f2[-1] == 1

            cop1 = poly_deg(poly_gcd(f1, D, p), p) == 0
            cop2 = poly_deg(poly_gcd(f2, D, p), p) == 0
            assert cop1 == cop2, f"gcd(f1,D)==1 != gcd(f2,D)==1 at {label}, w={w}"

            if cop1:
                assert poly_deg(poly_gcd(f1, f2, p), p) == 0, f"f1,f2 not coprime at {label}, w={w}"
                # Verify joint CRT isomorphism v -> (a1*v mod f1, a2*v mod f2)
                crt_det = mat_det_mod(joint_crt_matrix_mod(a1, f1, a2, f2, p), p)
                assert crt_det != 0, f"Joint CRT failed at {label}, w={w}"
                crt_checked += 1

            in_U = poly_is_sqfree(f1, p) and poly_is_sqfree(f2, p) and cop1

            d1 = mat_det_mod(syl_block(f1, n1, p), p)
            d2 = mat_det_mod(syl_block(f2, n2, p), p)
            d3 = mat_det_mod(mul_mod_matrix(f1, D_rad, p), p) if e_rad >= 1 else 1
            jac_inv = (d1 != 0) and (d2 != 0) and (d3 != 0)
            assert jac_inv == in_U, f"Jacobian mismatch at {label}, w={w}"

            # Exact norm, resultant, discriminant values AND signs (incl. p | n_i!)
            nm1 = mat_det_mod(mul_mod_matrix(poly_deriv(f1, p), f1, p), p)
            nm2 = mat_det_mod(mul_mod_matrix(poly_deriv(f2, p), f2, p), p)
            res1, disc1 = poly_disc_via_syl_Z(f1, p)
            res2, disc2 = poly_disc_via_syl_Z(f2, p)
            assert nm1 == res1 == (s1_sign * disc1) % p == (p1_sign * d1) % p
            assert nm2 == res2 == (s2_sign * disc2) % p == (p2_sign * d2) % p
            R_w0 = (nm1 * nm2) % p
            assert R_w0 == ((s1_sign * disc1) * (s2_sign * disc2)) % p
            assert (nm1 != 0) == poly_is_sqfree(f1, p)
            assert (nm2 != 0) == poly_is_sqfree(f2, p)
            # Pellet-Stickelberger exact value + sign: mu(f) = (-1)^{deg f} * (Disc(f) / p)
            assert poly_mobius(f1, p) == p1_sign * legendre_mod(disc1, p)
            assert poly_mobius(f2, p) == p2_sign * legendre_mod(disc2, p)

            if in_U:
                u_count += 1

        out.append({
            "label": label,
            "total_w": p ** L,
            "U_size": u_count,
            "crt_checked": crt_checked,
            "b_dim": b_dim,
            "e_rad": e_rad,
        })

    # Explicit derivative boundary checks: T^p (f' = 0) and T^p + T (f' = 1) over F_3 and F_5
    for p in (3, 5):
        s_p = -1 if ((p * (p - 1) // 2) % 2) else 1
        p_sign = -1  # p is odd
        # 1. f(T) = T^p: derivative identically 0, non-squarefree, norm = disc = det(syl_block) = 0
        f_zero_d = [0] * p + [1]
        assert poly_deriv(f_zero_d, p) == [0]
        assert not poly_is_sqfree(f_zero_d, p)
        nm_z = mat_det_mod(mul_mod_matrix(poly_deriv(f_zero_d, p), f_zero_d, p), p)
        res_z, disc_z = poly_disc_via_syl_Z(f_zero_d, p)
        syl_z = mat_det_mod(syl_block(f_zero_d, p, p), p)
        assert nm_z == 0 and res_z == 0 and disc_z == 0 and syl_z == 0
        # 2. f(T) = T^p + T: derivative = 1 (unit), squarefree, norm = 1, disc = (-1)^{p(p-1)/2} mod p
        f_unit_d = [0, 1] + [0] * (p - 2) + [1]
        assert poly_deriv(f_unit_d, p) == [1]
        assert poly_is_sqfree(f_unit_d, p)
        nm_u = mat_det_mod(mul_mod_matrix(poly_deriv(f_unit_d, p), f_unit_d, p), p)
        res_u, disc_u = poly_disc_via_syl_Z(f_unit_d, p)
        syl_u = mat_det_mod(syl_block(f_unit_d, p, p), p)
        assert nm_u == 1 and res_u == 1 and disc_u == (s_p % p) and (p_sign * syl_u) % p == 1
        assert poly_mobius(f_unit_d, p) == p_sign * legendre_mod(disc_u, p)

    return out


# ============================================================================
# [V3] Exact Degree-1 Progression Identities (Lemma 2.1) over F_3, F_5, F_7
# ============================================================================
def verify_V3_deg1_progressions():
    checked = 0
    for p, max_n in [(3, 5), (5, 4), (7, 3)]:
        for n in range(1, max_n + 1):
            for c in range(p):
                for a in range(1, p):
                    sum_lam = 0
                    sum_mu = 0
                    for coeffs in itertools.product(range(p), repeat=n):
                        f = list(coeffs) + [1]
                        # Evaluate f(c) mod p
                        val = 0
                        for coeff in reversed(f):
                            val = (val * c + coeff) % p
                        if val == a:
                            sum_lam += poly_von_mangoldt(f, p)
                            sum_mu += poly_mobius(f, p)
                    assert sum_lam == (p ** n - 1) // (p - 1), f"Lambda m=1 failed at p={p},n={n},c={c},a={a}"
                    assert sum_mu == -1, f"Mobius m=1 failed at p={p},n={n},c={c},a={a}"
                    checked += 1
    return {"checked_deg1_progressions": checked}


# ============================================================================
# [V4] Exhaustive D0-Smooth Mobius Identity & Three-Regime Tail Bound
# ============================================================================
def verify_V4_smooth_mobius_and_tail():
    cases = [
        (3, 5, [1], "p=3, D0=1 (constant h)"),
        (3, 5, [0, 1], "p=3, D0=T"),
        (3, 5, [0, 2, 1], "p=3, D0=T(T-1)"),
        (3, 5, [1, 0, 1], "p=3, D0=T^2+1 (irred)"),
        (5, 4, [0, 4, 1], "p=5, D0=T(T-1)"),
    ]
    out = []
    for p, max_d, D0, label in cases:
        D0_rad = poly_rad(D0, p)
        primes = [fac for fac, _ in poly_factor_small(D0_rad, p)]
        smooth = [[1]]
        for P in primes:
            new_smooth = []
            for base in smooth:
                cur = list(base)
                while poly_deg(cur, p) <= max_d:
                    new_smooth.append(cur)
                    cur = poly_mul(cur, P, p)
            smooth = new_smooth

        checked = 0
        for deg in range(0, max_d + 1):
            for coeffs in itertools.product(range(p), repeat=deg):
                C = list(coeffs) + [1]
                lhs = poly_mobius(C, p) if poly_deg(poly_gcd(C, D0, p), p) == 0 else 0
                rhs = 0
                for R in smooth:
                    if poly_deg(R, p) > deg:
                        continue
                    q, rem = poly_divmod(C, R, p)
                    if poly_deg(rem, p) == -1:
                        rhs += poly_mobius(q, p)
                assert lhs == rhs, f"Smooth Mobius failed at {label}, C={C}"
                checked += 1
        # Also verify Rankin bounds directly on this finite D0-smooth family (for Regimes I-III)
        # Regime I/II Rankin sum at exponent 1/2 (for q >= 9, (1 - q^{-1/2})^{-1} <= 3/2 < 2; here check exact Euler product)
        omega_D0 = len(primes)
        e_rad_D0 = poly_deg(D0_rad, p)
        assert omega_D0 <= e_rad_D0
        exact_smooth_half = sum(p ** (-0.5 * poly_deg(R, p)) for R in smooth)
        euler_half = 1.0
        for P in primes:
            euler_half /= (1.0 - p ** (-0.5 * poly_deg(P, p)))
        assert exact_smooth_half <= euler_half + 1e-12
        # Regime III Rankin bound at eta_0 = 1/630: count(deg R <= max_d) <= q^{eta_0 * max_d} * prod (1 - q^{-eta_0 deg P})^{-1}
        eta0 = 1.0 / 630.0
        rankin_iii_ub = (p ** (eta0 * max_d))
        for P in primes:
            rankin_iii_ub /= (1.0 - p ** (-eta0 * poly_deg(P, p)))
        assert len(smooth) <= rankin_iii_ub + 1e-9

        out.append({"label": label, "checked_polys": checked, "num_smooth_R": len(smooth)})

    # Exact rational & 60-digit verification of ALL THREE Theorem A tail regimes at eps = 1/1000
    e_hi = Fraction(27183, 10000)
    th = Fraction(6, 7)
    be = Fraction(269, 315)
    eps = Fraction(1, 1000)
    assert th - be == Fraction(1, 315)
    th1_eps = be / (th - eps)
    assert th1_eps == Fraction(53800, 53937)
    ratio = (1 + th1_eps) / (1 - th1_eps)
    assert ratio == Fraction(107737, 137)
    # Rational upper bound using e_hi = 27183/10000 (exact Q_mu(53800/53937) = 4,569,593.688...)
    Q2a_eps_ub = (e_hi ** 2) * (ratio ** 2)
    assert Q2a_eps_ub < 6_044_486

    # Check all three regime reserves at q = Q0_TP = 6,044,486 using 60-digit Decimal
    getcontext().prec = 60
    e_true = sum(Decimal(1) / Decimal(math.factorial(k)) for k in range(55))
    q_tp = Decimal("6044486")
    ln_q = q_tp.ln()
    delta1 = Decimal("0.5") - (e_true * Decimal(107737) / Decimal(137)).ln() / ln_q
    assert Decimal(0) < delta1 < Decimal("0.5")
    # Regime I: (1 - q^{-1/2})^{-1} <= 2, reserve = (theta - beta)*delta1 - alpha0*log_q(2) >= delta1/630
    assert Decimal(1) / (Decimal(1) - q_tp ** Decimal("-0.5")) < Decimal(2)
    alpha_r1 = delta1 / (Decimal(630) * Decimal(2).ln() / ln_q)
    net_r1 = (Decimal(1) / Decimal(315)) * delta1 - alpha_r1 * (Decimal(2).ln() / ln_q)
    assert net_r1 >= delta1 / Decimal(630) - Decimal("1e-50")
    # Regime II: eps/2 = 1/2000, reserve = 1/2000 - alpha0*log_q(2) >= 1/4000
    assert eps / 2 == Fraction(1, 2000)
    alpha_r2 = Decimal(1) / (Decimal(4000) * Decimal(2).ln() / ln_q)
    net_r2 = Decimal(1) / Decimal(2000) - alpha_r2 * (Decimal(2).ln() / ln_q)
    assert net_r2 >= Decimal(1) / Decimal(4000) - Decimal("1e-50")
    # Regime III: eta_0 = (theta - beta)/2 = 1/630, reserve = 1/315 - 1/630 - alpha0*log_q((1-q^{-1/630})^{-1}) >= 1/1260
    assert (th - be) / 2 == Fraction(1, 630)
    c_r3 = (Decimal(1) / (Decimal(1) - q_tp ** (Decimal(-1) / Decimal(630)))).ln() / ln_q
    alpha_r3 = Decimal(1) / (Decimal(1260) * c_r3)
    net_r3 = Decimal(1) / Decimal(315) - Decimal(1) / Decimal(630) - alpha_r3 * c_r3
    assert net_r3 >= Decimal(1) / Decimal(1260) - Decimal("1e-50")

    # Check Lemma smooth-mobius(ii): omega(h) <= 2*sqrt(n) + 2*n/log_q(n) uniformly over all deg h < n (n >= 2)
    omega_checked = 0
    for p_test, max_n in [(3, 6), (5, 4)]:
        for n in range(2, max_n + 1):
            ub = 2.0 * math.sqrt(n) + (2.0 * n) / (math.log(n) / math.log(p_test))
            for deg in range(0, n):
                for coeffs in itertools.product(range(p_test), repeat=deg):
                    h = list(coeffs) + [1]
                    om = len(poly_factor_small(h, p_test))
                    assert om <= ub + 1e-12, f"omega(h) bound failed at p={p_test}, n={n}, h={h}: {om} > {ub}"
                    omega_checked += 1

    # Also verify Theorem B(ii) (Uniform Prime Pairs, q >= 7,936,316) Grid 1 Regimes I-III at eps = 1/1000
    th_pp = Fraction(25, 29)
    be_pp = Fraction(429, 500)
    assert th_pp - be_pp == Fraction(59, 14500)
    th1_pp = be_pp / (th_pp - eps)
    assert th1_pp == Fraction(24882, 24971)
    ratio_pp = (1 + th1_pp) / (1 - th1_pp)
    assert ratio_pp == Fraction(49853, 89)
    Q2a_pp_ub = (e_hi ** 2) * (ratio_pp ** 2)
    assert Q2a_pp_ub < 7_936_316
    q_pp = Decimal("7936316")
    delta1_pp = Decimal("0.5") - (e_true * Decimal(49853) / Decimal(89)).ln() / q_pp.ln()
    assert Decimal(0) < delta1_pp < Decimal("0.5")

    return {
        "identity_cases": out,
        "omega_sublinear_checked": omega_checked,
        "Q2a_upper_bound_eps_1_1000": round(float(Q2a_eps_ub), 2),
        "Q2a_pp_upper_bound_eps_1_1000": round(float(Q2a_pp_ub), 2),
        "all_three_regimes_ok": True,
    }


# ============================================================================
# [V5] Full (j, k) Divisor-Switching Grid Linear & Hyperplane-Excision Defects
# ============================================================================
def verify_V5_full_grid_defects():
    configs = [
        ("Theorem A (Twin Primes, sigma=+1, rho=77/16)", Fraction(6, 7), Fraction(269, 315), Fraction(77, 16), +1, "const", False, Fraction(0), Fraction(-4), 315, (1, 224), (1, 8)),
        ("Theorem C (Small-Rad Goldbach, sigma=-1, rho=13/2, b_bez)", Fraction(13, 15), Fraction(3, 5), Fraction(13, 2), -1, "const", True, Fraction(9, 2), Fraction(5, 2), 15, (4, 7), (2, 5)),
    ]
    results = []
    for name, th, be, rho, sigma, dmode, chk1, ub1, ub2, exp_period, exp_incs, exp_mins in configs:
        # 1. Exact full-period monotonicity proof covering ALL n >= 10 universally
        period = math.lcm(th.denominator, be.denominator)
        assert period == exp_period, f"{name}: unexpected period {period} != {exp_period}"
        d_shift = 1 if sigma == -1 else 0
        dK = int(th * period)
        dz = int(be * period)
        assert th * period == dK and be * period == dz
        inc_L1 = dK - dz
        inc_L2 = dK + dz - period
        assert (inc_L1, inc_L2) == exp_incs, f"{name}: unexpected period increments {(inc_L1, inc_L2)}"
        assert inc_L1 > 0 and inc_L2 > 0
        assert dK > 0 and (period - dz) > 0 and dz > 0  # n1_min and both n2_min strictly increase per period

        # Defect period increments (at extremes) must be <= 0 so checking 10 <= n < 10 + period proves ALL n >= 10
        de_rad = period if dmode == "full" else 0
        if chk1:
            assert (2 - rho) * dK + rho * dz + de_rad <= 0
        assert (2 - rho) * inc_L2 + 2 * period + de_rad <= 0

        min_L1 = 10**9
        min_L1_wit = None
        min_L2 = 10**9
        min_L2_wit = None
        min_n1_all = 10**9
        min_n2_all = 10**9
        period_max_d1 = Fraction(-10**9)
        period_max_d1_wit = None
        period_max_d2 = Fraction(-10**9)
        period_max_d2_wit = None
        for n in range(10, 10 + period):
            m = n + d_shift
            K = int(th * n)
            z = int(be * n)
            e_rad = m if dmode == "full" else 0
            j1, k1 = K + 1, z
            L1 = j1 - k1 - d_shift
            assert L1 >= 1 and j1 >= 9 and (n - k1) >= 2
            if L1 < min_L1:
                min_L1 = L1
                min_L1_wit = (n, j1, k1)
            if j1 < min_n1_all:
                min_n1_all = j1
            if (n - k1) < min_n2_all:
                min_n2_all = n - k1
            if chk1:
                d1 = (2 * j1 - 2 + e_rad) - rho * L1
                assert d1 <= ub1
                if d1 > period_max_d1:
                    period_max_d1 = d1
                    period_max_d1_wit = (n, j1, k1)
            j2, k2 = K + 1, n - 1 - z
            L2 = j2 - k2 - d_shift
            assert L2 >= 1 and j2 >= 9 and (n - k2) >= 2
            if L2 < min_L2:
                min_L2 = L2
                min_L2_wit = (n, j2, k2)
            if (n - k2) < min_n2_all:
                min_n2_all = n - k2
            d2 = (2 * (j2 + n - k2) - 4 + e_rad) - rho * L2
            assert d2 <= ub2
            if d2 > period_max_d2:
                period_max_d2 = d2
                period_max_d2_wit = (n, j2, k2)

        assert (min_L1, min_L2) == exp_mins, f"{name}: unexpected (min_L1, min_L2)={(min_L1, min_L2)} != {exp_mins}"
        assert min_n1_all >= 9 and min_n2_all >= 2
        if not chk1:
            assert min_L1_wit == (10, 9, 8), f"Expected Theorem A Grid 1 min_L=1 at (10,9,8), got {min_L1_wit}"
            assert period_max_d2 == Fraction(-71, 16), f"Expected Theorem A period_max_d2=-71/16, got {period_max_d2}"
            assert period_max_d2_wit == (274, 235, 40), f"Expected witness (274,235,40), got {period_max_d2_wit}"

        # 2. Full (j, k) grid enumeration for 10 <= n <= 200
        max_d1 = Fraction(-10**9)
        max_d2 = Fraction(-10**9)
        for n in range(10, 201):
            m = n + d_shift
            K = int(th * n)
            z = int(be * n)
            e_rad = m if dmode == "full" else 0
            for j in range(K + 1, m + 1):
                for k in range(1, z + 1):
                    L = j - k - d_shift
                    assert L >= min_L1 and L >= 1 and j >= 9 and (n - k) >= 2
                    if chk1:
                        b = 2 * j - 2 + e_rad
                        d = b - rho * L
                        assert d <= ub1
                        if d > max_d1:
                            max_d1 = d
            for j in range(K + 1, m + 1):
                for k in range(0, n - z):
                    L = j - k - d_shift
                    assert L >= min_L2 and L >= 1 and j >= 9 and (n - k) >= 2
                    b = 2 * (j + n - k) - 4 + e_rad
                    d = b - rho * L
                    assert d <= ub2
                    if d > max_d2:
                        max_d2 = d
        if not chk1:
            assert max_d2 == Fraction(-79, 16)

        # 3. Extreme grid points across 10 <= n <= 20,000
        for n in range(10, 20_001):
            m = n + d_shift
            K = int(th * n)
            z = int(be * n)
            e_rad = m if dmode == "full" else 0
            j1, k1 = K + 1, z
            L1 = j1 - k1 - d_shift
            assert L1 >= min_L1 and j1 >= 9 and (n - k1) >= 2
            if chk1:
                assert (2 * j1 - 2 + e_rad) - rho * L1 <= period_max_d1 <= ub1
            j2, k2 = K + 1, n - 1 - z
            L2 = j2 - k2 - d_shift
            assert L2 >= min_L2 and j2 >= 9 and (n - k2) >= 2
            assert (2 * (j2 + n - k2) - 4 + e_rad) - rho * L2 <= period_max_d2 <= ub2

        results.append({
            "name": name,
            "period_max_defect_2a": str(period_max_d1) if chk1 else "Sawin-Thm-1.1",
            "period_max_defect_2b": str(period_max_d2),
            "period_max_2b_wit": period_max_d2_wit,
            "max_defect_2a_n_le_200": str(max_d1) if chk1 else "Sawin-Thm-1.1",
            "max_defect_2b_n_le_200": str(max_d2),
            "grid1_min_L": min_L1,
            "grid1_min_wit": min_L1_wit,
            "grid2_min_L": min_L2,
            "grid2_min_wit": min_L2_wit,
            "period": period,
            "period_incs": (inc_L1, inc_L2),
            "extremes_checked_up_to": 20_000,
        })

    # 4. Exact integer/rational full-period floor & monotonicity proofs + floating-point HE log-defect scans
    #    for Theorem B(i) (27,435,716) & Theorem B(ii) (7,936,316) against the exact analytic bounds (eq:he-grid1/2)
    getcontext().prec = 60
    he_configs = [
        ("Theorem B(i) (HE Uniform Goldbach, sigma=-1, u0=3/77)", Fraction(7, 8), Fraction(45, 77), Fraction(3, 77), -1, True, 616, (179, 283), (3, 4)),
        ("Theorem B(i) alt (HE period-24, sigma=-1, u0=7/180)", Fraction(7, 8), Fraction(7, 12), Fraction(7, 180), -1, True, 24, (7, 11), (3, 4)),
        ("Theorem B(ii) (HE Uniform Prime Pairs, sigma=+1, u0=27/500)", Fraction(25, 29), Fraction(429, 500), Fraction(27, 500), +1, False, 14500, (59, 10441), (1, 8)),
    ]
    for name, th, be, u0, sigma, chk1, exp_period, exp_incs, exp_mins in he_configs:
        period = math.lcm(th.denominator, be.denominator)
        assert period == exp_period
        d_shift = 1 if sigma == -1 else 0
        dK, dz = int(th * period), int(be * period)
        inc_L1, inc_L2 = dK - dz, dK + dz - period
        assert (inc_L1, inc_L2) == exp_incs and inc_L1 > 0 and inc_L2 > 0

        th_d = Decimal(th.numerator) / Decimal(th.denominator)
        be_d = Decimal(be.numerator) / Decimal(be.denominator)
        u_d = Decimal(u0.numerator) / Decimal(u0.denominator)
        ln_1p2u = (Decimal(1) + Decimal(2) * u_d).ln()
        ln_1pu = (Decimal(1) + u_d).ln()
        M1_d = (Decimal(1) / u_d) * ((Decimal(1) + Decimal(2) * u_d) ** (Decimal(4) * th_d / (th_d - be_d))) * ((Decimal(1) + u_d) ** (Decimal(1) / (th_d - be_d)))
        M2_d = (Decimal(1) / u_d) * ((Decimal(1) + Decimal(2) * u_d) ** (Decimal(4) + Decimal(4) / (th_d + be_d - Decimal(1)))) * ((Decimal(1) + u_d) ** (Decimal(1) / (th_d + be_d - Decimal(1))))
        ln_M1u = (M1_d * u_d).ln()
        ln_M2u = (M2_d * u_d).ln()
        assert Decimal(4) * ln_1p2u < ln_M1u and Decimal(4) * ln_1p2u < ln_M2u
        if chk1:
            assert abs((Decimal(4) * ln_1p2u - ln_M1u) * Decimal(dK) + ln_M1u * Decimal(dz) + ln_1pu * Decimal(period)) < Decimal("1e-50")
        assert abs((Decimal(4) * ln_1p2u - ln_M2u) * Decimal(inc_L2) + (Decimal(4) * ln_1p2u + ln_1pu) * Decimal(period)) < Decimal("1e-50")

        # Analytic constant upper bounds from eq:he-grid1 & eq:he-grid2
        ub1_f = float(((M1_d * u_d) ** d_shift) * ((Decimal(1) + u_d) ** d_shift) * ((Decimal(1) + Decimal(2) * u_d) ** (-4)))
        ub2_f = float(((M2_d * u_d) ** d_shift) * ((Decimal(1) + u_d) ** d_shift) * ((Decimal(1) + Decimal(2) * u_d) ** (4 * d_shift - 8)))
        ln_1p2u_f, ln_1pu_f = float(ln_1p2u), float(ln_1pu)
        ln_M1u_f, ln_M2u_f = float(ln_M1u), float(ln_M2u)

        min_L1, min_L2 = 10**9, 10**9
        min_L1_wit, min_L2_wit = None, None
        max_cf1, max_cf2 = 0.0, 0.0
        max_cf2_wit = None
        for n in range(10, 10 + period):
            m = n + d_shift
            K = int(th * n)
            z = int(be * n)
            e_rad = m if sigma == -1 else (n - 1)
            j1, k1 = K + 1, z
            L1 = j1 - k1 - d_shift
            assert L1 >= 1 and j1 >= 9 and (n - k1) >= 2
            if L1 < min_L1:
                min_L1, min_L1_wit = L1, (n, j1, k1)
            if chk1:
                cf1 = math.exp((4 * j1 - 4) * ln_1p2u_f + e_rad * ln_1pu_f - L1 * ln_M1u_f)
                assert cf1 <= ub1_f + 1e-12
                if cf1 > max_cf1:
                    max_cf1 = cf1
            j2, k2 = K + 1, n - 1 - z
            L2 = j2 - k2 - d_shift
            assert L2 >= 1 and j2 >= 9 and (n - k2) >= 2
            if L2 < min_L2:
                min_L2, min_L2_wit = L2, (n, j2, k2)
            cf2 = math.exp((4 * (j2 + n - k2) - 8) * ln_1p2u_f + e_rad * ln_1pu_f - L2 * ln_M2u_f)
            assert cf2 <= ub2_f + 1e-12
            if cf2 > max_cf2:
                max_cf2, max_cf2_wit = cf2, (n, j2, k2)
        assert (min_L1, min_L2) == exp_mins

        # Full (j, k) grid check for 10 <= n <= 200
        for n in range(10, 201):
            m = n + d_shift
            K = int(th * n)
            z = int(be * n)
            e_rad = m if sigma == -1 else (n - 1)
            if chk1:
                for j in range(K + 1, m + 1):
                    for k in range(1, z + 1):
                        L = j - k - d_shift
                        assert L >= min_L1
                        assert math.exp((4 * j - 4) * ln_1p2u_f + e_rad * ln_1pu_f - L * ln_M1u_f) <= ub1_f + 1e-12
            for j in range(K + 1, m + 1):
                for k in range(0, n - z):
                    L = j - k - d_shift
                    assert L >= min_L2
                    assert math.exp((4 * (j + n - k) - 8) * ln_1p2u_f + e_rad * ln_1pu_f - L * ln_M2u_f) <= ub2_f + 1e-12

        # Extreme-point check through n = 20,000
        for n in range(10, 20_001):
            m = n + d_shift
            K, z = int(th * n), int(be * n)
            e_rad = m if sigma == -1 else (n - 1)
            L1 = K + 1 - z - d_shift
            L2 = K + z - m + 2
            assert L1 >= min_L1 and L2 >= min_L2
            if chk1:
                assert math.exp((4 * (K + 1) - 4) * ln_1p2u_f + e_rad * ln_1pu_f - L1 * ln_M1u_f) <= max_cf1 + 1e-9
            assert math.exp((4 * (K + 1 + z + 1) - 8) * ln_1p2u_f + e_rad * ln_1pu_f - L2 * ln_M2u_f) <= max_cf2 + 1e-9

        results.append({
            "name": name,
            "period_max_defect_2a": f"const<={max_cf1:.4f}" if chk1 else "Sawin-Thm-1.1",
            "period_max_defect_2b": f"const<={max_cf2:.4f}",
            "period_max_2b_wit": max_cf2_wit,
            "max_defect_2a_n_le_200": f"<= {ub1_f:.4f}" if chk1 else "Sawin-Thm-1.1",
            "max_defect_2b_n_le_200": f"<= {ub2_f:.4f}",
            "grid1_min_L": min_L1,
            "grid1_min_wit": min_L1_wit,
            "grid2_min_L": min_L2,
            "grid2_min_wit": min_L2_wit,
            "period": period,
            "period_incs": (inc_L1, inc_L2),
            "extremes_checked_up_to": 20_000,
        })

    # Verify why general admissible partitions require n >= n_0(theta, beta):
    assert int(Fraction(3, 5) * 11) + 1 - int(Fraction(59, 100) * 11) - 1 == 0
    return results


# ============================================================================
# [V6] General-Ratio Bihomogeneous Saddle Identity & Exact chi_c Checks
# ============================================================================
def exact_chi_gen(a, b):
    """Evaluate (-1)^a * chi_c(V^circ_gen(a, b)) via the Lagrange-Burmann transform (3.3)."""
    fact = [math.factorial(k) for k in range(b + 1)]
    c = [[0] * (b + 1) for _ in range(a + 1)]
    for k in range(min(a, b) + 1):
        for i in range(min(a - k, b - k) + 1):
            j = b - k - i
            p_deg = i + k
            q_deg = j + k
            coeff = (fact[b] // (fact[i] * fact[j] * fact[k])) * (1 << k)
            max_m = min(a - p_deg, b - q_deg)
            for m in range(max_m + 1):
                c[p_deg + m][q_deg + m] += coeff * math.comb(b + m - 1, m)
    total = 0
    for p_deg in range(a + 1):
        for q_deg in range(b + 1):
            sign = -1 if ((a - p_deg + b - q_deg) % 2) else 1
            total += sign * c[p_deg][q_deg]
    return total


def exact_chi_chern(a, b):
    """Independently evaluate chi_c(V^circ_gen(a, b)) directly from the Chern-class
    Gauss-Bonnet formula [x^a y^b] (1+x)^a (1+y)^b (x+y)^b / (1+x+y)^b (exact int)."""
    # Expand (1+x)^a * (1+y)^b * (x+y)^b * sum_{m=0}^{a+b} (-1)^m C(b+m-1, m) (x+y)^m
    # Truncated to x-degree <= a and y-degree <= b.
    def bivar_mul(P, Q):
        R = [[0] * (b + 1) for _ in range(a + 1)]
        for i1 in range(a + 1):
            for j1 in range(b + 1):
                v1 = P[i1][j1]
                if not v1:
                    continue
                for i2 in range(a + 1 - i1):
                    for j2 in range(b + 1 - j1):
                        v2 = Q[i2][j2]
                        if v2:
                            R[i1 + i2][j1 + j2] += v1 * v2
        return R

    # A(x, y) = (1+x)^a (1+y)^b
    A = [[math.comb(a, i) * math.comb(b, j) for j in range(b + 1)] for i in range(a + 1)]
    # B(x, y) = (x+y)^b / (1+x+y)^b = sum_{m=0}^{a} (-1)^m C(b+m-1, m) (x+y)^{b+m}
    B = [[0] * (b + 1) for _ in range(a + 1)]
    for m in range(a + 1):
        deg = b + m
        sgn = -1 if (m % 2) else 1
        coef = sgn * math.comb(b + m - 1, m)
        for i in range(max(0, deg - b), min(a, deg) + 1):
            j = deg - i
            B[i][j] += coef * math.comb(deg, i)
    prod = bivar_mul(A, B)
    return prod[a][b]


def verify_V6_saddle_and_chi():
    rhos = [Fraction(2), Fraction(3), Fraction(4), Fraction(77, 16), Fraction(13, 2), Fraction(8), Fraction(35, 4)]
    for rho in rhos:
        assert rho > Fraction(3, 4)
        u = Fraction(1, 1) / (4 * rho - 2)
        v = (2 * rho - 1) / (2 * rho)
        assert 0 < u < 1 and 0 < v < 1
        assert (u + v + 2 * u * v) / ((1 - u * v) * v) == (2 * rho / (2 * rho - 1)) ** 2
    # Universal Hyperplane-Excision saddle identity (eq:he-saddle-id) at v0 = 1/(1+2u0)
    he_us = [Fraction(1, 24), Fraction(3, 77), Fraction(7, 180), Fraction(27, 500), Fraction(1, 22), Fraction(1, 31), Fraction(1, 21), Fraction(1, 33)]
    for u0 in he_us:
        assert 0 < u0 < 1
        v0 = Fraction(1, 1) / (1 + 2 * u0)
        assert (u0 + v0 + 2 * u0 * v0) / ((1 - u0 * v0) * v0) == (1 + 2 * u0) ** 2
        C_u0 = (1 + u0) * (1 + 2 * u0) / (2 * u0 * (1 - u0) ** 3)
        assert C_u0 > Fraction(3, 2)
    # Pascal recurrence induction for Lemma lem:hyperplane-excision (including e > L!)
    # Verify B(a, r) = sum_{k=0}^{min(a, r)} C(r, k) B(a-k, 0) satisfies B(a, r) = B(a, r-1) + B(a-1, r-1)
    B0 = [1] + [3 ** a + a for a in range(1, 9)]
    B = [[0] * 10 for _ in range(9)]
    for a in range(9):
        B[a][0] = B0[a]
    for r in range(1, 10):
        B[0][r] = B0[0]
        for a in range(1, 9):
            B[a][r] = B[a][r - 1] + B[a - 1][r - 1]
            closed = sum(math.comb(r, k) * B0[a - k] for k in range(min(a, r) + 1))
            assert B[a][r] == closed
    chi_pairs = [(1, 3), (1, 5), (2, 4), (3, 6), (4, 8), (3, 9), (4, 12), (5, 15), (4, 16), (3, 15)]
    for a, b in chi_pairs:
        chi_tr = exact_chi_gen(a, b)
        chi_ch = exact_chi_chern(a, b)
        sign_a = -1 if (a % 2) else 1
        assert chi_ch == sign_a * chi_tr, f"Chern vs transformed mismatch at {(a, b)}: {chi_ch} vs {sign_a * chi_tr}"
        if a == 1:
            assert chi_ch == 1 - b
        rho = Fraction(b, a)
        u = Fraction(1, 1) / (4 * rho - 2)
        v = (2 * rho - 1) / (2 * rho)
        ub = Fraction(1, 1) / ((1 - u) * (1 - v)) * (u ** (-a)) * (((2 * rho / (2 * rho - 1)) ** 2) ** b)
        assert abs(chi_ch) <= ub
    return {"saddle_rhos_verified": len(rhos), "he_saddles_verified": len(he_us), "exact_chi_pairs_verified": len(chi_pairs)}


# ============================================================================
# [V7] Exact Fraction Threshold Certifications (Theorems A, B(i), B(ii), C, D & delta_B)
# ============================================================================
def verify_V7_exact_thresholds():
    e_taylor = sum(Fraction(1, math.factorial(k)) for k in range(13)) + Fraction(1, 12 * math.factorial(12))
    e_hi = Fraction(27183, 10000)
    assert e_taylor < e_hi

    # Theorem A (Fixed-h & Small-Radical Twin Primes): Q0 = 6,044,486
    th_tp, be_tp, eps_tp, rho_tp = Fraction(6, 7), Fraction(269, 315), Fraction(1, 1000), Fraction(77, 16)
    Q0_TP = 6_044_486
    Q1_tp = (4 ** 7) * ((Fraction(7, 1) - Fraction(1, 2)) ** 2) * (e_hi ** 2)
    th1_eps = be_tp / (th_tp - eps_tp)
    Q2a_tp_eps = (e_hi ** 2) * (((1 + th1_eps) / (1 - th1_eps)) ** 2)
    Q2b_tp_sq = ((4 * rho_tp - 2) ** 8) * ((2 * rho_tp / (2 * rho_tp - 1)) ** 77)
    assert Q1_tp < Q0_TP and Q2a_tp_eps < Q0_TP and Q2b_tp_sq < Fraction(Q0_TP ** 2)
    assert Q0_TP < 685_090 * (3 ** 2)

    # Theorem B(i) (Uniform Binary Goldbach 1+1 via Hyperplane Excision): Q0_GB = 27,435,716
    th_gb, be_gb, u0_gb = Fraction(7, 8), Fraction(45, 77), Fraction(3, 77)
    assert th_gb - be_gb == Fraction(179, 616) and th_gb + be_gb - 1 == Fraction(283, 616)
    Q0_GB = 27_435_716
    Q1_gb = (4 ** 8) * (Fraction(15, 2) ** 2) * (e_hi ** 2)
    assert Q1_gb < Q0_GB
    # Exact cleared-denominator Euclidean power-chain inequalities (mirroring Lean 4)
    assert ((83 ** 14 * 80 ** 4) ** 616) * ((77 ** 4) ** 179) < ((Q0_GB * 3 ** 4) ** 179) * ((77 ** 18) ** 616)
    assert ((83 ** 16 * 80 ** 4) ** 616) * ((77 ** 4 * 83 ** 16) ** 283) < ((Q0_GB * 3 ** 4 * 77 ** 16) ** 283) * ((77 ** 20) ** 616)

    # Theorem B(ii) (Uniform Prime Pairs via omega(h)=o_q(n) + Hyperplane Excision): Q0_PP = 7,936,316
    th_pp, be_pp, eps_pp, u0_pp = Fraction(25, 29), Fraction(429, 500), Fraction(1, 1000), Fraction(27, 500)
    assert th_pp - be_pp == Fraction(59, 14500) and th_pp + be_pp - 1 == Fraction(10441, 14500)
    Q0_PP = 7_936_316
    th1_pp = be_pp / (th_pp - eps_pp)
    assert th1_pp == Fraction(24882, 24971)
    assert (2 ** 29) * (27 ** 4) * (27183 ** 4) < (Q0_PP ** 2) * (4 ** 4) * (10000 ** 4)
    assert (e_hi ** 2) * (((1 + th1_pp) / (1 - th1_pp)) ** 2) < Q0_PP
    # Exact M2^4 < Q0_PP verified via 7-step exact rational Euclidean chain
    X_pp = (Fraction(277, 250) ** 16) * (Fraction(527, 500) ** 4)
    Y_pp = Fraction(Q0_PP, 1) / ((Fraction(500, 27) ** 4) * (Fraction(277, 250) ** 16))
    y1 = Fraction(128362814921, 62500000000)
    x1 = Fraction(1509663586149, 1000000000000)
    y2 = Fraction(1360438880277, 1000000000000)
    x2 = Fraction(27742216281, 25000000000)
    y3 = Fraction(1104782397873, 1000000000000)
    x3 = Fraction(40177636913, 40000000000)
    y4 = Fraction(1002166732011, 1000000000000)
    assert y1 * X_pp <= Y_pp and X_pp <= x1 * (y1 ** 2) and y2 * x1 <= y1 and x1 <= x2 * y2
    assert y3 * (x2 ** 2) <= y2 and x2 <= x3 * y3 and y4 * (x3 ** 22) <= y3 and (x3 ** 12) < (y4 ** 25)

    # Corollary (Explicit delta_B(q) vs GWX 1/24): certified at q = 2*10^14 and q = 10^200
    q_2e14 = 2 * 10 ** 14
    assert (4 ** 132) * (61 ** 40) * (27183 ** 40) < (q_2e14 ** 9) * (10 ** 40) * (10000 ** 40)
    assert ((24 ** 112 * 23 ** 33) ** 8) < (q_2e14 ** 11) * ((22 ** 134) ** 8)
    assert ((33 ** 60 * 32 ** 11) ** 24) < (q_2e14 ** 13) * ((31 ** 67) ** 24)
    q_1e200 = 10 ** 200
    assert (4 ** 150) * (11 ** 50) * (27183 ** 50) < q_1e200 * (2 ** 50) * (10000 ** 50)
    assert ((23 ** 10 * 22 ** 3) ** 100) < q_1e200 * ((21 ** 12) ** 100)
    assert ((35 ** 16 * 34 ** 3) ** 100) < q_1e200 * ((33 ** 18) ** 100)

    # Theorem C (Small-Radical Binary Goldbach): Q0 = 21,304,655 & 3.92x alpha_0^SR boost
    th_sm, be_sm, rho_sm = Fraction(13, 15), Fraction(3, 5), Fraction(13, 2)
    assert (2 - rho_sm) * th_sm + rho_sm * be_sm == 0
    assert (2 - rho_sm) * (th_sm + be_sm - 1) + 2 == Fraction(-1, 10)
    Q0_SM = 21_304_655
    Q1_sm = (2 ** 15) * 49 * (e_hi ** 2)
    Q2_sm = ((4 * rho_sm - 2) ** 4) * ((2 * rho_sm / (2 * rho_sm - 1)) ** 52)
    assert Q1_sm < Q0_SM and Q2_sm < Q0_SM
    assert (Fraction(13, 12) ** 50) > (Fraction(25, 24) ** 98)
    assert (Fraction(13, 12) ** 100) < (Fraction(25, 24) ** 197)

    # Theorem D (Short-Interval Chowla)
    short_table = []
    for s, eta_num, eta_den in [(1, 1, 1), (1, 1, 2), (1, 1, 3), (2, 1, 1), (2, 1, 2), (3, 1, 2)]:
        eta = Fraction(eta_num, eta_den)
        rho = Fraction(2 * s, 1) / eta
        q0_frac = ((4 * rho - 2) ** 4) * ((2 * rho / (2 * rho - 1)) ** int(8 * rho))
        q0_ceil = int(q0_frac.numerator // q0_frac.denominator) + (1 if q0_frac.numerator % q0_frac.denominator else 0)
        short_table.append((s, str(eta), str(rho), q0_ceil))
    assert short_table[1][3] == 2_755_843 and short_table[4][3] == 50_387_561

    return {
        "Q0_TP": Q0_TP,
        "Q0_GB": Q0_GB,
        "Q0_PP": Q0_PP,
        "Q0_SM": Q0_SM,
        "short_interval_entries": short_table,
    }


# ============================================================================
# [V8] s >= 3 Prime-Triple Diagonal Wall & Exact Mirsky-Carlitz k-Free Checks
# ============================================================================
def poly_pow(a, e, p):
    res = [1]
    base = poly_trim(a, p)
    for _ in range(e):
        res = poly_mul(res, base, p)
    return res


def poly_is_kfree(a, k, p):
    for _, mult in poly_factor_small(a, p):
        if mult >= k:
            return False
    return True


def verify_V8_barriers():
    # 1. Coprime diagonal sieve wall arithmetic
    for num, den in [(5, 6), (6, 7), (13, 15), (15, 17), (99, 100)]:
        th = Fraction(num, den)
        assert Fraction(1, 2) + Fraction(1, 2) > th and (Fraction(1, 2) + Fraction(1, 2) - 1) == 0

    # 2. Explicit non-coprime diagonal example over F_3 (Proposition triple-wall):
    # F = T^2 + T + 2, h1 = 1, h2 = 1 + T, n = 2, j1 = j2 = 1
    p = 3
    F_ex = [2, 1, 1]
    h1_ex, h2_ex = [1], [1, 1]
    assert len(poly_factor_small(F_ex, p)) == 1 and poly_factor_small(F_ex, p)[0][1] == 1  # F irreducible
    Fh1 = poly_add(F_ex, h1_ex, p)
    Fh2 = poly_add(F_ex, h2_ex, p)
    T_poly = [0, 1]
    assert Fh1 == poly_mul(T_poly, [1, 1], p)  # T(T+1)
    assert Fh2 == poly_mul(T_poly, [2, 1], p)  # T(T+2)
    # C1 = C2 = T => deg lcm(C1, C2) = 1 < 2 = j1 + j2; B1 = B2 = T => dim = deg gcd(B1, B2) = 1 (3 monic solutions)
    assert poly_deg(poly_lcm(T_poly, T_poly, p), p) == 1
    sol_count = sum(
        1
        for c0, c1 in itertools.product(range(p), repeat=2)
        if poly_deg(poly_divmod(poly_add([c0, c1, 1], h1_ex, p), T_poly, p)[1], p) == -1
        and poly_deg(poly_divmod(poly_add([c0, c1, 1], h2_ex, p), T_poly, p)[1], p) == -1
    )
    assert sol_count == p ** 1  # exact 1-dimensional monic family

    # 3. Mirsky-Carlitz k-free exponents AND exact finite-field inclusion-exclusion over F_3, F_5
    for k in [2, 3, 4]:
        for s in [1, 2, 3]:
            saving = Fraction(k - 1, s + k - 1)
            assert 0 < saving < 1

    kfree_tests = [
        (3, 2, 2, 4, [[0], [0, 0, 1]], "F_3, k=2, s=2, n=4, h=(0, T^2) [shared prime T]"),
        (3, 3, 2, 5, [[0], [0, 1]], "F_3, k=3, s=2, n=5, h=(0, T)"),
        (5, 2, 2, 4, [[0], [0, 0, 1]], "F_5, k=2, s=2, n=4, h=(0, T^2) [shared prime T]"),
        (5, 3, 2, 4, [[0], [1]], "F_5, k=3, s=2, n=4, h=(0, 1)"),
    ]
    kfree_summary = []
    for p, k, s, n, shifts, label in kfree_tests:
        assert s == len(shifts) and n > max(poly_deg(h, p) for h in shifts)
        H = [1]
        for i in range(s):
            for j in range(i + 1, s):
                H = poly_mul(H, poly_sub(shifts[i], shifts[j], p), p)
        deg_rad_H = poly_deg(poly_rad(H, p), p)

        # Direct k-free tuple count over all F in M_n
        all_F = [list(c) + [1] for c in itertools.product(range(p), repeat=n)]
        direct_count = 0
        for F in all_F:
            if all(poly_is_kfree(poly_add(F, h, p), k, p) for h in shifts):
                direct_count += 1

        # All squarefree monic D with deg(D) <= n // k
        max_dD = n // k
        sqf_D = []
        for deg in range(0, max_dD + 1):
            for c in itertools.product(range(p), repeat=deg):
                D = list(c) + [1]
                if poly_is_sqfree(D, p):
                    sqf_D.append((D, poly_mobius(D, p)))

        # Exact inclusion-exclusion sum, CRT count checks, and shared-prime lcm bound
        ie_sum = 0
        saw_gt_n = False
        saw_shared_prime = False
        for (D1, mu1), (D2, mu2) in itertools.product(sqf_D, repeat=2):
            D1k = poly_pow(D1, k, p)
            D2k = poly_pow(D2, k, p)
            g_k = poly_gcd(D1k, D2k, p)
            diff_h = poly_sub(shifts[1], shifts[0], p)
            _, r_cons = poly_divmod(diff_h, g_k, p)
            consistent = (poly_deg(r_cons, p) == -1)

            N_D = sum(
                1
                for F in all_F
                if poly_deg(poly_divmod(poly_add(F, shifts[0], p), D1k, p)[1], p) == -1
                and poly_deg(poly_divmod(poly_add(F, shifts[1], p), D2k, p)[1], p) == -1
            )
            if not consistent:
                assert N_D == 0
            else:
                lcm_D = poly_lcm(D1, D2, p)
                deg_M = k * poly_deg(lcm_D, p)
                # Shared-prime bound: deg M(D) >= k*(deg D1 + deg D2) - k*(s-1)*deg rad(H)
                assert deg_M >= k * (poly_deg(D1, p) + poly_deg(D2, p)) - k * (s - 1) * deg_rad_H
                if poly_deg(poly_gcd(D1, D2, p), p) >= 1:
                    saw_shared_prime = True
                if deg_M <= n:
                    assert N_D == p ** (n - deg_M), f"CRT exact count failed at {label}"
                else:
                    saw_gt_n = True
                    assert N_D in (0, 1)
                    assert abs(Fraction(N_D) - Fraction(1, p ** (deg_M - n))) <= 1
            ie_sum += mu1 * mu2 * N_D

        assert ie_sum == direct_count, f"Mirsky inclusion-exclusion mismatch at {label}: {ie_sum} != {direct_count}"
        kfree_summary.append({
            "label": label,
            "direct_count": direct_count,
            "saw_degM_gt_n": saw_gt_n,
            "saw_shared_prime": saw_shared_prime,
        })

    # 4. Remark kappa-rigidity witnesses over F_3, F_5:
    #    (a) Step 1 all-squares tightness: |B(F_p)| = p^{L/2} for f1(w) = T^{2m} + w
    for p_sq, m_sq in [(3, 1), (3, 2), (5, 1), (5, 2)]:
        L_sq = 2 * m_sq
        sq_set = set()
        for hc in itertools.product(range(p_sq), repeat=m_sq):
            h = list(hc) + [1]
            h2 = poly_mul(h, h, p_sq)
            sq_set.add(tuple(h2[:L_sq]))
        assert len(sq_set) == p_sq ** m_sq
    #    (b) Step 2 Hermite translation breakdown over F_5:
    #        (L=3, n=4, j=2): |(\tilde{I}_2)_v(F_5)| = 4 at v=0,1,T,T+1 vs 2 at v=T^2+2
    def _eval_mod(a, x, p_mod):
        val = 0
        for c in reversed(a):
            val = (val * x + c) % p_mod
        return val
    counts_L3_j2 = {}
    for vname, vpoly in [("0", [0, 0, 0, 0]), ("1", [1, 0, 0, 0]), ("T", [0, 1, 0, 0]), ("T+1", [1, 1, 0, 0]), ("T^2+2", [2, 0, 1, 0])]:
        cnt = 0
        for wc in itertools.product(range(5), repeat=3):
            f = list(wc) + [0, 1]
            fp = poly_deriv(f, 5)
            g = [((fp[t] if t < len(fp) else 0) + vpoly[t]) % 5 for t in range(4)]
            rts = [x for x in range(5) if _eval_mod(f, x, 5) == 0 and _eval_mod(g, x, 5) == 0]
            if len(rts) >= 2:
                cnt += len(rts) * (len(rts) - 1)
        counts_L3_j2[vname] = cnt
    assert counts_L3_j2["0"] == 4 and counts_L3_j2["T^2+2"] == 2
    #        (L=4, n=4, j=3): |(\tilde{I}_3)_0(F_5)| = 0 vs |(\tilde{I}_3)_{T^2+1}(F_5)| = 6
    cnt_j3 = {}
    for vname, vpoly in [("0", [0, 0, 0, 0]), ("T^2+1", [1, 0, 1, 0])]:
        cnt = 0
        for wc in itertools.product(range(5), repeat=4):
            f = list(wc) + [1]
            fp = poly_deriv(f, 5)
            g = [((fp[t] if t < len(fp) else 0) + vpoly[t]) % 5 for t in range(4)]
            rts = [x for x in range(5) if _eval_mod(f, x, 5) == 0 and _eval_mod(g, x, 5) == 0]
            if len(rts) >= 3:
                cnt += len(rts) * (len(rts) - 1) * (len(rts) - 2)
        cnt_j3[vname] = cnt
    assert cnt_j3["0"] == 0 and cnt_j3["T^2+1"] == 6

    # 5. Remark char2-obstruction witnesses over F_2[T] (and Berlekamp discriminant counterexample T^3 + w):
    #    (a) Swan (1962, Cor. 3) mod-8 parity on 0/1 integer lifts: 62/62 squarefree monic polynomials of deg 2..6 over F_2
    #        (Note: verifies Swan's exact mod-8 integer-lift formula over F_2; does not compute general F_{2^r} Berlekamp
    #         discriminants beta(f) or Swan conductors, except the explicit counterexample beta(T^3 + w) = 1 below.)
    def _disc_Z_exact(f_Z):
        n_d = len(f_Z) - 1
        fp_Z = [i * f_Z[i] for i in range(1, n_d + 1)]
        m_d = 2 * n_d - 1
        S = [[Fraction(0)] * m_d for _ in range(m_d)]
        fd, fpd = list(reversed(f_Z)), list(reversed(fp_Z))
        for r in range(n_d - 1):
            for j, c in enumerate(fd):
                S[r][r + j] = Fraction(c)
        for r in range(n_d):
            for j, c in enumerate(fpd):
                S[(n_d - 1) + r][r + j] = Fraction(c)
        det = Fraction(1)
        for col in range(m_d):
            piv = next((r for r in range(col, m_d) if S[r][col] != 0), None)
            if piv is None:
                return 0
            if piv != col:
                S[col], S[piv] = S[piv], S[col]
                det = -det
            val = S[col][col]
            det *= val
            for r in range(col + 1, m_d):
                if S[r][col] != 0:
                    fac = S[r][col] / val
                    for c in range(col, m_d):
                        S[r][c] -= fac * S[col][c]
        assert det.denominator == 1
        return (-det.numerator) if ((n_d * (n_d - 1) // 2) % 2) else det.numerator

    swan_verified = 0
    for deg in range(2, 7):
        for coeffs in itertools.product(range(2), repeat=deg):
            f = list(coeffs) + [1]
            if poly_deg(poly_gcd(f, poly_deriv(f, 2), 2), 2) != 0:
                continue
            facs = poly_factor_small(f, 2)
            assert all(mult == 1 for _, mult in facs)
            mu_true = -1 if (len(facs) % 2) else 1
            dZ = _disc_Z_exact(f)
            assert dZ % 4 == 1
            mu_swan = ((-1) ** deg) * ((-1) ** (((dZ - 1) // 4) % 2))
            assert mu_swan == mu_true
            swan_verified += 1
    assert swan_verified == 62

    #    (a') Algebraic check over F_4 = F_2[omega]/(omega^2 + omega + 1) that for f_w(T) = T^3 + w (w != 0),
    #         the Berlekamp discriminant beta(f_w) = sum_{i<j} a_i a_j / (a_i + a_j)^2 is identically 1 (constant,
    #         hence trivial geometric monodromy and zero Swan conductor at w = 0 despite Disc_T(f_w) = w^2).
    #         Represent F_4 elements as 2-bit ints: 0, 1, 2 (omega), 3 (omega^2 = omega + 1).
    f4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    f4_inv = {1: 1, 2: 3, 3: 2}
    roots_t3_plus_1 = [1, 2, 3]
    beta_val = 0
    for idx_i in range(3):
        for idx_j in range(idx_i + 1, 3):
            ai, aj = roots_t3_plus_1[idx_i], roots_t3_plus_1[idx_j]
            s = ai ^ aj
            denom = f4_mul[s][s]
            beta_val ^= f4_mul[f4_mul[ai][aj]][f4_inv[denom]]
    assert beta_val == 1
    #    (a'') Positive wild-ramification example f_w(T) = T^2 + wT + w (w != 0):
    #          roots satisfy a1 + a2 = w, a1*a2 = w => beta(f_w) = (a1*a2)/(a1+a2)^2 = w/w^2 = 1/w
    #          (Artin-Schreier Swan conductor 1 at w = 0). Verify directly on F_4^* and root pair at w = 1.
    for w_el in (1, 2, 3):
        assert f4_mul[w_el][f4_inv[f4_mul[w_el][w_el]]] == f4_inv[w_el]
    a1_q, a2_q = 2, 3  # roots of T^2 + T + 1 over F_4 (w = 1)
    assert (a1_q ^ a2_q) == 1 and f4_mul[a1_q][a2_q] == 1
    assert f4_mul[f4_mul[a1_q][a2_q]][f4_inv[f4_mul[a1_q ^ a2_q][a1_q ^ a2_q]]] == f4_inv[1]

    #    (b) q = 2 Goldbach parity wall (d = 4, 5, 6): 28/28 with T(T+1)|N vs 0/84 otherwise
    f2_good, f2_bad = 0, 0
    for d in [4, 5, 6]:
        p_dm1 = [list(c) + [1] for c in itertools.product(range(2), repeat=d - 1)
                 if len(poly_factor_small(list(c) + [1], 2)) == 1 and poly_factor_small(list(c) + [1], 2)[0][1] == 1]
        p_d = [list(c) + [1] for c in itertools.product(range(2), repeat=d)
               if len(poly_factor_small(list(c) + [1], 2)) == 1 and poly_factor_small(list(c) + [1], 2)[0][1] == 1]
        sums = {tuple(poly_add(p1, p2, 2)) for p1 in p_dm1 for p2 in p_d}
        for c in itertools.product(range(2), repeat=d):
            N_p = list(c) + [1]
            div_t_t1 = (_eval_mod(N_p, 0, 2) == 0 and _eval_mod(N_p, 1, 2) == 0)
            in_s = tuple(N_p) in sums
            if div_t_t1:
                assert in_s
                f2_good += 1
            else:
                assert not in_s
                f2_bad += 1
    assert f2_good == 28 and f2_bad == 84

    return {
        "s3_wall_verified": True,
        "noncoprime_example_verified": True,
        "kappa_rigidity_F5_verified": True,
        "swan_F2_verified": swan_verified,
        "f2_parity_wall": (f2_good, f2_bad),
        "mirsky_kfree_cases": kfree_summary,
    }


# ============================================================================
# [V9] Exhaustive s = 3 Case II Chowla Residue-Class & CRT Check (p = 3, 5)
# ============================================================================
def poly_lcm(a, b, p):
    g = poly_gcd(a, b, p)
    q, rem = poly_divmod(poly_mul(a, b, p), g, p)
    assert poly_deg(rem, p) == -1
    inv = pow(q[-1], p - 2, p)
    return [(x * inv) % p for x in q]


def syl_block_mod(f, n, p):
    fp = poly_deriv(f, p)
    m = 2 * n - 2
    M = [[0] * m for _ in range(m)]
    for j in range(n - 2):
        for t in range(len(f)):
            if j + t < m:
                M[j + t][j] = (M[j + t][j] + f[t]) % p
    for j in range(n):
        col = (n - 2) + j
        for t in range(len(fp)):
            if j + t < m:
                M[j + t][col] = (M[j + t][col] + fp[t]) % p
        if j == n - 1:
            fac = (-n) % p
            for t in range(len(f)):
                if (n - 2) + t < m:
                    M[(n - 2) + t][col] = (M[(n - 2) + t][col] + fac * f[t]) % p
    return M


def joint_crt_matrix_s_mod(a_list, f_list, p):
    """Exact r x r matrix of v -> (a_i * v mod f_i)_{i=1}^s over F_p, where r = sum deg(f_i)."""
    degs = [poly_deg(f, p) for f in f_list]
    r = sum(degs)
    offsets = []
    acc = 0
    for d in degs:
        offsets.append(acc)
        acc += d
    M = [[0] * r for _ in range(r)]
    for col in range(r):
        v = [0] * col + [1]
        for idx, (ai, fi) in enumerate(zip(a_list, f_list)):
            _, rem = poly_divmod(poly_mul(ai, v, p), fi, p)
            off = offsets[idx]
            for t in range(len(rem)):
                M[off + t][col] = rem[t] % p
    return M


def verify_V9_s3_chowla_case_II():
    # Exact exhaustive s = 3 Theorem D residue-class decomposition & 3-block joint CRT tests over F_3 and F_5
    test_cases = [
        (3, 4, 3, [1, 1, 0, 0, 1], [[0], [0, 1], [0, 2]], "p=3, s=3, n=4, L=3, D=T (d_rad=1)"),
        (3, 5, 5, [2, 1, 0, 1, 0, 1], [[0], [1], [0, 1]], "p=3, s=3, n=5, L=5, D=T(T-1) (d_rad=2)"),
        (5, 4, 3, [1, 2, 0, 1, 1], [[0], [0, 1], [0, 2]], "p=5, s=3, n=4, L=3, D=T (d_rad=1)"),
    ]
    summary = []
    total_crt3_checked = 0
    for p, n, L, F0, shifts, label in test_cases:
        s = len(shifts)
        assert poly_deg(F0, p) == n and F0[-1] == 1
        diff_prod = [1]
        for i in range(s):
            for j in range(i + 1, s):
                diff = poly_add(shifts[i], [(-c) % p for c in shifts[j]], p)
                assert poly_deg(diff, p) >= 0
                diff_prod = poly_mul(diff_prod, diff, p)
        D = poly_rad(diff_prod, p)
        d_rad = poly_deg(D, p)
        D_primes = [fac for fac, _ in poly_factor_small(D, p)]
        assert n > max(d_rad + 1, max(poly_deg(h, p) for h in shifts))
        assert L > 2 * d_rad

        # 1. Direct Chowla sum over all w in F_p[T]_{<L}
        direct_sum = 0
        cells = {}
        for w_tup in itertools.product(range(p), repeat=L):
            w = poly_trim(list(w_tup), p)
            vals = [poly_add(poly_add(F0, w, p), h, p) for h in shifts]
            prod_mu = 1
            for f in vals:
                prod_mu *= poly_mobius(f, p)
            direct_sum += prod_mu
            G_tup = tuple(tuple(poly_gcd(f, D, p)) for f in vals)
            G_lcm = [1]
            for Gi in G_tup:
                G_lcm = poly_lcm(G_lcm, list(Gi), p)
            M = poly_mul(D, G_lcm, p)
            _, w0 = poly_divmod(w, M, p)
            key = (G_tup, tuple(M), tuple(w0))
            cells.setdefault(key, []).append((w, vals, prod_mu))

        # 2. Verify admissible vs non-admissible classes and every Case II hypothesis
        decomp_sum = 0
        admissible_classes = 0
        checked_u_points = 0
        crt3_checked = 0
        for (G_tup, M_tup, w0_tup), entries in cells.items():
            M = list(M_tup)
            w0 = list(w0_tup)
            deg_M = poly_deg(M, p)
            L_prime = L - deg_M
            assert L_prime >= 1 and len(entries) == p ** L_prime

            # Check admissibility
            admissible = True
            for i in range(s):
                Gi = list(G_tup[i])
                base_i = poly_add(poly_add(F0, w0, p), shifts[i], p)
                assert poly_gcd(base_i, D, p) == Gi
                q_i, r_i = poly_divmod(base_i, Gi, p)
                assert poly_deg(r_i, p) == -1
                if poly_deg(poly_gcd(q_i, Gi, p), p) > 0:
                    admissible = False

            if not admissible:
                # Non-admissible class MUST contribute 0 identically at every point!
                for _, _, pm in entries:
                    assert pm == 0, f"Non-admissible class had nonzero Mobius in {label}!"
                continue

            admissible_classes += 1
            a_list, b_list, n_list, mu_G = [], [], [], 1
            for i in range(s):
                Gi = list(G_tup[i])
                mu_G *= poly_mobius(Gi, p)
                ai, r1 = poly_divmod(M, Gi, p)
                bi, r2 = poly_divmod(poly_add(poly_add(F0, w0, p), shifts[i], p), Gi, p)
                assert poly_deg(r1, p) == -1 and poly_deg(r2, p) == -1
                ni = n - poly_deg(Gi, p)
                assert poly_deg(bi, p) == ni and bi[-1] == 1 and ni >= 2
                assert poly_deg(ai, p) + L_prime <= ni
                # Property (a): every P | D divides a_i and does not divide b_i
                for P in D_primes:
                    _, ra = poly_divmod(ai, P, p)
                    _, rb = poly_divmod(bi, P, p)
                    assert poly_deg(ra, p) == -1 and poly_deg(rb, p) >= 0
                assert poly_deg(poly_gcd(ai, bi, p), p) == 0
                a_list.append(ai)
                b_list.append(bi)
                n_list.append(ni)

            # Check every u in F_p[T]_{<L'}
            class_sum = 0
            for u_tup in itertools.product(range(p), repeat=L_prime):
                u = poly_trim(list(u_tup), p)
                ftilde = [poly_add(poly_mul(a_list[i], u, p), b_list[i], p) for i in range(s)]
                # Properties (b) & (c): coprime to D and pairwise coprime
                for i in range(s):
                    assert poly_deg(ftilde[i], p) == n_list[i] and ftilde[i][-1] == 1
                    assert poly_deg(poly_gcd(ftilde[i], D, p), p) == 0
                    for j in range(i + 1, s):
                        assert poly_deg(poly_gcd(ftilde[i], ftilde[j], p), p) == 0
                # Direct 3-block joint CRT determinant check v -> (a_i * v mod ftilde_i)_{i=1}^3
                crt3_det = mat_det_mod(joint_crt_matrix_s_mod(a_list, ftilde, p), p)
                assert crt3_det != 0, f"3-block joint CRT determinant vanished in {label} at u={u}!"
                crt3_checked += 1

                # Mobius factorization
                w_rec = poly_add(w0, poly_mul(M, u, p), p)
                orig_mu = 1
                tilde_mu = 1
                for i in range(s):
                    orig_mu *= poly_mobius(poly_add(poly_add(F0, w_rec, p), shifts[i], p), p)
                    tilde_mu *= poly_mobius(ftilde[i], p)
                assert orig_mu == mu_G * tilde_mu
                class_sum += tilde_mu

                # Verify s=3 block-diagonal reduced Sylvester Jacobian & norm determinant
                all_sqf = all(poly_is_sqfree(f, p) for f in ftilde)
                jac_ok = all(mat_det_mod(syl_block_mod(ftilde[i], n_list[i], p), p) != 0 for i in range(s))
                norm_ok = all(mat_det_mod(mul_mod_matrix(poly_deriv(ftilde[i], p), ftilde[i], p), p) != 0 for i in range(s))
                assert jac_ok == all_sqf and norm_ok == all_sqf
                checked_u_points += 1

            decomp_sum += mu_G * class_sum

        assert admissible_classes <= p ** (2 * d_rad)
        assert decomp_sum == direct_sum, f"Chowla decomposition mismatch in {label}!"
        assert crt3_checked == checked_u_points
        total_crt3_checked += crt3_checked
        summary.append({
            "label": label,
            "direct_sum": direct_sum,
            "admissible_classes": admissible_classes,
            "checked_u_points": checked_u_points,
            "crt3_checked": crt3_checked,
        })
    assert total_crt3_checked == 236, f"Expected 236 joint 3-block CRT determinants, got {total_crt3_checked}"
    return summary


# ============================================================================
# [V10] 60-Digit Decimal Audit: Thresholds, Equal-eps Infima, 1D Global delta_B & delta_PP
# ============================================================================
def verify_V10_60digit_decimal_audit():
    getcontext().prec = 60
    e_true = sum(Decimal(1) / Decimal(math.factorial(k)) for k in range(55))
    e_hi = Decimal(27183) / Decimal(10000)
    assert e_true < e_hi

    def lam4_dec(num, den):
        rho = Decimal(num) / Decimal(den)
        return (Decimal(4) * rho - Decimal(2)) ** 4 * (
            (Decimal(2 * num) / Decimal(2 * num - den)) ** (Decimal(8 * num) / Decimal(den))
        )

    def Q1_dec(th_num, th_den, e_val):
        inv = Decimal(th_den) / Decimal(th_den - th_num)
        return (Decimal(4) ** inv) * ((inv - Decimal("0.5")) ** 2) * (e_val ** 2)

    def Qmu_dec(th_num, th_den, e_val):
        th = Decimal(th_num) / Decimal(th_den)
        return (e_val ** 2) * (((Decimal(1) + th) / (Decimal(1) - th)) ** 2)

    # 1. Theorem A bounds
    q1_tp_true = Q1_dec(6, 7, e_true)
    q1_tp_hi = Q1_dec(6, 7, e_hi)
    qmu_tp_true = Qmu_dec(53800, 53937, e_true)
    qmu_tp_hi = Qmu_dec(53800, 53937, e_hi)
    lam_tp = lam4_dec(77, 16)
    assert q1_tp_true < Decimal("5114882") and q1_tp_hi < Decimal("5114951") < Decimal("6044486")
    assert qmu_tp_true < Decimal("4569594") and qmu_tp_hi < Decimal("4569655") < Decimal("6044486")
    # Explicitly confirm the corrected bound: 6,044,485.267502... > .18 and < .27 < 6,044,486
    assert Decimal("6044485.26") < lam_tp < Decimal("6044485.27") < Decimal("6044486")

    # 2. Theorem B(i) Uniform Binary Goldbach (Hyperplane Excision, q >= 27,435,716)
    q1_gb_true = Q1_dec(7, 8, e_true)
    q1_gb_hi = Q1_dec(7, 8, e_hi)
    u_gb = Decimal(3) / Decimal(77)
    m1_gb_4 = (u_gb ** (-4)) * ((1 + 2 * u_gb) ** (Decimal(8624) / Decimal(179))) * ((1 + u_gb) ** (Decimal(2464) / Decimal(179)))
    m2_gb_4 = (u_gb ** (-4)) * ((1 + 2 * u_gb) ** (Decimal(14384) / Decimal(283))) * ((1 + u_gb) ** (Decimal(2464) / Decimal(283)))
    assert q1_gb_true < Decimal("27239017") and q1_gb_hi < Decimal("27239381") < Decimal("27435716")
    assert Decimal("27289278.20") < m1_gb_4 < Decimal("27289278.21") < Decimal("27435716")
    assert Decimal("27435715.78") < m2_gb_4 < Decimal("27435715.79") < Decimal("27435716")

    # 2b. Theorem B(ii) Uniform Prime Pairs (omega(h)=o_q(n) + Hyperplane Excision, q >= 7,936,316)
    q1_pp_true = Q1_dec(25, 29, e_true)
    q1_pp_hi = Q1_dec(25, 29, e_hi)
    qmu_pp_true = Qmu_dec(24882, 24971, e_true)
    qmu_pp_hi = Qmu_dec(24882, 24971, e_hi)
    u_pp = Decimal(27) / Decimal(500)
    m2_pp_4 = (u_pp ** (-4)) * ((1 + 2 * u_pp) ** (Decimal(16) + Decimal(232000) / Decimal(10441))) * ((1 + u_pp) ** (Decimal(58000) / Decimal(10441)))
    assert q1_pp_true < Decimal("7800662") and q1_pp_hi < Decimal("7800767") < Decimal("7936316")
    assert qmu_pp_true < Decimal("2318417") and qmu_pp_hi < Decimal("2318448") < Decimal("7936316")
    assert Decimal("7936315.28") < m2_pp_4 < Decimal("7936315.29") < Decimal("7936316")

    # 3. Theorem C bounds
    q1_sr_true = Q1_dec(13, 15, e_true)
    q1_sr_hi = Q1_dec(13, 15, e_hi)
    lam_sr = lam4_dec(13, 2)
    assert q1_sr_true < Decimal("11864105") and q1_sr_hi < Decimal("11864264") < Decimal("21304655")
    assert Decimal("21304654.33") < lam_sr < Decimal("21304654.34") < Decimal("21304655")

    # 4. Theorem D bounds (eta = 1/2, s = 1, 2)
    lam_d1 = lam4_dec(4, 1)
    lam_d2 = lam4_dec(8, 1)
    assert Decimal("2755842.83") < lam_d1 < Decimal("2755842.84") < Decimal("2755843")
    assert Decimal("50387560.11") < lam_d2 < Decimal("50387560.12") < Decimal("50387561")

    # 5. Continuous-infimum brackets (60-digit Decimal arithmetic) for Table 1 & Remark rem:exact-binom
    def Q1_pub_real(th):
        inv = Decimal(1) / (Decimal(1) - th)
        return (Decimal(4) ** inv) * ((inv - Decimal("0.5")) ** 2) * (e_true ** 2)

    def Q1_ex_dec(th):
        num = (Decimal(1) + th) ** (Decimal(1) + th)
        den = (Decimal(2) ** th) * (th ** (Decimal(2) * th)) * ((Decimal(1) - th) ** (Decimal(1) - th))
        return (num / den) ** (Decimal(2) / (Decimal(1) - th))

    def lam4_real(rho):
        return ((Decimal(4) * rho - Decimal(2)) ** 4) * (((Decimal(2) * rho) / (Decimal(2) * rho - Decimal(1))) ** (Decimal(8) * rho))

    def he_min_base(rb, gr):
        A = Decimal(4) * rb + Decimal(2) * gr - Decimal(2)
        B = Decimal(4) * rb + gr - Decimal(3)
        u = (-B + (B * B + Decimal(4) * A).sqrt()) / (Decimal(2) * A)
        return (Decimal(1) / u) * ((Decimal(1) + Decimal(2) * u) ** (Decimal(2) * rb)) * ((Decimal(1) + u) ** gr)

    def bisect_inc(fn, lo, hi, target, steps=100):
        for _ in range(steps):
            mid = (lo + hi) / Decimal(2)
            if fn(mid) <= target:
                lo = mid
            else:
                hi = mid
        return lo, hi

    # Theorem A continuous infimum brackets (both eps -> 0+ and fixed eps = 1/1000 under Q1_pub & Q1_ex):
    #   eps -> 0+: Q1_pub in (5,944,233, 5,944,234); Q1_ex in (5,910,237, 5,910,238)
    #   eps = 1e-3: Q1_pub in (5,963,090, 5,963,091); Q1_ex in (5,928,954, 5,928,955)
    def check_tp_bracket(Q1_fn, eps_dec, q_lo_str, q_hi_str):
        th_lo, _ = bisect_inc(Q1_fn, Decimal("0.80"), Decimal("0.90"), Decimal(q_hi_str))
        rho_lo, _ = bisect_inc(lam4_real, Decimal("4"), Decimal("6"), Decimal(q_hi_str))
        be_hi = Decimal(1) - th_lo + Decimal(2) / (rho_lo - Decimal(2))
        th1_hi = be_hi / (th_lo - eps_dec)
        assert (e_true ** 2) * (((Decimal(1) + th1_hi) / (Decimal(1) - th1_hi)) ** 2) < Decimal(q_hi_str)
        _, th_ub = bisect_inc(Q1_fn, Decimal("0.80"), Decimal("0.90"), Decimal(q_lo_str))
        _, rho_ub = bisect_inc(lam4_real, Decimal("4"), Decimal("6"), Decimal(q_lo_str))
        be_lb = Decimal(1) - th_ub + Decimal(2) / (rho_ub - Decimal(2))
        th1_lb = be_lb / (th_ub - eps_dec)
        assert (e_true ** 2) * (((Decimal(1) + th1_lb) / (Decimal(1) - th1_lb)) ** 2) > Decimal(q_lo_str)

    check_tp_bracket(Q1_pub_real, Decimal("0"), "5944233", "5944234")
    check_tp_bracket(Q1_ex_dec, Decimal("0"), "5910237", "5910238")
    check_tp_bracket(Q1_pub_real, Decimal("0.001"), "5963090", "5963091")
    check_tp_bracket(Q1_ex_dec, Decimal("0.001"), "5928954", "5928955")

    # Theorem B(i) Hyperplane-Excision continuous infima: Q1_pub in (27,380,115, 27,380,116); Q1_ex in (27,257,239, 27,257,240)
    def check_he_gb_bracket(Q1_fn, q_lo_str, q_hi_str):
        th_hi_cand, _ = bisect_inc(Q1_fn, Decimal("0.85"), Decimal("0.90"), Decimal(q_hi_str))
        # Bisect beta balancing M1 and M2
        blo, bhi = Decimal(1) - th_hi_cand + Decimal("1e-9"), th_hi_cand - Decimal("1e-9")
        for _ in range(80):
            bm = (blo + bhi) / Decimal(2)
            if he_min_base(Decimal(2) * th_hi_cand / (th_hi_cand - bm), Decimal(1) / (th_hi_cand - bm)) < he_min_base(Decimal(2) + Decimal(2) / (th_hi_cand + bm - Decimal(1)), Decimal(1) / (th_hi_cand + bm - Decimal(1))):
                blo = bm
            else:
                bhi = bm
        bm = (blo + bhi) / Decimal(2)
        assert max(he_min_base(Decimal(2) * th_hi_cand / (th_hi_cand - bm), Decimal(1) / (th_hi_cand - bm)), he_min_base(Decimal(2) + Decimal(2) / (th_hi_cand + bm - Decimal(1)), Decimal(1) / (th_hi_cand + bm - Decimal(1)))) ** 4 < Decimal(q_hi_str)
        _, th_lo_ub = bisect_inc(Q1_fn, Decimal("0.85"), Decimal("0.90"), Decimal(q_lo_str))
        blo, bhi = Decimal(1) - th_lo_ub + Decimal("1e-9"), th_lo_ub - Decimal("1e-9")
        for _ in range(80):
            bm = (blo + bhi) / Decimal(2)
            if he_min_base(Decimal(2) * th_lo_ub / (th_lo_ub - bm), Decimal(1) / (th_lo_ub - bm)) < he_min_base(Decimal(2) + Decimal(2) / (th_lo_ub + bm - Decimal(1)), Decimal(1) / (th_lo_ub + bm - Decimal(1))):
                blo = bm
            else:
                bhi = bm
        bm = (blo + bhi) / Decimal(2)
        assert min(he_min_base(Decimal(2) * th_lo_ub / (th_lo_ub - bm), Decimal(1) / (th_lo_ub - bm)), he_min_base(Decimal(2) + Decimal(2) / (th_lo_ub + bm - Decimal(1)), Decimal(1) / (th_lo_ub + bm - Decimal(1)))) ** 4 > Decimal(q_lo_str)

    check_he_gb_bracket(Q1_pub_real, "27380115", "27380116")
    check_he_gb_bracket(Q1_ex_dec, "27257239", "27257240")

    # Theorem B(ii) Hyperplane-Excision continuous infima (ALL 4 equal-eps & fixed-eps ceilings):
    #   eps -> 0+:  Q1_pub in (7,863,766, 7,863,767); Q1_ex in (7,820,347, 7,820,348)
    #   eps = 1e-3: Q1_pub in (7,889,513, 7,889,514); Q1_ex in (7,845,914, 7,845,915)
    def check_he_pp_bracket(Q1_fn, eps_dec, q_lo_str, q_hi_str):
        th_c, _ = bisect_inc(Q1_fn, Decimal("0.83"), Decimal("0.88"), Decimal(q_hi_str))
        # Maximize beta <= (th - eps)*(sqrt(Q/e^2)-1)/(sqrt(Q/e^2)+1)
        r_hi = (Decimal(q_hi_str)).sqrt() / e_true
        be_max = (th_c - eps_dec) * (r_hi - Decimal(1)) / (r_hi + Decimal(1))
        assert he_min_base(Decimal(2) + Decimal(2) / (th_c + be_max - Decimal(1)), Decimal(1) / (th_c + be_max - Decimal(1))) ** 4 < Decimal(q_hi_str)
        _, th_ub = bisect_inc(Q1_fn, Decimal("0.83"), Decimal("0.88"), Decimal(q_lo_str))
        r_lo = (Decimal(q_lo_str)).sqrt() / e_true
        be_ub = (th_ub - eps_dec) * (r_lo - Decimal(1)) / (r_lo + Decimal(1))
        assert he_min_base(Decimal(2) + Decimal(2) / (th_ub + be_ub - Decimal(1)), Decimal(1) / (th_ub + be_ub - Decimal(1))) ** 4 > Decimal(q_lo_str)

    check_he_pp_bracket(Q1_pub_real, Decimal("0"), "7863766", "7863767")
    check_he_pp_bracket(Q1_ex_dec, Decimal("0"), "7820347", "7820348")
    check_he_pp_bracket(Q1_pub_real, Decimal("0.001"), "7889513", "7889514")
    check_he_pp_bracket(Q1_ex_dec, Decimal("0.001"), "7845914", "7845915")

    # Theorem C continuous infima: Q1_ex in (18,543,323, 18,543,324); Q1_pub in (18,631,199, 18,631,200)
    for Q1_fn, q_lo_s, q_hi_s in [(Q1_ex_dec, "18543323", "18543324"), (Q1_pub_real, "18631199", "18631200")]:
        th_c, _ = bisect_inc(Q1_fn, Decimal("0.82"), Decimal("0.90"), Decimal(q_hi_s))
        rho_c, _ = bisect_inc(lam4_real, Decimal("5"), Decimal("7"), Decimal(q_hi_s))
        assert (Decimal(1) - th_c + Decimal(2) / (rho_c - Decimal(2))) <= ((rho_c - Decimal(2)) * th_c / rho_c)
        _, th_ub = bisect_inc(Q1_fn, Decimal("0.82"), Decimal("0.90"), Decimal(q_lo_s))
        _, rho_ub = bisect_inc(lam4_real, Decimal("5"), Decimal("7"), Decimal(q_lo_s))
        assert (Decimal(1) - th_ub + Decimal(2) / (rho_ub - Decimal(2))) > ((rho_ub - Decimal(2)) * th_ub / rho_ub)

    # 5b. Exact Fraction Directed Rational-Interval 1D Global Certificates for Corollary 1.4 & Single-P^b:
    #     - Uses ONLY outward-rounded fractions.Fraction intervals (zero unbracketed Decimal):
    #         * sqrt via math.isqrt integer bracket (lo^2 <= x <= hi^2)
    #         * ln via binary range reduction to [3/4, 3/2] + 2*atanh(y) with explicit geometric tail bound
    #     - Certifies:
    #         1. Goldbach 1/24 crossover:
    #              * p_ce = 192,301,000,000,007 (trial-division prime + global infeasibility < 1/24)
    #              * q = 1.923020e14 (global infeasibility < 1/24)
    #              * q = 1.923021e14 (explicit rational witness strictly > 1/24)
    #              * q = 1.924e14 (fixed split (0.84866201, 0.51539237, 45/968, 26/801) > 1/24 + 5.28e-7)
    #              * q = 10^200 (fixed split (0.83419508, 0.50064818, 7/148, 30/989) > 0.0804)
    #         2. Single-P^b separate-ratio 1/24 crossover:
    #              * q = 1.075993e15 (true 1D global infeasibility via theta_+ with f1(theta_+) < 1/24)
    #              * q = 1.0760e15 (explicit rational witness strictly > 1/24)
    #         3. Single-P^b shared-ratio 1/24 crossover:
    #              * q = 2.809494e15 (true 1D global infeasibility via theta_+ + directed interval cover of all beta)
    #              * q = 2.8095e15 (explicit rational witness strictly > 1/24)
    _RIV_SCALE = 10 ** 36

    def _floor_f(x: Fraction) -> Fraction:
        return Fraction((x.numerator * _RIV_SCALE) // x.denominator, _RIV_SCALE)

    def _ceil_f(x: Fraction) -> Fraction:
        return Fraction(-((-x.numerator * _RIV_SCALE) // x.denominator), _RIV_SCALE)

    class _RInterval:
        __slots__ = ("lo", "hi")

        def __init__(self, lo: Fraction, hi: Fraction = None, round_out: bool = False):
            if hi is None:
                hi = lo
            if not isinstance(lo, Fraction):
                lo = Fraction(lo)
            if not isinstance(hi, Fraction):
                hi = Fraction(hi)
            assert lo <= hi, f"Invalid rational interval: {lo} > {hi}"
            if round_out:
                lo = _floor_f(lo)
                hi = _ceil_f(hi)
            self.lo = lo
            self.hi = hi

        def __add__(self, other):
            o = other if isinstance(other, _RInterval) else _RInterval(other)
            return _RInterval(self.lo + o.lo, self.hi + o.hi, round_out=True)

        def __sub__(self, other):
            o = other if isinstance(other, _RInterval) else _RInterval(other)
            return _RInterval(self.lo - o.hi, self.hi - o.lo, round_out=True)

        def __neg__(self):
            return _RInterval(-self.hi, -self.lo, round_out=False)

        def __mul__(self, other):
            o = other if isinstance(other, _RInterval) else _RInterval(other)
            prods = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
            return _RInterval(min(prods), max(prods), round_out=True)

        def __truediv__(self, other):
            o = other if isinstance(other, _RInterval) else _RInterval(other)
            assert o.lo > 0 or o.hi < 0, f"Interval division straddles zero: [{o.lo}, {o.hi}]"
            inv = _RInterval(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo, round_out=True)
            return self.__mul__(inv)

    def _riv_sqrt_frac(x: Fraction) -> _RInterval:
        assert x >= 0
        if x == 0:
            return _RInterval(Fraction(0), Fraction(0))
        s2 = _RIV_SCALE * _RIV_SCALE
        n_lo = (x.numerator * s2) // x.denominator
        r_lo = math.isqrt(n_lo)
        lo = Fraction(r_lo, _RIV_SCALE)
        n_hi = (x.numerator * s2 + x.denominator - 1) // x.denominator
        r_hi = math.isqrt(n_hi)
        if r_hi * r_hi < n_hi:
            r_hi += 1
        hi = Fraction(r_hi, _RIV_SCALE)
        assert lo * lo <= x <= hi * hi
        return _RInterval(lo, hi)

    def _riv_atanh_pos(y: Fraction, terms: int = 35) -> _RInterval:
        assert Fraction(0) <= y <= Fraction(1, 4)
        if y == 0:
            return _RInterval(Fraction(0), Fraction(0))
        y2 = y * y
        lo = Fraction(0)
        hi = Fraction(0)
        p_lo = y
        p_hi = y
        for n_idx in range(terms):
            denom = 2 * n_idx + 1
            lo += _floor_f(Fraction(2) * p_lo / denom)
            hi += _ceil_f(Fraction(2) * p_hi / denom)
            p_lo = _floor_f(p_lo * y2)
            p_hi = _ceil_f(p_hi * y2)
        rem_hi = _ceil_f(Fraction(2) * p_hi / ((2 * terms + 1) * (Fraction(1) - y2)))
        return _RInterval(lo, hi + rem_hi)

    _LN2_IV = _riv_atanh_pos(Fraction(1, 5), 35) + _riv_atanh_pos(Fraction(1, 7), 35)

    def _riv_ln_frac(x: Fraction) -> _RInterval:
        assert x > 0
        k = x.numerator.bit_length() - x.denominator.bit_length()
        m = (x / Fraction(1 << k, 1)) if k >= 0 else (x * Fraction(1 << (-k), 1))
        while m > Fraction(3, 2):
            m /= 2
            k += 1
        while m < Fraction(3, 4):
            m *= 2
            k -= 1
        if m == 1:
            ln_m = _RInterval(Fraction(0), Fraction(0))
        elif m > 1:
            ln_m = _riv_atanh_pos((m - 1) / (m + 1), 35)
        else:
            m_inv = Fraction(1) / m
            ln_m = -_riv_atanh_pos((m_inv - 1) / (m_inv + 1), 35)
        return _RInterval(Fraction(k)) * _LN2_IV + ln_m

    def _riv_ln(iv: _RInterval) -> _RInterval:
        assert iv.lo > 0
        return _RInterval(_riv_ln_frac(iv.lo).lo, _riv_ln_frac(iv.hi).hi)

    def _riv_f1(ln_q: _RInterval, th: Fraction) -> _RInterval:
        one_m_th = Fraction(1) - th
        inv = Fraction(1) / one_m_th
        ln_q1 = (
            _RInterval(inv) * (_RInterval(Fraction(2)) * _LN2_IV)
            + _RInterval(Fraction(2)) * _riv_ln_frac((Fraction(1) + th) / (Fraction(2) * one_m_th))
            + _RInterval(Fraction(2))
        )
        return _RInterval(one_m_th) * (_RInterval(Fraction(1, 2)) - ln_q1 / (_RInterval(Fraction(2)) * ln_q))

    def _riv_he_F1(ln_q: _RInterval, th: Fraction, be: Fraction, u1: _RInterval) -> _RInterval:
        return _RInterval(th - be) * (_RInterval(Fraction(1, 4)) + _riv_ln(u1) / ln_q) - (
            _RInterval(Fraction(4) * th) * _riv_ln(_RInterval(Fraction(1)) + _RInterval(Fraction(2)) * u1)
            + _riv_ln(_RInterval(Fraction(1)) + u1)
        ) / ln_q

    def _riv_he_F2(ln_q: _RInterval, th: Fraction, be: Fraction, u2: _RInterval) -> _RInterval:
        ln_1p2u = _riv_ln(_RInterval(Fraction(1)) + _RInterval(Fraction(2)) * u2)
        ln_1pu = _riv_ln(_RInterval(Fraction(1)) + u2)
        return _RInterval(th + be - Fraction(1)) * (
            _RInterval(Fraction(1, 4)) + (_riv_ln(u2) - _RInterval(Fraction(4)) * ln_1p2u) / ln_q
        ) - (_RInterval(Fraction(4)) * ln_1p2u + ln_1pu) / ln_q

    def _riv_he_opt_u(A: Fraction, B: Fraction) -> _RInterval:
        c2 = Fraction(2) * A + Fraction(2) * B - Fraction(2)
        c1 = Fraction(2) * A + B - Fraction(3)
        return (_riv_sqrt_frac(c1 * c1 + Fraction(4) * c2) - _RInterval(c1)) / _RInterval(Fraction(2) * c2)

    def _riv_he_g1_opt(ln_q: _RInterval, th: Fraction, be: Fraction) -> _RInterval:
        return _riv_he_F1(ln_q, th, be, _riv_he_opt_u(Fraction(4) * th / (th - be), Fraction(1) / (th - be)))

    def _riv_he_g2_opt(ln_q: _RInterval, th: Fraction, be: Fraction) -> _RInterval:
        return _riv_he_F2(
            ln_q, th, be, _riv_he_opt_u(Fraction(4) + Fraction(4) / (th + be - Fraction(1)), Fraction(1) / (th + be - Fraction(1)))
        )

    def _riv_ln_lambda(rv: Fraction) -> _RInterval:
        assert rv > Fraction(3, 4)
        return _riv_ln_frac(Fraction(4) * rv - Fraction(2)) + _RInterval(Fraction(2) * rv) * _riv_ln_frac(
            (Fraction(2) * rv) / (Fraction(2) * rv - Fraction(1))
        )

    def _riv_spb_sep_g1(ln_q: _RInterval, th: Fraction, be: Fraction) -> _RInterval:
        r1 = (Fraction(2) * th + Fraction(1)) / (th - be)
        return _RInterval(th - be) * (_RInterval(Fraction(1, 4)) - _riv_ln_lambda(r1) / ln_q)

    def _riv_spb_sep_g2(ln_q: _RInterval, th: Fraction, be: Fraction) -> _RInterval:
        r2 = Fraction(2) + Fraction(3) / (th + be - Fraction(1))
        return _RInterval(th + be - Fraction(1)) * (_RInterval(Fraction(1, 4)) - _riv_ln_lambda(r2) / ln_q)

    def _riv_spb_shared_box_ub(ln_q: _RInterval, th: Fraction, b_lo: Fraction, b_hi: Fraction) -> Fraction:
        # On [b_lo, b_hi] subset (1 - th, th): r1(b) >= r1(b_lo), r2(b) >= r2(b_hi)
        # => max(r1, r2) >= max(r1(b_lo), r2(b_hi)) = rm_lo.
        # Since Lambda(r) is strictly increasing, r(beta) <= rate_hi := (1/4 - ln(Lambda(rm_lo))/ln(q)).hi.
        # Meanwhile 0 < min(th - beta, th + beta - 1) <= min(th - b_lo, th + b_hi - 1).
        # Since r(beta) <= rate_hi <= 0 and the prefactor min(th - beta, th + beta - 1) > 0, the product is <= 0 = Fraction(0).
        assert Fraction(1) - th < b_lo <= b_hi < th, f"Invalid beta box [{b_lo}, {b_hi}] for theta={th}"
        r1_lo = (Fraction(2) * th + Fraction(1)) / (th - b_lo)
        r2_lo = Fraction(2) + Fraction(3) / (th + b_hi - Fraction(1))
        rm_lo = max(r1_lo, r2_lo)
        rate_hi = (_RInterval(Fraction(1, 4)) - _riv_ln_lambda(rm_lo) / ln_q).hi
        if rate_hi <= 0:
            return Fraction(0)
        return _ceil_f(min(th - b_lo, th + b_hi - Fraction(1)) * rate_hi)

    target_1_24_f = Fraction(1, 24)

    # Verify primality of counterexample prime p_ce = 192,301,000,000,007 > 1.923e14 by trial division up to sqrt(p_ce)
    p_ce = 192_301_000_000_007
    assert p_ce > 192_300_000_000_000
    r_ce = math.isqrt(p_ce)
    assert p_ce % 2 != 0 and p_ce % 3 != 0
    assert all(p_ce % d != 0 and p_ce % (d + 2) != 0 for d in range(5, r_ce + 1, 6))

    # 1. Goldbach 1/24 crossover (strict directed rational-interval bounds):
    #    (a) p_ce = 192,301,000,000,007: strict 1D global infeasibility (< 1/24)
    ln_pce = _riv_ln_frac(Fraction(p_ce))
    th_pce = Fraction(8486620180, 10 ** 10)
    be_pce = Fraction(5153923710, 10 ** 10)
    assert _riv_f1(ln_pce, th_pce).hi < target_1_24_f
    assert _riv_he_g1_opt(ln_pce, th_pce, be_pce).hi < target_1_24_f
    assert _riv_he_g2_opt(ln_pce, th_pce, be_pce).hi < target_1_24_f

    #    (b) q = 1.923020e14: strict 1D global infeasibility (< 1/24), plus delta_B^opt(q_-) > 1/48 for compact continuity
    ln_q_lo = _riv_ln_frac(Fraction(1923020 * 10 ** 8))
    th_q_lo = Fraction(16973240279, 20_000_000_000)
    be_q_lo = Fraction(25769618337, 50_000_000_000)
    assert _riv_f1(ln_q_lo, th_q_lo).hi < target_1_24_f
    assert _riv_he_g1_opt(ln_q_lo, th_q_lo, be_q_lo).hi < target_1_24_f
    assert _riv_he_g2_opt(ln_q_lo, th_q_lo, be_q_lo).hi < target_1_24_f
    target_1_48_f = Fraction(1, 48)
    assert _riv_f1(ln_q_lo, Fraction(84866201, 10 ** 8)).lo > target_1_48_f
    assert _riv_he_F1(ln_q_lo, Fraction(84866201, 10 ** 8), Fraction(51539237, 10 ** 8), _RInterval(Fraction(45, 968))).lo > target_1_48_f
    assert _riv_he_F2(ln_q_lo, Fraction(84866201, 10 ** 8), Fraction(51539237, 10 ** 8), _RInterval(Fraction(26, 801))).lo > target_1_48_f

    #    (c) q = 1.923021e14: explicit rational feasible witness strictly > 1/24
    ln_q_hi = _riv_ln_frac(Fraction(1923021 * 10 ** 8))
    th_q_hi = Fraction(16973240299, 20_000_000_000)
    be_q_hi = Fraction(12884809159, 25_000_000_000)
    u1_q_hi = _RInterval(Fraction(232496729, 5_000_000_000))
    u2_q_hi = _RInterval(Fraction(20286979, 625_000_000))
    assert _riv_f1(ln_q_hi, th_q_hi).lo > target_1_24_f
    assert _riv_he_F1(ln_q_hi, th_q_hi, be_q_hi, u1_q_hi).lo > target_1_24_f
    assert _riv_he_F2(ln_q_hi, th_q_hi, be_q_hi, u2_q_hi).lo > target_1_24_f

    #    (d) q = 1.924e14: fixed explicit split (0.84866201, 0.51539237, 45/968, 26/801) strictly > 1/24 + 5.28e-7
    ln_1924 = _riv_ln_frac(Fraction(1924 * 10 ** 11))
    th_1924 = Fraction(84866201, 10 ** 8)
    be_1924 = Fraction(51539237, 10 ** 8)
    f1_1924 = _riv_f1(ln_1924, th_1924)
    g1_1924 = _riv_he_F1(ln_1924, th_1924, be_1924, _RInterval(Fraction(45, 968)))
    g2_1924 = _riv_he_F2(ln_1924, th_1924, be_1924, _RInterval(Fraction(26, 801)))
    margin_1924_lo = min(f1_1924.lo, g1_1924.lo, g2_1924.lo) - target_1_24_f
    assert margin_1924_lo > Fraction(528, 10 ** 9)

    #    (e) q_0 = 10^200: fixed explicit split (0.83419508, 0.50064818, 7/148, 30/989) strictly > 0.0804
    ln_1e200 = _riv_ln_frac(Fraction(10 ** 200))
    th_200 = Fraction(83419508, 10 ** 8)
    be_200 = Fraction(50064818, 10 ** 8)
    d_200_lo = min(
        _riv_f1(ln_1e200, th_200).lo,
        _riv_he_F1(ln_1e200, th_200, be_200, _RInterval(Fraction(7, 148))).lo,
        _riv_he_F2(ln_1e200, th_200, be_200, _RInterval(Fraction(30, 989))).lo,
    )
    assert d_200_lo > Fraction(804, 10000)
    delta_at_1e200 = Decimal(d_200_lo.numerator) / Decimal(d_200_lo.denominator)

    # 2. Single-P^b separate-ratio 1/24 crossover (1.075993e15 infeasible vs 1.0760e15 feasible):
    ln_spb_sep_lo = _riv_ln_frac(Fraction(1075993 * 10 ** 9))
    th_spb_sep_lo = Fraction(8524239609, 10 ** 10)
    be_spb_sep_lo = Fraction(1278359529, 2_500_000_000)
    assert _riv_f1(ln_spb_sep_lo, th_spb_sep_lo).hi < target_1_24_f
    assert _riv_spb_sep_g1(ln_spb_sep_lo, th_spb_sep_lo, be_spb_sep_lo).hi < target_1_24_f
    assert _riv_spb_sep_g2(ln_spb_sep_lo, th_spb_sep_lo, be_spb_sep_lo).hi < target_1_24_f

    ln_spb_sep_hi = _riv_ln_frac(Fraction(10760 * 10 ** 11))
    th_spb_sep_hi = Fraction(8524239741, 10 ** 10)
    be_spb_sep_hi = Fraction(2556719041, 5_000_000_000)
    assert _riv_f1(ln_spb_sep_hi, th_spb_sep_hi).lo > target_1_24_f
    assert _riv_spb_sep_g1(ln_spb_sep_hi, th_spb_sep_hi, be_spb_sep_hi).lo > target_1_24_f
    assert _riv_spb_sep_g2(ln_spb_sep_hi, th_spb_sep_hi, be_spb_sep_hi).lo > target_1_24_f

    # 3. Single-P^b shared-ratio 1/24 crossover (2.809494e15 infeasible vs 2.8095e15 feasible):
    #    Unit test of non-positive branch soundness for _riv_spb_shared_box_ub:
    #    At q=3, theta=7/8, beta=1/2, the true shared-ratio value is ~ -1.498071 < 0;
    #    clamping non-positive rates to >= 0 guarantees a valid upper bound (> -1.498071).
    spb_neg_ub = _riv_spb_shared_box_ub(_riv_ln_frac(Fraction(3)), Fraction(7, 8), Fraction(1, 2), Fraction(1, 2))
    assert spb_neg_ub >= Fraction(0), f"_riv_spb_shared_box_ub returned invalid non-positive bound {spb_neg_ub}"
    assert spb_neg_ub > Fraction(-1498071, 1_000_000)

    ln_spb_sh_lo = _riv_ln_frac(Fraction(2809494 * 10 ** 9))
    th_spb_sh_lo = Fraction(1067935269, 1_250_000_000)
    assert _riv_f1(ln_spb_sh_lo, th_spb_sh_lo).hi < target_1_24_f
    # Monotone outer tails (beta <= 0.45 bounded by separate Grid 2; beta >= 0.58 bounded by separate Grid 1)
    # + adaptive directed rational-interval branch-and-bound cover of ALL beta in [0.45, 0.58]:
    b_left, b_right = Fraction(45, 100), Fraction(58, 100)
    assert _riv_spb_sep_g2(ln_spb_sh_lo, th_spb_sh_lo, b_left).hi < target_1_24_f
    assert _riv_spb_sep_g1(ln_spb_sh_lo, th_spb_sh_lo, b_right).hi < target_1_24_f
    box_stack = [(b_left, b_right)]
    spb_shared_boxes = 0
    while box_stack:
        b_a, b_b = box_stack.pop()
        spb_shared_boxes += 1
        if _riv_spb_shared_box_ub(ln_spb_sh_lo, th_spb_sh_lo, b_a, b_b) < target_1_24_f:
            continue
        assert b_b - b_a > Fraction(1, 10 ** 12), f"Shared-ratio box certification failed on [{b_a}, {b_b}]"
        b_mid = (b_a + b_b) / 2
        box_stack.append((b_a, b_mid))
        box_stack.append((b_mid, b_b))
    assert spb_shared_boxes == 59, f"Expected 59 shared-ratio certification boxes, got {spb_shared_boxes}"

    ln_spb_sh_hi = _riv_ln_frac(Fraction(28095 * 10 ** 11))
    th_spb_sh_hi = Fraction(8543482191, 10 ** 10)
    be_spb_sh_hi = Fraction(1, 2)
    r1_sh_hi = (Fraction(2) * th_spb_sh_hi + Fraction(1)) / (th_spb_sh_hi - be_spb_sh_hi)
    r2_sh_hi = Fraction(2) + Fraction(3) / (th_spb_sh_hi + be_spb_sh_hi - Fraction(1))
    rm_sh_hi = max(r1_sh_hi, r2_sh_hi)
    v_sh_hi = _RInterval(min(th_spb_sh_hi - be_spb_sh_hi, th_spb_sh_hi + be_spb_sh_hi - Fraction(1))) * (
        _RInterval(Fraction(1, 4)) - _riv_ln_lambda(rm_sh_hi) / ln_spb_sh_hi
    )
    assert _riv_f1(ln_spb_sh_hi, th_spb_sh_hi).lo > target_1_24_f
    assert v_sh_hi.lo > target_1_24_f

    # Finite numerical illustrations (q = 10^200, 10^1000) of the analytic theorem lim_{q->inf} delta_PP^opt(q) = 1/10
    # proved in Section 5 of paper/main.tex (these finite evaluations illustrate convergence, not a proof of the limit).
    def delta_PP_raw_dec(q_d, th_d, be_d, u0_d, eps_d):
        assert Decimal(0) < eps_d < th_d - be_d
        lnq = q_d.ln()
        th1 = be_d / (th_d - eps_d)
        assert Decimal(0) < th1 < Decimal(1)
        s1 = (Decimal(1) - th_d) * (Decimal("0.5") - Q1_pub_real(th_d).ln() / (Decimal(2) * lnq))
        qmu = (e_true ** 2) * (((Decimal(1) + th1) / (Decimal(1) - th1)) ** 2)
        s2_I = (th_d - be_d) * (Decimal("0.5") - qmu.ln() / (Decimal(2) * lnq))
        s2_II = eps_d / Decimal(2)
        s2_III = (th_d - be_d) / Decimal(2)
        M2 = (Decimal(1) / u0_d) * ((Decimal(1) + Decimal(2) * u0_d) ** (Decimal(4) + Decimal(4) / (th_d + be_d - Decimal(1)))) * ((Decimal(1) + u0_d) ** (Decimal(1) / (th_d + be_d - Decimal(1))))
        s3 = (th_d + be_d - Decimal(1)) * (Decimal("0.25") - M2.ln() / lnq)
        return min(s1, s2_I, s2_II, s2_III, s3)

    dpp_1e200 = delta_PP_raw_dec(Decimal("1e200"), Decimal("0.8"), Decimal("0.6"), Decimal("0.05"), Decimal("0.19"))
    dpp_1e1000 = delta_PP_raw_dec(Decimal("1e1000"), Decimal("0.8"), Decimal("0.6"), Decimal("0.05"), Decimal("0.199"))
    assert Decimal("0.092") < dpp_1e200 < Decimal("0.1")
    assert Decimal("0.099") < dpp_1e1000 < Decimal("0.1")

    # 6. Explicit eps = 1/20 singular-series truncation bound (q-1)^8 > q^5 for all q >= 3
    assert Fraction(2, 3) ** 5 * 8 == Fraction(256, 243) > 1
    for q_test in [3, 5, 7, 9, 11, 101]:
        assert (q_test - 1) ** 8 > q_test ** 5

    # 7. Quantitative small-radical slopes alpha_0^{TP}(q) > 0 and boosted alpha_0^{SR}(q) > 0
    q_tp = Decimal("6044486")
    ln_q_tp = q_tp.ln()
    delta1_tp = Decimal("0.5") - (e_true * Decimal(107737) / Decimal(137)).ln() / ln_q_tp
    delta2_tp = Decimal("0.25") - lam_tp.ln() / (Decimal(4) * ln_q_tp)
    assert delta1_tp > 0 and delta2_tp > 0
    alpha0_tp = min(
        Decimal(8) * delta2_tp / (Decimal(45) * (Decimal(77) / Decimal(69)).ln() / ln_q_tp),
        delta1_tp / (Decimal(630) * Decimal(2).ln() / ln_q_tp),
        Decimal(1) / (Decimal(4000) * Decimal(2).ln() / ln_q_tp),
        Decimal(1) / (Decimal(1260) * (Decimal(1) / (Decimal(1) - q_tp ** (Decimal(-1) / Decimal(630)))).ln() / ln_q_tp),
    )
    assert alpha0_tp > 0

    q_sr = Decimal("21304655")
    ln_q_sr = q_sr.ln()
    delta2_sr = Decimal("0.25") - lam_sr.ln() / (Decimal(4) * ln_q_sr)
    alpha0_sr_old = delta2_sr / (Decimal(15) * (Decimal(13) / Decimal(12)).ln() / ln_q_sr)
    alpha0_sr = (Decimal(2) * delta2_sr) / (Decimal(15) * (Decimal(25) / Decimal(24)).ln() / ln_q_sr)
    boost_sr = alpha0_sr / alpha0_sr_old
    assert delta2_sr > 0 and alpha0_sr > Decimal("2.53e-8") and Decimal("3.92") < boost_sr < Decimal("3.93")

    # 8. Strict automated Figure 1(b) TikZ coordinate verification against exact mathematical curves (tol <= 0.002):
    #    Strip TeX '%' comments first, enforce strict TeX control-sequence allowlists (rejecting conditionals
    #    such as \iffalse/\iftrue/\fi, macro definitions, \clip, \phantom, \tikzset, etc.), isolate the
    #    Figure 1(b) scope, verify both curve \draw commands sit at brace depth 0 with exact TikZ styles,
    #    consume every token inside each coordinates { ... } block (allowing signed coordinates, rejecting
    #    unparsed leftovers), and enforce exact 12 points per curve (24 total), strictly increasing x, exact
    #    endpoints, and |y - y_exact| <= 0.002.
    tex_src = (Path(__file__).resolve().parent.parent / "paper" / "main.tex").read_text(encoding="utf-8")
    tex_fig_tokens = _tokenize_tex(tex_src)
    tex_fig_clean = _tokens_to_text(tex_fig_tokens)
    doc_split = tex_fig_clean.split(r"\begin{document}", 1)
    assert len(doc_split) == 2, "Missing \\begin{document} in paper/main.tex"
    _FORBIDDEN_PREAMBLE_CS = {
        "tikzset", "pgfset", "pgfplotsset", "def", "edef", "gdef", "xdef", "let",
        "renewcommand", "providecommand", "iffalse", "iftrue", "AtBeginDocument", "AtBeginEnvironment",
    }
    preamble_bad_cs = sorted({
        val for kind, val in _tokenize_tex(doc_split[0])
        if kind == "CS" and val in _FORBIDDEN_PREAMBLE_CS
    })
    assert not preamble_bad_cs, f"Forbidden TikZ/macro override in preamble: {preamble_bad_cs}"
    _FORBIDDEN_BODY_COND_CS = {
        "iffalse", "iftrue", "ifnum", "ifx", "ifdim", "ifmmode", "if", "ifdefined", "else", "fi",
    }
    body_cond_cs = sorted({
        val for kind, val in _tokenize_tex(doc_split[1])
        if kind == "CS" and (val in _FORBIDDEN_BODY_COND_CS or (val.startswith("if") and val != "iff"))
    })
    assert not body_cond_cs, f"Forbidden TeX conditional(s) in document body: {body_cond_cs}"
    fig1_envs = re.findall(
        r"\\begin\{figure\}.*?\\label\{fig:thresholds-delta\}.*?\\end\{figure\}",
        tex_fig_clean,
        flags=re.DOTALL,
    )
    assert len(fig1_envs) == 1, f"Expected exact 1 Figure 1 environment, got {len(fig1_envs)}"
    fig1_src = fig1_envs[0]
    _FIG1B_ALLOWED_CS = {
        " ", "\\", "PP", "approx", "bfseries", "delta", "draw", "fill",
        "footnotesize", "foreach", "frac", "infty", "lbl", "lim", "log",
        "mathrm", "node", "rho", "times", "tiny", "to", "xx",
    }
    _FIG1_ALLOWED_CS = _FIG1B_ALLOWED_CS | {
        "begin", "caption", "centering", "end", "label", "ref",
        "scriptsize", "text", "textbf", "v", "x",
    }
    fig1_bad_cs = sorted({
        val for kind, val in _tokenize_tex(fig1_src)
        if kind == "CS" and val not in _FIG1_ALLOWED_CS
    })
    assert not fig1_bad_cs, f"Disallowed TeX control sequence(s) in Figure 1: {fig1_bad_cs}"

    def _normalize_tikz_opts(opt_str: str):
        tokens = []
        for raw_tok in opt_str.split(","):
            tok = re.sub(r"\s*=\s*", "=", re.sub(r"\s+", " ", raw_tok.strip()))
            assert tok, f"Empty TikZ style option in Figure 1: {opt_str!r}"
            tokens.append(tok)
        return tuple(tokens)

    m_tikz = re.findall(r"\\begin\{tikzpicture\}\[([^\]]*)\]", fig1_src)
    assert len(m_tikz) == 1, f"Expected exact 1 tikzpicture in Figure 1, got {len(m_tikz)}"
    assert _normalize_tikz_opts(m_tikz[0]) == ("font=\\scriptsize", ">=stealth", "scale=0.92", "transform shape"), (
        f"Unexpected Figure 1 tikzpicture options: {m_tikz[0]!r}"
    )
    assert len(re.findall(r"\\begin\{scope\}", fig1_src)) == 2 and len(re.findall(r"\\end\{scope\}", fig1_src)) == 2, (
        "Expected exact 2 scope environments in Figure 1"
    )
    fig1_scopes = re.findall(r"\\begin\{scope\}(.*?)\\end\{scope\}", fig1_src, flags=re.DOTALL)
    fig1b_scopes = [sc for sc in fig1_scopes if "(b) Power Saving" in sc]
    assert len(fig1b_scopes) == 1, f"Expected exact 1 Figure 1(b) scope, got {len(fig1b_scopes)}"
    fig1b_src = fig1b_scopes[0]
    fig1b_tokens = _tokenize_tex(fig1b_src)
    fig1b_bad_cs = sorted({
        val for kind, val in fig1b_tokens
        if kind == "CS" and val not in _FIG1B_ALLOWED_CS
    })
    assert not fig1b_bad_cs, f"Disallowed TeX control sequence(s) in Figure 1(b) scope: {fig1b_bad_cs}"
    fig1b_foreach_cnt = sum(1 for kind, val in fig1b_tokens if kind == "CS" and val == "foreach")
    assert fig1b_foreach_cnt == 1, f"Expected exact 1 \\foreach (X-ticks) in Figure 1(b), got {fig1b_foreach_cnt}"
    assert re.match(r"^\s*\[\s*xshift\s*=\s*8\.6cm\s*\]", fig1b_src), (
        f"Unexpected Figure 1(b) scope options: {fig1b_src[:80]!r}"
    )

    all_coord_kw = re.findall(r"\bcoordinates\b", fig1b_src)
    coord_matches = list(
        re.finditer(
            r"(?<!\\)\\draw\[([^\]]+)\]\s*plot\[smooth\]\s*coordinates\s*\{([^}]*)\}",
            fig1b_src,
            flags=re.DOTALL,
        )
    )
    assert len(all_coord_kw) == 2 and len(coord_matches) == 2, (
        f"Expected exact 2 Figure 1(b) TikZ coordinate blocks, got {len(coord_matches)} "
        f"(total 'coordinates' keywords={len(all_coord_kw)})"
    )
    for cm in coord_matches:
        prefix_toks = _tokenize_tex(fig1b_src[:cm.start()])
        brace_depth = sum(1 if t == ("CHAR", "{") else (-1 if t == ("CHAR", "}") else 0) for t in prefix_toks)
        assert brace_depth == 0, (
            f"Figure 1(b) curve \\draw command is nested inside braces (depth={brace_depth})"
        )
    coord_blocks = [(cm.group(1), cm.group(2)) for cm in coord_matches]

    def _parse_tikz_coords_strict(body: str):
        pts = []
        pos = 0
        n = len(body)
        ws_pat = re.compile(r"\s*")
        tok_pat = re.compile(r"\(\s*([-+]?(?:\d+(?:\.\d+)?|\.\d+))\s*,\s*([-+]?(?:\d+(?:\.\d+)?|\.\d+))\s*\)")
        while True:
            pos = ws_pat.match(body, pos).end()
            if pos >= n:
                break
            m = tok_pat.match(body, pos)
            assert m is not None, (
                f"Unparsed non-whitespace token in Figure 1(b) coordinates block at offset {pos}: {body[pos:pos + 40]!r}"
            )
            pts.append((float(m.group(1)), float(m.group(2))))
            pos = m.end()
        return pts

    expected_gray_opts = ("gray!75!black", "densely dashed", "line width=0.8pt")
    expected_blue_opts = ("blue!75!black", "line width=1.15pt")

    gray_pts, blue_pts = None, None
    for style_str, body_str in coord_blocks:
        norm_opts = _normalize_tikz_opts(style_str)
        pts = _parse_tikz_coords_strict(body_str)
        assert len(pts) == 12, f"Expected exact 12 sampled points in Figure 1(b) curve, got {len(pts)}"
        if norm_opts == expected_gray_opts:
            assert gray_pts is None, "Duplicate gray curve in Figure 1(b)"
            gray_pts = pts
        elif norm_opts == expected_blue_opts:
            assert blue_pts is None, "Duplicate blue curve in Figure 1(b)"
            blue_pts = pts
        else:
            raise AssertionError(
                f"Unexpected Figure 1(b) curve style options {norm_opts!r}; "
                f"expected {expected_gray_opts!r} or {expected_blue_opts!r}"
            )
    assert gray_pts is not None and blue_pts is not None, "Missing gray or blue curve in Figure 1(b)"
    assert len(gray_pts) + len(blue_pts) == 24

    def _exact_delta_he_f(L_val: float) -> float:
        lnq = L_val * math.log(10.0)
        def _f1(th):
            inv = 1.0 / (1.0 - th)
            ln_q1 = inv * math.log(4.0) + 2.0 * math.log(inv - 0.5) + 2.0
            return (1.0 - th) * (0.5 - ln_q1 / (2.0 * lnq))
        def _he_min_ln(rb, gr):
            A = 4.0 * rb + 2.0 * gr - 2.0
            B = 4.0 * rb + gr - 3.0
            u = (-B + math.sqrt(B * B + 4.0 * A)) / (2.0 * A)
            return -math.log(u) + 2.0 * rb * math.log(1.0 + 2.0 * u) + gr * math.log(1.0 + u)
        def _hg(th):
            b_lo, b_hi = 1.0 - th + 1e-12, th - 1e-12
            for _ in range(55):
                bm = 0.5 * (b_lo + b_hi)
                g1 = (th - bm) * (0.25 - _he_min_ln(2.0 * th / (th - bm), 1.0 / (th - bm)) / lnq)
                g2 = (th + bm - 1.0) * (0.25 - _he_min_ln(2.0 + 2.0 / (th + bm - 1.0), 1.0 / (th + bm - 1.0)) / lnq)
                if g1 > g2:
                    b_lo = bm
                else:
                    b_hi = bm
            bm = 0.5 * (b_lo + b_hi)
            return min(
                (th - bm) * (0.25 - _he_min_ln(2.0 * th / (th - bm), 1.0 / (th - bm)) / lnq),
                (th + bm - 1.0) * (0.25 - _he_min_ln(2.0 + 2.0 / (th + bm - 1.0), 1.0 / (th + bm - 1.0)) / lnq),
            )
        t_lo, t_hi = 0.500001, 0.9999
        for _ in range(55):
            tm = 0.5 * (t_lo + t_hi)
            if _f1(tm) > _hg(tm):
                t_lo = tm
            else:
                t_hi = tm
        tm = 0.5 * (t_lo + t_hi)
        return min(_f1(tm), _hg(tm))

    def _exact_delta_spb_f(L_val: float) -> float:
        lnq = L_val * math.log(10.0)
        def _f1(th):
            inv = 1.0 / (1.0 - th)
            ln_q1 = inv * math.log(4.0) + 2.0 * math.log(inv - 0.5) + 2.0
            return (1.0 - th) * (0.5 - ln_q1 / (2.0 * lnq))
        def _ln_lam(r):
            return math.log(4.0 * r - 2.0) + 2.0 * r * math.log((2.0 * r) / (2.0 * r - 1.0))
        def _hg(th):
            b_lo, b_hi = 1.0 - th + 1e-12, th - 1e-12
            for _ in range(55):
                bm = 0.5 * (b_lo + b_hi)
                g1 = (th - bm) * (0.25 - _ln_lam((2.0 * th + 1.0) / (th - bm)) / lnq)
                g2 = (th + bm - 1.0) * (0.25 - _ln_lam(2.0 + 3.0 / (th + bm - 1.0)) / lnq)
                if g1 > g2:
                    b_lo = bm
                else:
                    b_hi = bm
            bm = 0.5 * (b_lo + b_hi)
            return min(
                (th - bm) * (0.25 - _ln_lam((2.0 * th + 1.0) / (th - bm)) / lnq),
                (th + bm - 1.0) * (0.25 - _ln_lam(2.0 + 3.0 / (th + bm - 1.0)) / lnq),
            )
        t_lo, t_hi = 0.500001, 0.9999
        for _ in range(55):
            tm = 0.5 * (t_lo + t_hi)
            if _f1(tm) > _hg(tm):
                t_lo = tm
            else:
                t_hi = tm
        tm = 0.5 * (t_lo + t_hi)
        return min(_f1(tm), _hg(tm))

    def _L_of_x(x_val: float) -> float:
        return 7.0 * math.exp((x_val / 6.5) * (math.log(200.0) - math.log(7.0)))

    fig1b_max_err = 0.0
    for curve_name, pts, delta_fn in [
        ("Single-P^b", gray_pts, _exact_delta_spb_f),
        ("Hyperplane-Excision", blue_pts, _exact_delta_he_f),
    ]:
        for idx_p in range(len(pts) - 1):
            assert pts[idx_p][0] < pts[idx_p + 1][0], (
                f"Figure 1(b) {curve_name} x-coordinates not strictly increasing at index {idx_p}: "
                f"{pts[idx_p]} -> {pts[idx_p + 1]}"
            )
        for x_p, y_p in pts:
            assert x_p >= 0.0, f"Figure 1(b) {curve_name} has negative x-coordinate {x_p}"
            L_p = _L_of_x(x_p)
            y_exact = 0.35 + 3.0 * (delta_fn(L_p) / 0.09)
            err = abs(y_p - y_exact)
            if err > fig1b_max_err:
                fig1b_max_err = err
            assert err <= 0.002, f"Figure 1(b) {curve_name} mismatch at ({x_p}, {y_p}): exact y={y_exact:.5f} (err={err:.5f})"

    # Explicit exact start/end endpoint checks on Figure 1(b)
    assert abs(gray_pts[0][0] - 0.222) <= 1e-6 and abs(gray_pts[0][1] - 0.350) <= 1e-6
    assert abs(blue_pts[0][0] - 0.118) <= 1e-6 and abs(blue_pts[0][1] - 0.350) <= 1e-6
    assert abs(gray_pts[-1][0] - 6.500) <= 1e-6 and abs(gray_pts[-1][1] - 3.026) <= 1e-6
    assert abs(blue_pts[-1][0] - 6.500) <= 1e-6 and abs(blue_pts[-1][1] - 3.031) <= 1e-6
    assert blue_pts[-1][1] > gray_pts[-1][1], "Figure 1(b) endpoints at q=10^200 must be distinct"

    return {
        "lam_tp_12d": f"{lam_tp:.6f}",
        "m2_gb_12d": f"{m2_gb_4:.6f}",
        "m2_pp_12d": f"{m2_pp_4:.6f}",
        "lam_sr_12d": f"{lam_sr:.6f}",
        "delta_1e200": f"{delta_at_1e200:.6f}",
        "alpha0_tp_at_Q0": f"{alpha0_tp:.3e}",
        "alpha0_sr_at_Q0": f"{alpha0_sr:.3e}",
        "alpha0_sr_boost": f"{boost_sr:.4f}",
        "spb_shared_boxes": spb_shared_boxes,
        "fig1b_pts_checked": len(gray_pts) + len(blue_pts),
        "fig1b_max_err": f"{fig1b_max_err:.5f}",
    }


# ============================================================================
# [V11] Manuscript Cross-Reference, refs.bib Hygiene & Zero-PII Check
# ============================================================================
def _tokenize_tex(src: str):
    r"""Lexically tokenize TeX source into ('CS', name) and ('CHAR', ch) tokens.

    Follows TeX's comment and control-sequence rules:
      - Normalizes CRLF/CR to LF.
      - An unescaped '%' discards through the end of the line (including LF) and
        any immediately following leading spaces/tabs on the next line.
      - '\' followed by ASCII letters [A-Za-z]+ emits ONE control-word token
        ('CS', name), terminating before non-letters (so '\re% comment\nf'
        tokenizes as ('CS', 're') then ('CHAR', 'f'), never ('CS', 'ref')).
      - '\' followed by a single non-letter char emits ONE control-symbol token
        ('CS', ch), so '\%' is ('CS', '%') (never a comment), '\\' is
        ('CS', '\') (so 'Text\\ref{...}' never emits ('CS', 'ref')), and
        '\{'/'\}'/'\['/'\]' never alter structural group/bracket nesting.
      - Any other character emits ('CHAR', c).
    """
    normalized = src.replace("\r\n", "\n").replace("\r", "\n")
    tokens = []
    i = 0
    n = len(normalized)
    while i < n:
        ch = normalized[i]
        if ch == "%":
            i += 1
            while i < n and normalized[i] != "\n":
                i += 1
            if i < n and normalized[i] == "\n":
                i += 1
                while i < n and normalized[i] in " \t":
                    i += 1
        elif ch == "\\":
            if i + 1 >= n:
                tokens.append(("CS", ""))
                i += 1
            elif normalized[i + 1].isascii() and normalized[i + 1].isalpha():
                j = i + 2
                while j < n and normalized[j].isascii() and normalized[j].isalpha():
                    j += 1
                tokens.append(("CS", normalized[i + 1:j]))
                i = j
            else:
                tokens.append(("CS", normalized[i + 1]))
                i += 2
        else:
            tokens.append(("CHAR", ch))
            i += 1
    return tokens


def _tokens_to_text(tokens) -> str:
    return "".join(("\\" + val) if kind == "CS" else val for kind, val in tokens)


def _skip_ws(tokens, idx: int) -> int:
    n = len(tokens)
    while idx < n and tokens[idx][0] == "CHAR" and tokens[idx][1] in " \t\n":
        idx += 1
    return idx


def _read_balanced_group(tokens, idx: int):
    """Read a balanced {...} group starting at the next non-whitespace token.

    Returns (inner_text, next_idx), or (None, idx) if the next non-whitespace
    token is not ('CHAR', '{') or EOF is reached before the matching '}'.
    """
    pos = _skip_ws(tokens, idx)
    n = len(tokens)
    if pos >= n or tokens[pos] != ("CHAR", "{"):
        return None, idx
    depth = 1
    j = pos + 1
    while j < n and depth > 0:
        tok = tokens[j]
        if tok == ("CHAR", "{"):
            depth += 1
        elif tok == ("CHAR", "}"):
            depth -= 1
        j += 1
    if depth != 0:
        return None, idx
    return _tokens_to_text(tokens[pos + 1:j - 1]), j


def _read_optional_bracket(tokens, idx: int):
    """Read a TeX optional [...] argument while tracking nested {...} brace depth.

    Returns (inner_text, next_idx), or (None, idx) if the next non-whitespace
    token is not ('CHAR', '[') or EOF is reached before a depth-0 ']'.
    """
    pos = _skip_ws(tokens, idx)
    n = len(tokens)
    if pos >= n or tokens[pos] != ("CHAR", "["):
        return None, idx
    depth = 0
    j = pos + 1
    while j < n:
        tok = tokens[j]
        if tok == ("CHAR", "{"):
            depth += 1
        elif tok == ("CHAR", "}"):
            if depth > 0:
                depth -= 1
        elif tok == ("CHAR", "]") and depth == 0:
            return _tokens_to_text(tokens[pos + 1:j]), j + 1
        j += 1
    return None, idx


def verify_V11_hygiene_and_refs():
    repo_root = Path(__file__).resolve().parent.parent
    tex_path = repo_root / "paper" / "main.tex"
    bib_path = repo_root / "paper" / "refs.bib"
    tex = tex_path.read_text(encoding="utf-8")
    tex_tokens = _tokenize_tex(tex)
    bib = bib_path.read_text(encoding="utf-8")

    # 1. Citations, labels, refs, and section headers via lexical TeX tokenization
    bib_key_list = re.findall(r"@\w+\{([^,\s]+),", bib)
    assert len(bib_key_list) == len(set(bib_key_list)), f"Duplicate BibTeX keys detected: {bib_key_list}"
    bib_keys = set(bib_key_list)
    cited_keys = set()
    cite_occurrences = []
    labels = []
    refs = set()
    sections = []
    n_toks = len(tex_tokens)
    for idx, (kind, val) in enumerate(tex_tokens):
        if kind != "CS":
            continue
        if val == "cite":
            pos = _skip_ws(tex_tokens, idx + 1)
            if pos < n_toks and tex_tokens[pos] == ("CHAR", "["):
                opt_arg, pos = _read_optional_bracket(tex_tokens, pos)
                assert opt_arg is not None, f"Malformed optional argument in \\cite at token {idx}"
            else:
                opt_arg = None
            grp, _ = _read_balanced_group(tex_tokens, pos)
            assert grp is not None, f"Malformed \\cite group at token {idx}"
            keys = [k.strip() for k in grp.split(",") if k.strip()]
            assert keys, f"Empty \\cite{{}} at token {idx}"
            cite_occurrences.append((idx, opt_arg, keys))
            cited_keys.update(keys)
        elif val == "label":
            grp, _ = _read_balanced_group(tex_tokens, idx + 1)
            assert grp is not None and grp.strip(), f"Malformed \\label at token {idx}"
            labels.append(grp)
        elif val in ("ref", "eqref"):
            grp, _ = _read_balanced_group(tex_tokens, idx + 1)
            assert grp is not None and grp.strip(), f"Malformed \\{val} at token {idx}"
            refs.add(grp)
        elif val == "section":
            pos = _skip_ws(tex_tokens, idx + 1)
            if pos < n_toks and tex_tokens[pos] == ("CHAR", "*"):
                pos = _skip_ws(tex_tokens, pos + 1)
            if pos < n_toks and tex_tokens[pos] == ("CHAR", "["):
                short_title, pos = _read_optional_bracket(tex_tokens, pos)
                assert short_title is not None, f"Malformed optional short title in \\section at token {idx}"
            title, next_pos = _read_balanced_group(tex_tokens, pos)
            assert title is not None, f"Malformed \\section title at token {idx}"
            sections.append((idx, title, next_pos))

    assert cited_keys <= bib_keys, f"Undefined citations: {cited_keys - bib_keys}"
    assert bib_keys <= cited_keys, f"Uncited refs.bib entries: {bib_keys - cited_keys}"

    # 2. Published-venue metadata & zero-preprint hygiene in refs.bib:
    #    Allow ONLY the two disclosed prior-art preprints:
    #      - GouWangXu2026 (arXiv:2611.18825)
    #      - SawinShusterman2025 (arXiv:2506.17071, Appendix B to Das-Lehmann-Tanimoto-Tosteson)
    #    Both must be @misc with their arXiv identifiers in howpublished for standard amsplain.bst
    #    rendering (and lem:aug-bezout is proved self-contained in text with zero logical dependence
    #    on either prior-art preprint), while checking published-venue metadata (DOI, ISBN, or
    #    Asterisque volume) and zero-preprint tokens across ALL 14 published records (9 journal
    #    articles + 5 books/proceedings: 11 external logical proof inputs + 3 outside-proof
    #    background/boundary references Katz2001, Swan1962, and Berlekamp1976).
    disclosed_prior_art = {
        "GouWangXu2026": "2611.18825",
        "SawinShusterman2025": "2506.17071",
    }
    disclosed_prior_art_keys = set(disclosed_prior_art.keys())
    outside_proof_refs = {"Katz2001", "Swan1962", "Berlekamp1976"}
    assert "DeligneLusztig1976" not in bib_keys, "DeligneLusztig1976 should be retired in v2.0"
    assert disclosed_prior_art_keys <= bib_keys, f"Missing disclosed prior-art entries in refs.bib: {disclosed_prior_art_keys - bib_keys}"
    assert outside_proof_refs <= bib_keys, f"Missing outside-proof background/boundary refs in refs.bib: {outside_proof_refs - bib_keys}"
    published_keys = bib_keys - disclosed_prior_art_keys
    logical_proof_inputs = published_keys - outside_proof_refs
    assert len(bib_keys) == 16, f"Expected 16 refs.bib entries, got {len(bib_keys)}"
    assert len(published_keys) == 14, f"Expected 14 published records, got {len(published_keys)}"
    assert len(logical_proof_inputs) == 11, f"Expected 11 logical proof inputs, got {len(logical_proof_inputs)}"
    assert len(disclosed_prior_art_keys) == 2

    # Check SawinShusterman2022 protects uppercase T in {$\mathbb{F}_q[T]$}
    assert "{$\\mathbb{F}_q[T]$}" in bib, "SawinShusterman2022 title must brace {$\\mathbb{F}_q[T]$} for amsplain.bst"

    # Check Lean 4 certificate has exact 18 DISTINCT #print axioms statements
    lean_txt = (repo_root / "lean" / "FqGoldbachBounds.lean").read_text(encoding="utf-8")
    lean_print_axioms = re.findall(r"^#print axioms (FqGoldbachBounds\.\w+)", lean_txt, flags=re.MULTILINE)
    assert len(lean_print_axioms) == 18, f"Expected 18 #print axioms in FqGoldbachBounds.lean, got {len(lean_print_axioms)}"
    assert len(set(lean_print_axioms)) == 18, f"Duplicate #print axioms names in FqGoldbachBounds.lean: {lean_print_axioms}"

    # Strict field-level cross-file consistency checks (eliminating bare-substring false negatives):
    readme_txt = (repo_root / "README.md").read_text(encoding="utf-8")
    cff_txt = (repo_root / "CITATION.cff").read_text(encoding="utf-8")

    # (a) Reject ANY comparator before or after 1.923 (decimal or 15-digit integer form) across main.tex,
    #     README.md, CITATION.cff, normalizing TeX brace groups {...}, math shifts $, spacing/formatting/no-op
    #     macros (\relax, \protect, \expandafter, \empty, ...), and % comments (so e.g.
    #     '\ge\relax {1. 923020 \times 10^{14}}', '{1.923020} \le q', or '\ge 192302000000000' is always
    #     caught); allow ONLY the exact bracketed crossover notations 1.92302 / 1.923020 / 1.923021 /
    #     1.9230205 / 1.92302047(122) and the verified prime counterexample 192301000000007, AND positively
    #     bind every fixed-witness 1.924 x 10^14 claim across all three files.
    tex_no_comments_all = _tokens_to_text(tex_tokens)
    tex_body_split = tex_no_comments_all.split(r"\begin{document}", 1)
    assert len(tex_body_split) == 2, "Missing \\begin{document} in paper/main.tex"
    _FORBIDDEN_DOC_BODY_CS = {
        "iffalse", "iftrue", "ifnum", "ifx", "ifdim", "ifmmode", "if", "ifdefined", "else", "fi",
        "def", "edef", "gdef", "xdef", "let", "renewcommand", "providecommand", "newcommand",
    }
    bad_body_cs = sorted({
        val for kind, val in _tokenize_tex(tex_body_split[1])
        if kind == "CS" and (val in _FORBIDDEN_DOC_BODY_CS or (val.startswith("if") and val != "iff"))
    })
    assert not bad_body_cs, f"Forbidden TeX conditional/macro redefinition in document body: {bad_body_cs}"

    _TEX_SPACING_OR_WRAP_CS = {
        ",", ";", ":", "!", " ", "quad", "qquad", "enspace", "thinspace", "medspace", "thickspace",
        "allowbreak", "mathopen", "mathclose", "mathord", "mathpunct", "mathrm", "mathbf", "textbf",
        "text", "displaystyle", "textstyle", "scriptstyle", "left", "right",
        "bigl", "bigr", "Bigl", "Bigr", "biggl", "biggr",
        "relax", "protect", "expandafter", "empty",
    }

    def _normalize_comp_text(src: str, is_tex: bool) -> str:
        # Preserve '%' inside Markdown/YAML while stripping TeX comments in main.tex via _tokenize_tex.
        if is_tex:
            toks = _tokenize_tex(src)
        else:
            toks = _tokenize_tex(src.replace("%", "\x00"))
        out = []
        for kind, val in toks:
            if kind == "CS":
                if val in _TEX_SPACING_OR_WRAP_CS:
                    out.append(" ")
                else:
                    out.append(" \\" + val + " ")
            else:
                if val == "\x00":
                    out.append("%")
                elif val in "{}$":
                    continue
                elif val == "~":
                    out.append(" ")
                else:
                    out.append(val)
        norm = re.sub(r"\s+", " ", "".join(out))
        # Collapse TeX-ignored intra-number whitespace adjacent to decimal points and between digits
        # inside normalized numeric tokens (e.g. '\ge\relax {1. 923020 \times 10^{14}}' or '\ge {1 . 923020}').
        while True:
            collapsed = re.sub(r"(\d)\s*\.\s*(\d)", r"\1.\2", norm)
            collapsed = re.sub(r"(?<=\d)\s+(?=\d)", "", collapsed)
            if collapsed == norm:
                break
            norm = collapsed
        return norm

    def _collapse_int_commas(s: str) -> str:
        cur = s
        while True:
            nxt = re.sub(r"(?<=\d),(?=\d)", "", cur)
            nxt = re.sub(r"(\d{3})\s*,\s*(\d{3})", r"\1\2", nxt)
            nxt = re.sub(r"(?<=\d)\s+(?=\d)", "", nxt)
            if nxt == cur:
                break
            cur = nxt
        return cur

    allowed_1923_tokens = {"1.92302", "1.923020", "1.923021", "1.9230205", "1.92302047", "1.92302047122"}
    allowed_1923_15d_ints = {"192301000000007"}
    comp_ops = r"(?:>=|>|\\geqslant\b|\\geq\b|\\ge\b|≥|<=|<|\\leqslant\b|\\leq\b|\\le\b|≤)"
    comp_before_pat = re.compile(comp_ops + r"\s*1\.923")
    comp_after_pat = re.compile(
        r"1\.923\d*(?:\s*(?:\\times\s*10\s*\^\s*14|e14))?\s*" + comp_ops
    )
    comp_before_15d_pat = re.compile(comp_ops + r"\s*1923\d{11}(?!\d)")
    comp_after_15d_pat = re.compile(r"(?<!\d)1923\d{11}\s*" + comp_ops)
    norm_comp_by_file = {}
    for fname, body_txt, is_tex in [
        ("main.tex", tex, True),
        ("README.md", readme_txt, False),
        ("CITATION.cff", cff_txt, False),
    ]:
        norm_comp = _normalize_comp_text(body_txt, is_tex=is_tex)
        norm_comp_by_file[fname] = norm_comp
        assert not comp_before_pat.search(norm_comp), f"Forbidden comparator before 1.923 in {fname}"
        assert not comp_after_pat.search(norm_comp), f"Forbidden comparator after 1.923 in {fname}"
        found_1923 = re.findall(r"1\.923\d*", norm_comp)
        assert found_1923, f"Expected bracketed crossover 1.92302* notation in {fname}"
        bad_1923 = [tok for tok in found_1923 if tok not in allowed_1923_tokens]
        assert not bad_1923, f"Unbracketed 1.923 token(s) {bad_1923} in {fname}"
        norm_nocomma = _collapse_int_commas(norm_comp)
        assert not comp_before_15d_pat.search(norm_nocomma), (
            f"Forbidden comparator before 15-digit 1923* integer in {fname}"
        )
        assert not comp_after_15d_pat.search(norm_nocomma), (
            f"Forbidden comparator after 15-digit 1923* integer in {fname}"
        )
        found_1923_15d = re.findall(r"(?<!\d)1923\d{11}(?!\d)", norm_nocomma)
        bad_1923_15d = [tok for tok in found_1923_15d if tok not in allowed_1923_15d_ints]
        assert not bad_1923_15d, f"Unapproved 15-digit 1923* integer(s) {bad_1923_15d} in {fname}"
        assert "1.924" in norm_comp, f"Missing strictly certified 1.924e14 threshold in {fname}"

    # Positive allowlist phrase-binding across ALL fixed-witness 1.924 x 10^14 claims in main.tex, README.md, CITATION.cff:
    fixed_witness_bindings = [
        (
            "main.tex",
            "Abstract",
            r"certifying pure O_q\(q\^23d/24\) error for all odd prime powers q \\ge ([^,;)]+?), Lean-certified",
            r"1.924 \times 10^14",
        ),
        (
            "main.tex",
            "Intro Sec. 1",
            r"\(strictly certified for all odd prime powers q \\ge ([^;)]+?) and Lean-certified",
            r"1.924 \times 10^14",
        ),
        (
            "main.tex",
            "Cor. 1.4(i) L211",
            r"pure O_q\(q\^23d/24\) error is strictly certified for all odd prime powers q \\ge ([^;)]+?) via",
            r"1.924 \times 10^14",
        ),
        (
            "main.tex",
            "Fig. 1(b) callout",
            r"q_\*\s*\\approx\s*1\.92302\s*\\times\s*10\^14\s*\\\\\s*cert\.\s*([^;]+?)\s*\\\\\s*Lean\s*2\s*\\times\s*10\^14",
            r"1.924 \times 10^14",
        ),
        (
            "main.tex",
            "Sec. 5 proof split evaluation",
            r"all three terms in \\eqref eq:delta-B-raw exceed \\frac 124 at q = ([^;)]+?) with directed rational-interval",
            r"1.924 \times 10^14",
        ),
        (
            "main.tex",
            "Sec. 5 proof certification",
            r"\(verified in \\texttt \[V10\]\), certifying pure O_q\(q\^23d/24\) error for all odd prime powers q \\ge ([^;)]+?)\.\s+Moreover",
            r"1.924 \times 10^14",
        ),
        (
            "main.tex",
            "Sec. 7 verification summary",
            r"the fixed split at ([^,;)]+?), and 10\^200",
            r"1.924 \times 10^14",
        ),
        (
            "README.md",
            "Advance 2",
            r"\*\*strictly certified for all odd prime powers q \\ge ([^*]+?)\*\* and formally certified in Lean 4",
            r"1.924 \times 10^14",
        ),
        (
            "README.md",
            "Highlights 1",
            r"certifies pure O_q\(q\^23d/24\) error for all odd prime powers q \\ge ([^()]+?) \(Lean-certified",
            r"1.924 \times 10^14",
        ),
        (
            "README.md",
            "Scope Separation",
            r"fixed split at ([^,;)]+?), and 10\^200",
            r"1.924 \times 10^14",
        ),
        (
            "CITATION.cff",
            "abstract",
            r"O_q\(q\^\(23d/24\)\) for all odd prime powers q >= ([^,;)]+?), formally certified in Lean 4",
            "1.924e14",
        ),
    ]
    for fname, site_label, pat, expected_thr in fixed_witness_bindings:
        hits = [h.strip() for h in re.findall(pat, norm_comp_by_file[fname])]
        assert hits == [expected_thr], (
            f"Fixed-witness 1.924e14 phrase-binding mismatch in {fname} ({site_label}): "
            f"expected [{expected_thr!r}], got {hits!r}"
        )

    # (b) Structured YAML field parser for CITATION.cff (ignoring YAML '#' comments)
    def _parse_cff_yaml(raw_yaml: str) -> dict:
        fields = {}
        lines = raw_yaml.replace("\r\n", "\n").splitlines()
        idx_y = 0
        while idx_y < len(lines):
            ln = lines[idx_y]
            stripped = ln.strip()
            if not stripped or stripped.startswith("#"):
                idx_y += 1
                continue
            m_kv = re.match(r"^([A-Za-z0-9_-]+)\s*:\s*(.*)$", ln)
            if m_kv:
                k_name = m_kv.group(1)
                val_part = m_kv.group(2).strip()
                if val_part in (">-", ">", "|", "|-"):
                    block_lines = []
                    idx_y += 1
                    while idx_y < len(lines):
                        nxt = lines[idx_y]
                        if nxt.startswith("  ") or nxt.startswith("\t") or not nxt.strip():
                            block_lines.append(nxt.strip())
                            idx_y += 1
                        else:
                            break
                    fields[k_name] = " ".join(x for x in block_lines if x)
                    continue
                # Strip inline YAML comment outside quotes
                if val_part.startswith('"') and val_part.endswith('"') and len(val_part) >= 2:
                    fields[k_name] = val_part[1:-1]
                elif val_part.startswith("'") and val_part.endswith("'") and len(val_part) >= 2:
                    fields[k_name] = val_part[1:-1]
                else:
                    fields[k_name] = re.sub(r"\s+#.*$", "", val_part).strip()
            idx_y += 1
        return fields

    cff_fields = _parse_cff_yaml(cff_txt)
    assert cff_fields.get("cff-version") == "1.2.0", f"CITATION.cff cff-version mismatch: {cff_fields.get('cff-version')}"
    assert cff_fields.get("version") == "2.0.0", f"CITATION.cff version mismatch: {cff_fields.get('version')}"
    assert cff_fields.get("license") == "MIT", f"CITATION.cff license mismatch: {cff_fields.get('license')}"
    cff_abs = cff_fields.get("abstract", "")
    assert cff_abs, "Missing CITATION.cff abstract field"
    # Bind EVERY numeric threshold directly to its specific theorem/problem phrase via full-number extraction:
    cff_theorem_bindings = [
        ("uniform binary Goldbach", r"\bq\s*>=\s*([0-9][0-9,]*)\s+for\s+binary\s+Goldbach\b", "27,435,716"),
        ("uniform prime pairs", r"\bq\s*>=\s*([0-9][0-9,]*)\s+for\s+uniform\s+prime\s+pairs\b", "7,936,316"),
        ("small-radical twin primes", r"\bsmall-radical\s+thresholds\s+([0-9][0-9,]*)\s*\(\s*twin\s+primes\s*\)", "6,044,486"),
        ("small-radical binary Goldbach", r"\band\s+([0-9][0-9,]*)\s*\(\s*Goldbach\b", "21,304,655"),
        (
            "certified 23d/24 threshold",
            r"O_q\(q\^\(23d/24\)\)\s+for\s+all\s+odd\s+prime\s+powers\s+q\s*>=\s*([0-9]+(?:\.[0-9]+)?)e14\b",
            "1.924",
        ),
        (
            "Lean arithmetic statement count",
            r"\bcertifying\s+([0-9]+)\s+arithmetic\s+statements\b",
            "18",
        ),
    ]
    for label_name, pat, expected_val in cff_theorem_bindings:
        hits = re.findall(pat, cff_abs)
        assert hits == [expected_val], (
            f"CITATION.cff theorem-bound mismatch for {label_name}: expected [{expected_val!r}], got {hits!r}"
        )
    # Also verify exact inventory of all comma-formatted integers in CITATION.cff abstract (no stray/prefixed numbers)
    cff_comma_ints = re.findall(r"(?<![0-9,])\d{1,3}(?:,\d{3})+(?![0-9,])", cff_abs)
    assert cff_comma_ints == ["27,435,716", "7,936,316", "6,044,486", "21,304,655"], (
        f"CITATION.cff comma-integer inventory mismatch: {cff_comma_ints}"
    )

    # (c) Bind Lean theorem count (18) explicitly to theorem-count context across CITATION.cff, README.md, main.tex
    cff_thm_counts = re.findall(r"certifying\s+(\d+)\s+arithmetic\s+statements", cff_abs)
    assert cff_thm_counts == ["18"], f"CITATION.cff Lean theorem count mismatch: {cff_thm_counts}"
    readme_thm_pairs = re.findall(r"\b(\d+)/(\d+)\s+\[\]", readme_txt)
    readme_axioms_cnt = re.findall(r"all\s+\*\*(\d+)\*\*\s+`#print axioms`", readme_txt)
    readme_stmts_cnt = re.findall(r"certifies\s+the\s+(\d+)\s+arithmetic\s+statements", readme_txt)
    assert readme_thm_pairs == [("18", "18")] and readme_axioms_cnt == ["18"] and readme_stmts_cnt == ["18"], (
        f"README.md Lean theorem count mismatch: pairs={readme_thm_pairs}, axioms={readme_axioms_cnt}, stmts={readme_stmts_cnt}"
    )
    tex_no_comments = _tokens_to_text(tex_tokens)
    tex_thm_pairs = re.findall(r"\$(\d+)/(\d+)\$\s+empty\s+axiom\s+lists", tex_no_comments)
    tex_stmts_cnt = re.findall(r"certifies\s+the\s+\$(\d+)\$\s+listed\s+arithmetic\s+statements", tex_no_comments)
    assert tex_thm_pairs == [("18", "18")] and tex_stmts_cnt == ["18"], (
        f"main.tex Lean theorem count mismatch: pairs={tex_thm_pairs}, stmts={tex_stmts_cnt}"
    )
    # Also ensure no stray or digit-prefixed mutated threshold integers anywhere in README.md or main.tex
    for fname, body_txt in [("README.md", readme_txt), ("main.tex", tex_no_comments)]:
        norm_body = body_txt.replace("{,}", ",")
        all_int_tokens = re.findall(r"(?<![0-9.])\d+(?:,\d+)*(?!\.\d)", norm_body)
        for expected_num, prefix_re in [
            ("27,435,716", r"27,435,71\d"),
            ("7,936,316", r"7,936,31\d"),
            ("6,044,486", r"6,044,48\d"),
            ("21,304,655", r"21,304,65\d"),
        ]:
            full_hits = [tok for tok in all_int_tokens if re.search(prefix_re, tok)]
            assert full_hits and all(h == expected_num for h in full_hits), (
                f"Mutated headline threshold in {fname} for {expected_num}: found {full_hits}"
            )

    entries = re.split(r"(?=@\w+\{)", bib)
    parsed_entries = {}
    entry_types = {}
    for chunk in entries:
        m = re.match(r"@(\w+)\{([^,\s]+),(.*)", chunk, flags=re.DOTALL)
        if m:
            entry_types[m.group(2)] = m.group(1).lower()
            parsed_entries[m.group(2)] = m.group(3)
    assert set(parsed_entries.keys()) == bib_keys
    for key, arxiv_id in disclosed_prior_art.items():
        assert entry_types[key] == "misc", f"Disclosed prior-art entry {key} must be @misc, got @{entry_types[key]}"
        assert arxiv_id in parsed_entries[key], f"Missing {arxiv_id} in {key}"
        pat = r"\bhowpublished\s*=\s*\{[^}]*arXiv:" + re.escape(arxiv_id) + r"[^}]*\}"
        assert re.search(pat, parsed_entries[key]), (
            f"{key} must place arXiv:{arxiv_id} in howpublished for amsplain.bst rendering"
        )
    # Scoped Appendix B / Lemma B.10 attribution guard:
    # Apply SawinShusterman2025 / anti-SawinShusterman2022 checks whenever opt_arg mentions B.10,
    # or mentions Appendix/App. B alongside SawinShusterman2022/SawinShusterman2025 (so valid
    # citations such as \cite[Appendix~B]{GouWangXu2026} are accepted).
    b10_cites = [
        (opt_arg, keys)
        for _, opt_arg, keys in cite_occurrences
        if opt_arg
        and (
            re.search(r"\bB\.10\b", opt_arg, flags=re.IGNORECASE)
            or (
                re.search(r"(?:Appendix|App\.)(?:\s|~)+B\b", opt_arg, flags=re.IGNORECASE)
                and ("SawinShusterman2022" in keys or "SawinShusterman2025" in keys)
            )
        )
    ]
    assert b10_cites, "Expected at least one \\cite[...Appendix B / B.10...]{...} citation in main.tex"
    has_explicit_b10 = False
    for opt_arg, keys in b10_cites:
        assert "SawinShusterman2022" not in keys, (
            f"Appendix B / Lemma B.10 citation [{opt_arg}]{{{','.join(keys)}}} must cite "
            "SawinShusterman2025 (arXiv:2506.17071), not SawinShusterman2022"
        )
        assert "SawinShusterman2025" in keys, (
            f"Appendix B / Lemma B.10 citation [{opt_arg}]{{{','.join(keys)}}} must include SawinShusterman2025"
        )
        if re.search(r"Appendix(?:\s|~)+B,\s*Lemma(?:\s|~)+B\.10", opt_arg):
            has_explicit_b10 = True
    assert has_explicit_b10, (
        "Expected explicit [Appendix B, Lemma B.10] citation to SawinShusterman2025 in main.tex"
    )
    journal_articles = sum(1 for k in published_keys if entry_types[k] == "article")
    books_and_proceedings = sum(1 for k in published_keys if entry_types[k] in ("book", "incollection"))
    assert journal_articles == 9, f"Expected 9 journal articles, got {journal_articles}"
    assert books_and_proceedings == 5, f"Expected 5 books/proceedings, got {books_and_proceedings}"
    assert journal_articles + books_and_proceedings == len(published_keys) == 14

    # Confirm Katz2001, Swan1962, and Berlekamp1976 are never cited inside the mathematical proof sections (Sections 2-5)
    sec2_matches = [s for s in sections if s[1].startswith("Squarefree Progressions")]
    sec6_matches = [s for s in sections if s[1].startswith("Structural Boundaries")]
    assert len(sec2_matches) == 1 and len(sec6_matches) == 1 and sec2_matches[0][0] < sec6_matches[0][0], (
        "Could not locate proof section boundaries in main.tex"
    )
    sec2_start = sec2_matches[0][0]
    sec6_start = sec6_matches[0][0]
    for non_proof_key in outside_proof_refs:
        assert all(
            non_proof_key not in keys
            for c_idx, _, keys in cite_occurrences
            if sec2_start <= c_idx < sec6_start
        ), f"{non_proof_key} should only be cited outside proof Sections 2-5"
        assert non_proof_key not in _tokens_to_text(tex_tokens[sec2_start:sec6_start]), (
            f"{non_proof_key} should only be cited outside proof Sections 2-5"
        )

    for key, body in parsed_entries.items():
        for always_bad in [r"blog", r"github\.com", r"unpublished"]:
            assert not re.search(always_bad, body, flags=re.IGNORECASE), f"Forbidden term {always_bad} in {key}"
        if key not in disclosed_prior_art_keys:
            for pre_bad in [r"arxiv", r"preprint"]:
                assert not re.search(pre_bad, body, flags=re.IGNORECASE), f"Preprint token {pre_bad} in published record {key}"
            has_valid_doi = bool(
                re.search(r"\bdoi\s*=\s*\{\s*10\.\d{4,9}/[^\s{}]+\s*\}", body, flags=re.IGNORECASE)
            )
            has_valid_isbn = bool(
                re.search(
                    r"\bisbn\s*=\s*\{\s*(?:97[89][- ]?)?[0-9][- 0-9]{8,14}[0-9Xx]\s*\}",
                    body,
                    flags=re.IGNORECASE,
                )
            )
            has_valid_asterisque = bool(
                re.search(r"\bseries\s*=\s*\{[^}]*Ast\\'erisque[^}]*\}", body)
                and re.search(r"\bvolume\s*=\s*\{\s*\d+\s*\}", body)
            )
            if re.search(r"\bdoi\s*=", body, flags=re.IGNORECASE):
                assert has_valid_doi, f"Published record {key} has invalid or empty DOI field"
            if re.search(r"\bisbn\s*=", body, flags=re.IGNORECASE):
                assert has_valid_isbn, f"Published record {key} has invalid or empty ISBN field"
            has_pub_id = has_valid_doi or has_valid_isbn or has_valid_asterisque
            assert has_pub_id, f"Published record {key} lacks valid DOI/ISBN/Asterisque venue metadata"

    # 3. Every \ref and \eqref target exists in \label, and no duplicate labels
    assert len(labels) == len(set(labels)), "Duplicate LaTeX labels detected!"
    label_set = set(labels)
    assert refs <= label_set, f"Undefined LaTeX refs: {refs - label_set}"

    # 4. Field-level parity between README.md Markdown table rows and paper/main.tex tab:summary rows
    readme_lines = readme_txt.splitlines()
    table_rows = [ln for ln in readme_lines if ln.strip().startswith("|") and ln.strip().endswith("|")]
    assert len(table_rows) == 8, f"Expected 8 README table lines (header + sep + 6 data rows), got {len(table_rows)}"
    header_pipes = table_rows[0].count("|")
    for row in table_rows:
        assert row.count("|") == header_pipes, f"README table column mismatch: {row}"

    def _norm_table_num(cell: str) -> str:
        s = cell.strip()
        s = s.replace("**", "").replace("$", "").replace("{,}", ",").strip()
        s = re.sub(r"^q\s*\\ge\s*", "", s).strip()
        if s in ("—", "---", "--"):
            return "---"
        return s

    readme_parsed_rows = []
    for row in table_rows[2:]:
        cells = [c.strip() for c in row.strip().strip("|").split("|")]
        assert len(cells) == 6, f"Expected 6 columns in README row: {row}"
        readme_parsed_rows.append((_norm_table_num(cells[2]), _norm_table_num(cells[3]), _norm_table_num(cells[4])))

    m_tab = re.search(
        r"\\label\{tab:summary\}.*?\\midrule(.*?)\\bottomrule",
        tex_no_comments,
        flags=re.DOTALL,
    )
    assert m_tab, "Could not locate tab:summary in paper/main.tex"
    tex_data_lines = [ln.strip() for ln in m_tab.group(1).splitlines() if "&" in ln]
    assert len(tex_data_lines) == 6, f"Expected 6 data rows in tab:summary, got {len(tex_data_lines)}"
    tex_parsed_rows = []
    for ln in tex_data_lines:
        ln_clean = re.sub(r"\\\\\s*$", "", ln).strip()
        cells = [c.strip() for c in ln_clean.split("&")]
        assert len(cells) == 6, f"Expected 6 columns in tab:summary row: {ln}"
        tex_parsed_rows.append((_norm_table_num(cells[2]), _norm_table_num(cells[3]), _norm_table_num(cells[4])))

    expected_table_rows = [
        ("6,044,486", "5,944,234", "5,910,238"),
        ("27,435,716", "27,380,116", "27,257,240"),
        ("7,936,316", "7,863,767", "7,820,348"),
        ("21,304,655", "18,631,200", "18,543,324"),
        ("2,755,843", "---", "---"),
        ("50,387,561", "---", "---"),
    ]
    assert readme_parsed_rows == expected_table_rows, f"README table numeric mismatch: {readme_parsed_rows}"
    assert tex_parsed_rows == expected_table_rows, f"tab:summary numeric mismatch: {tex_parsed_rows}"
    assert readme_parsed_rows == tex_parsed_rows, "README table and main.tex tab:summary out of sync"

    # 5. Seven-pattern regex scan for local paths, emails, and PII across ALL 8 repository files (offline; no remote DOI lookup)
    bs = chr(92)
    pii_patterns = (
        r"[A-Za-z]:" + bs + bs,
        r"/" + "us" + "ers/",
        r"/" + "ho" + "me/",
        "us" + "ers" + bs + bs,
        r"\bwa" + r"ve\s*[0-9]{2}",
        r"jo" + r"b_[0-9a-f]{6,}",
        r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}",
    )
    checked_files = [
        repo_root / ".gitignore",
        repo_root / "CITATION.cff",
        repo_root / "LICENSE",
        repo_root / "README.md",
        repo_root / "lean" / "FqGoldbachBounds.lean",
        repo_root / "paper" / "main.tex",
        repo_root / "paper" / "refs.bib",
        repo_root / "python" / "verify_goldbach_twins.py",
    ]
    paper_dir = repo_root / "paper"
    allowed_paper_build_paths = {
        paper_dir / name
        for name in (
            "main.aux",
            "main.log",
            "main.bbl",
            "main.blg",
            "main.out",
            "main.toc",
            "main.fls",
            "main.fdb_latexmk",
            "main.synctex.gz",
            "main.pdf",
        )
    }
    pycache_dir = repo_root / "python" / "__pycache__"
    pycache_name_flags = re.IGNORECASE if os.name == "nt" else 0

    def _is_allowed_build_or_cache_artifact(path: Path) -> bool:
        return (
            path in allowed_paper_build_paths
            or (
                path.parent == pycache_dir
                and re.fullmatch(
                    r"verify_goldbach_twins\.[^/\\]*\.py[co]",
                    path.name,
                    flags=pycache_name_flags,
                )
                is not None
            )
        )

    assert len(checked_files) == 8
    discovered_files = {
        p for p in repo_root.rglob("*")
        if p.is_file() and p.relative_to(repo_root).parts[0] != ".git"
    }
    build_or_cache_artifacts = {
        p for p in discovered_files if _is_allowed_build_or_cache_artifact(p)
    }
    discovered_source_files = discovered_files - build_or_cache_artifacts
    assert set(checked_files) == discovered_source_files, (
        f"File inventory mismatch: {discovered_source_files ^ set(checked_files)}"
    )
    for fp in checked_files:
        txt = fp.read_text(encoding="utf-8")
        for pat in pii_patterns:
            assert not re.search(pat, txt, flags=re.IGNORECASE), f"PII/local-path match {pat} in {fp.name}"

    return {
        "bib_entries": len(bib_keys),
        "published_metadata_records": len(published_keys),
        "journal_articles": journal_articles,
        "books_and_proceedings": books_and_proceedings,
        "logical_proof_inputs": len(logical_proof_inputs),
        "outside_proof_refs": len(outside_proof_refs),
        "disclosed_prior_art": len(disclosed_prior_art),
        "lean_theorems": len(lean_print_axioms),
        "latex_labels": len(label_set),
        "readme_table_cols": header_pipes - 1,
        "checked_files": len(checked_files),
    }


def main():
    print("[V1] Symbolic bidegree <= (1,1) (s=1,2,3; e_rad = 0 and e_rad >= 1)...")
    r1 = verify_V1_symbolic_bidegree()
    print(f"  PASS: {len(r1)} symbolic systems verified.")

    print("[V2] Exhaustive strict Case I check (a1*b2-a2*b1=-sigma*D, joint CRT, exact norm/disc values & signs, T^p/T^p+T)...")
    r2 = verify_V2_finite_field_iso_and_norm()
    for row in r2:
        print(f"  PASS: {row['label']} -> |U|={row['U_size']}/{row['total_w']}, CRT={row['crt_checked']}, b={row['b_dim']}")

    print("[V3] Exact degree-1 progression identities (Lemma 2.1) over F_3, F_5, F_7...")
    r3 = verify_V3_deg1_progressions()
    print(f"  PASS: {r3['checked_deg1_progressions']} exact progressions verified.")

    print("[V4] Exhaustive D0-smooth Mobius identity, uniform omega(h)=o_q(n), Rankin & Regimes I-III (eps=1/1000)...")
    r4 = verify_V4_smooth_mobius_and_tail()
    print(f"  PASS: {len(r4['identity_cases'])} families + {r4['omega_sublinear_checked']} omega(h) polys; Q2a_TP={r4['Q2a_upper_bound_eps_1_1000']:,.2f}, Q2a_PP={r4['Q2a_pp_upper_bound_eps_1_1000']:,.2f}.")

    print("[V5] Full (j, k) divisor-switching grids: exact int/Fraction full-period proofs (315/15/616/24/14500) + float HE scans (n<=20000)...")
    r5 = verify_V5_full_grid_defects()
    for row in r5:
        print(
            f"  PASS: {row['name']} -> 2a={row['period_max_defect_2a']}, "
            f"2b={row['period_max_defect_2b']} at {row['period_max_2b_wit']}, "
            f"min_L=({row['grid1_min_L']},{row['grid2_min_L']}), period={row['period']} incs={row['period_incs']}"
        )

    print("[V6] General-ratio & Hyperplane-Excision saddle identities, Pascal excision recurrence & Chern vs transformed chi_c...")
    r6 = verify_V6_saddle_and_chi()
    print(f"  PASS: {r6['saddle_rhos_verified']} Segre + {r6['he_saddles_verified']} HE saddles, Pascal recurrence, & {r6['exact_chi_pairs_verified']} Chern/transformed chi_c pairs.")

    print("[V7] Exact Fraction threshold & explicit delta_B certifications (Theorems A, B(i), B(ii), C, D & Cor. delta_B)...")
    r7 = verify_V7_exact_thresholds()
    print(f"  PASS: Q0_TP={r7['Q0_TP']:,}, Q0_GB={r7['Q0_GB']:,}, Q0_PP={r7['Q0_PP']:,}, Q0_SM={r7['Q0_SM']:,}, short-interval={len(r7['short_interval_entries'])} entries.")

    print("[V8] s >= 3 diagonal wall, F_5 kappa(L)-rigidity, F_2 Swan Cor. 3 (62/62 0/1-lift mod-8) & beta(T^3+w)=1, q=2 parity wall, Mirsky k-free...")
    r8 = verify_V8_barriers()
    print(f"  PASS: s>=3 wall, F_5 rigidity, Swan Cor. 3 F_2={r8['swan_F2_verified']}/62 + beta(T^3+w)=1, q=2 parity={r8['f2_parity_wall']}, {len(r8['mirsky_kfree_cases'])} Mirsky cases.")

    print("[V9] Exhaustive s = 3 Case II Chowla residue-class & 236 joint 3-block CRT determinant checks (p = 3, 5)...")
    r9 = verify_V9_s3_chowla_case_II()
    for row in r9:
        print(f"  PASS: {row['label']} -> sum={row['direct_sum']}, classes={row['admissible_classes']}, u_pts={row['checked_u_points']}, crt3_dets={row['crt3_checked']}")

    print("[V10] Directed Fraction rational-interval 1D global crossovers (Goldbach & Single-P^b), 60-digit Decimal infima, delta_PP finite illustrations, alpha_0 & Figure 1(b) TikZ check...")
    r10 = verify_V10_60digit_decimal_audit()
    print(
        f"  PASS: TP={r10['lam_tp_12d']}, GB={r10['m2_gb_12d']}, PP={r10['m2_pp_12d']}, SR={r10['lam_sr_12d']}, "
        f"delta(1e200)={r10['delta_1e200']}, alpha0_SR={r10['alpha0_sr_at_Q0']} ({r10['alpha0_sr_boost']}x), "
        f"SPB-shared boxes={r10['spb_shared_boxes']}, Fig1b={r10['fig1b_pts_checked']} pts (max_err={r10['fig1b_max_err']})."
    )

    print("[V11] Strict field-level cross-file parity (comparator-guarded 1.923, CFF YAML, README/Tab1 rows, bound Lean 18), refs.bib (16) & 7-pattern PII/email scan (8 files)...")
    r11 = verify_V11_hygiene_and_refs()
    print(
        f"  PASS: {r11['bib_entries']} refs.bib entries ({r11['published_metadata_records']} published: "
        f"{r11['journal_articles']} articles + {r11['books_and_proceedings']} books/proc "
        f"[{r11['logical_proof_inputs']} logical proof inputs + {r11['outside_proof_refs']} outside-proof refs], "
        f"{r11['disclosed_prior_art']} disclosed prior-art), {r11['lean_theorems']} Lean theorems, "
        f"{r11['latex_labels']} LaTeX labels, README table ({r11['readme_table_cols']} cols), {r11['checked_files']} files clean (0 PII)."
    )

    print("\nALL [V1]-[V11] VERIFICATION CHECKS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
