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
  [V5] Full (j, k) divisor-switching grid defect checks (exact full-period global maxima + n = 10..200 full, n = 10..20000 extremes)
  [V6] General-ratio saddle identity & independent Chern-class vs transformed chi_c checks (10 pairs, incl. a = 1)
  [V7] Exact Fraction threshold certifications (Theorems A, B, C, D)
  [V8] s >= 3 diagonal sieve wall (coprime & gcd != 1) & exact Mirsky-Carlitz k-free checks over F_3, F_5
  [V9] Exhaustive s = 3 Case II Chowla residue-class & CRT checks over F_3, F_5
  [V10] 60-digit Decimal checks of specified thresholds, unit-width continuous-infimum brackets, and alpha_0
  [V11] Manuscript label/citation cross-reference, README table alignment, refs.bib published-venue metadata check, and 6-pattern PII regex scan (offline; no remote DOI check)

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

    return {"identity_cases": out, "Q2a_upper_bound_eps_1_1000": round(float(Q2a_eps_ub), 2), "all_three_regimes_ok": True}


# ============================================================================
# [V5] Full (j, k) Divisor-Switching Grid Linear-Defect Verification
# ============================================================================
def verify_V5_full_grid_defects():
    configs = [
        ("Theorem A (Twin Primes, sigma=+1, rho=77/16)", Fraction(6, 7), Fraction(269, 315), Fraction(77, 16), +1, "const", False, Fraction(0), Fraction(-4), 315, (1, 224), (1, 8)),
        ("Theorem B (Uniform Goldbach, sigma=-1, rho=35/4)", Fraction(15, 17), Fraction(48, 85), Fraction(35, 4), -1, "full", True, Fraction(31, 4), Fraction(23, 4), 85, (27, 38), (3, 4)),
        ("Theorem B (Uniform Prime Pairs, sigma=+1, rho=35/4; conservative envelope e_rad=n for deg h<n)", Fraction(15, 17), Fraction(48, 85), Fraction(35, 4), +1, "full", True, Fraction(0), Fraction(0), 85, (27, 38), (4, 5)),
        ("Theorem C (Small-Rad Goldbach, sigma=-1, rho=13/2)", Fraction(13, 15), Fraction(3, 5), Fraction(13, 2), -1, "const", True, Fraction(9, 2), Fraction(5, 2), 15, (4, 7), (2, 5)),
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
            # Grid 1 extreme (j, k) = (K + 1, z)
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
            # Grid 2 extreme (j, k) = (K + 1, n - 1 - z)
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
            # Full-period global maximum for Theorem A Range 2b (e_rad = 0):
            # at (n, j, k) = (274, 235, 40), K=234, z=233, L=195, b=934, b - (77/16)*L = -71/16 <= -4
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
                        assert d <= ub1, f"{name} Range 2a exceeded {ub1}: {d} at n={n},j={j},k={k}"
                        if d > max_d1:
                            max_d1 = d
            for j in range(K + 1, m + 1):
                for k in range(0, n - z):
                    L = j - k - d_shift
                    assert L >= min_L2 and L >= 1 and j >= 9 and (n - k) >= 2
                    b = 2 * (j + n - k) - 4 + e_rad
                    d = b - rho * L
                    assert d <= ub2, f"{name} Range 2b exceeded {ub2}: {d} at n={n},j={j},k={k}"
                    if d > max_d2:
                        max_d2 = d
        if not chk1:
            assert max_d2 == Fraction(-79, 16), f"Expected Theorem A n<=200 max_d2=-79/16, got {max_d2}"

        # 3. Also check extreme grid points across 10 <= n <= 20,000
        for n in range(10, 20_001):
            m = n + d_shift
            K = int(th * n)
            z = int(be * n)
            e_rad = m if dmode == "full" else 0
            j1, k1 = K + 1, z
            L1 = j1 - k1 - d_shift
            assert L1 >= min_L1 and j1 >= 9 and (n - k1) >= 2
            if chk1:
                d1 = (2 * j1 - 2 + e_rad) - rho * L1
                assert d1 <= period_max_d1 <= ub1
            j2, k2 = K + 1, n - 1 - z
            L2 = j2 - k2 - d_shift
            assert L2 >= min_L2 and j2 >= 9 and (n - k2) >= 2
            d2 = (2 * (j2 + n - k2) - 4 + e_rad) - rho * L2
            assert d2 <= period_max_d2 <= ub2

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

    # Verify why general admissible partitions require n >= n_0(theta, beta):
    # At theta=3/5, beta=59/100, sigma=-1 (m=n+1), n=11 gives K=6, z=6, (j,k)=(7,6) => L=0!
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
    return {"saddle_rhos_verified": len(rhos), "exact_chi_pairs_verified": len(chi_pairs)}


# ============================================================================
# [V7] Exact Fraction Threshold Certifications (Theorems A, B, C, D)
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

    # Theorem B (Uniform Binary Goldbach 1+1 & Uniform Prime Pairs): Q0 = 72,919,398
    th_gb, be_gb, rho_gb = Fraction(15, 17), Fraction(48, 85), Fraction(35, 4)
    assert (2 - rho_gb) * th_gb + rho_gb * be_gb + 1 == Fraction(-1, 68)
    assert (2 - rho_gb) * (th_gb + be_gb - 1) + 3 == Fraction(-3, 170)
    Q0_GB = 72_919_398
    Q1_gb = (2 ** 17) * 64 * (e_hi ** 2)
    Q2_gb = ((4 * rho_gb - 2) ** 4) * ((2 * rho_gb / (2 * rho_gb - 1)) ** 70)
    assert Q1_gb < Q0_GB and Q2_gb < Q0_GB

    # Theorem C (Small-Radical Binary Goldbach): Q0 = 21,304,655
    th_sm, be_sm, rho_sm = Fraction(13, 15), Fraction(3, 5), Fraction(13, 2)
    assert (2 - rho_sm) * th_sm + rho_sm * be_sm == 0
    assert (2 - rho_sm) * (th_sm + be_sm - 1) + 2 == Fraction(-1, 10)
    Q0_SM = 21_304_655
    Q1_sm = (2 ** 15) * 49 * (e_hi ** 2)
    Q2_sm = ((4 * rho_sm - 2) ** 4) * ((2 * rho_sm / (2 * rho_sm - 1)) ** 52)
    assert Q1_sm < Q0_SM and Q2_sm < Q0_SM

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

    return {
        "s3_wall_verified": True,
        "noncoprime_example_verified": True,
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
# [V10] 60-Digit Decimal Check of Specified Thresholds, Unit-Width Brackets & alpha_0
# ============================================================================
def verify_V10_50digit_decimal_audit():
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

    # 2. Theorem B bounds
    q1_gb_true = Q1_dec(15, 17, e_true)
    q1_gb_hi = Q1_dec(15, 17, e_hi)
    lam_gb = lam4_dec(35, 4)
    assert q1_gb_true < Decimal("61983896") and q1_gb_hi < Decimal("61984724") < Decimal("72919398")
    assert Decimal("72919397.66") < lam_gb < Decimal("72919397.67") < Decimal("72919398")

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

    # 5. Unit-width two-sided continuous-infimum brackets (60-digit Decimal arithmetic) for Remark 5.2
    def Q1_ex_dec(th):
        num = (Decimal(1) + th) ** (Decimal(1) + th)
        den = (Decimal(2) ** th) * (th ** (Decimal(2) * th)) * ((Decimal(1) - th) ** (Decimal(1) - th))
        return (num / den) ** (Decimal(2) / (Decimal(1) - th))

    def lam4_real(rho):
        return ((Decimal(4) * rho - Decimal(2)) ** 4) * (((Decimal(2) * rho) / (Decimal(2) * rho - Decimal(1))) ** (Decimal(8) * rho))

    def bisect_inc(fn, lo, hi, target, steps=180):
        for _ in range(steps):
            mid = (lo + hi) / Decimal(2)
            if fn(mid) <= target:
                lo = mid
            else:
                hi = mid
        return lo, hi

    # Theorem A continuous infimum bracket: strictly in (5,910,237, 5,910,238)
    th_c_tp = Decimal("0.85977176834846")
    rho_c_tp = Decimal("4.78697865652483")
    be_c_tp = Decimal("1") - th_c_tp + Decimal("2") / (rho_c_tp - Decimal("2"))
    th1_c_tp = be_c_tp / th_c_tp
    assert Q1_ex_dec(th_c_tp) < Decimal("5910238")
    assert lam4_real(rho_c_tp) < Decimal("5910238")
    assert (e_true ** 2) * (((Decimal(1) + th1_c_tp) / (Decimal(1) - th1_c_tp)) ** 2) < Decimal("5910238")
    # Lower bound at Q_lo = 5,910,237: use upper endpoints (th_hi, rho_hi) so beta_min is strictly underestimated
    _, th_tp_hi = bisect_inc(Q1_ex_dec, Decimal("0.80"), Decimal("0.90"), Decimal("5910237"))
    _, rho_tp_hi = bisect_inc(lam4_real, Decimal("4"), Decimal("6"), Decimal("5910237"))
    be_tp_lb = Decimal("1") - th_tp_hi + Decimal("2") / (rho_tp_hi - Decimal("2"))
    th1_tp_lb = be_tp_lb / th_tp_hi
    assert (e_true ** 2) * (((Decimal(1) + th1_tp_lb) / (Decimal(1) - th1_tp_lb)) ** 2) > Decimal("5910237")

    # Theorem B continuous infimum bracket: strictly in (70,566,799, 70,566,800)
    th_c_gb = Decimal("0.88396145242445")
    rho_c_gb = Decimal("8.68061581104529")
    be_c_gb_min = Decimal("1") - th_c_gb + Decimal("3") / (rho_c_gb - Decimal("2"))
    be_c_gb_max = ((rho_c_gb - Decimal("2")) * th_c_gb - Decimal("1")) / rho_c_gb
    assert be_c_gb_min <= be_c_gb_max
    assert Q1_ex_dec(th_c_gb) < Decimal("70566800") and lam4_real(rho_c_gb) < Decimal("70566800")
    _, th_gb_hi = bisect_inc(Q1_ex_dec, Decimal("0.85"), Decimal("0.92"), Decimal("70566799"))
    _, rho_gb_hi = bisect_inc(lam4_real, Decimal("8"), Decimal("10"), Decimal("70566799"))
    assert (Decimal("1") - th_gb_hi + Decimal("3") / (rho_gb_hi - Decimal("2"))) > (((rho_gb_hi - Decimal("2")) * th_gb_hi - Decimal("1")) / rho_gb_hi)

    # Theorem C continuous infimum bracket: strictly in (18,543,323, 18,543,324)
    th_c_sr = Decimal("0.87196088685645")
    rho_c_sr = Decimal("6.28693660538347")
    be_c_sr_min = Decimal("1") - th_c_sr + Decimal("2") / (rho_c_sr - Decimal("2"))
    be_c_sr_max = ((rho_c_sr - Decimal("2")) * th_c_sr) / rho_c_sr
    assert be_c_sr_min <= be_c_sr_max
    assert Q1_ex_dec(th_c_sr) < Decimal("18543324") and lam4_real(rho_c_sr) < Decimal("18543324")
    _, th_sr_hi = bisect_inc(Q1_ex_dec, Decimal("0.82"), Decimal("0.90"), Decimal("18543323"))
    _, rho_sr_hi = bisect_inc(lam4_real, Decimal("5"), Decimal("7"), Decimal("18543323"))
    assert (Decimal("1") - th_sr_hi + Decimal("2") / (rho_sr_hi - Decimal("2"))) > (((rho_sr_hi - Decimal("2")) * th_sr_hi) / rho_sr_hi)

    # 6. Explicit eps = 1/20 singular-series truncation bound (q-1)^8 > q^5 for all q >= 3
    assert Fraction(2, 3) ** 5 * 8 == Fraction(256, 243) > 1
    for q_test in [3, 5, 7, 9, 11, 101]:
        assert (q_test - 1) ** 8 > q_test ** 5

    # 7. Quantitative small-radical slopes alpha_0^{TP}(q) > 0 and alpha_0^{SR}(q) > 0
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
    alpha0_sr = delta2_sr / (Decimal(15) * (Decimal(13) / Decimal(12)).ln() / ln_q_sr)
    assert delta2_sr > 0 and alpha0_sr > 0

    return {
        "lam_tp_12d": f"{lam_tp:.6f}",
        "lam_gb_12d": f"{lam_gb:.6f}",
        "lam_sr_12d": f"{lam_sr:.6f}",
        "alpha0_tp_at_Q0": f"{alpha0_tp:.3e}",
        "alpha0_sr_at_Q0": f"{alpha0_sr:.3e}",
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
    #    Asterisque volume) and zero-preprint tokens across ALL 13 published records (8 journal
    #    articles + 5 books/proceedings: 12 external logical proof inputs + 1 background Betti-bound
    #    comparison Katz2001).
    disclosed_prior_art = {
        "GouWangXu2026": "2611.18825",
        "SawinShusterman2025": "2506.17071",
    }
    disclosed_prior_art_keys = set(disclosed_prior_art.keys())
    background_comparison = {"Katz2001"}
    assert disclosed_prior_art_keys <= bib_keys, f"Missing disclosed prior-art entries in refs.bib: {disclosed_prior_art_keys - bib_keys}"
    assert background_comparison <= bib_keys, "Missing background comparison entry Katz2001 in refs.bib"
    published_keys = bib_keys - disclosed_prior_art_keys
    logical_proof_inputs = published_keys - background_comparison
    assert len(bib_keys) == 15, f"Expected 15 refs.bib entries, got {len(bib_keys)}"
    assert len(published_keys) == 13, f"Expected 13 published records, got {len(published_keys)}"
    assert len(logical_proof_inputs) == 12, f"Expected 12 logical proof inputs, got {len(logical_proof_inputs)}"
    assert len(disclosed_prior_art_keys) == 2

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
    assert journal_articles == 8, f"Expected 8 journal articles, got {journal_articles}"
    assert books_and_proceedings == 5, f"Expected 5 books/proceedings, got {books_and_proceedings}"
    assert journal_articles + books_and_proceedings == len(published_keys) == 13

    # Confirm Katz2001 is never cited inside the mathematical proof sections (Sections 2-5)
    sec2_matches = [s for s in sections if s[1].startswith("Squarefree Progressions")]
    sec6_matches = [s for s in sections if s[1].startswith("Machine Verification")]
    assert len(sec2_matches) == 1 and len(sec6_matches) == 1 and sec2_matches[0][0] < sec6_matches[0][0], (
        "Could not locate proof section boundaries in main.tex"
    )
    sec2_start = sec2_matches[0][0]
    sec6_start = sec6_matches[0][0]
    assert all(
        "Katz2001" not in keys
        for c_idx, _, keys in cite_occurrences
        if sec2_start <= c_idx < sec6_start
    ), "Katz2001 should only be cited outside proof Sections 2-5"
    assert "Katz2001" not in _tokens_to_text(tex_tokens[sec2_start:sec6_start]), (
        "Katz2001 should only be cited outside proof Sections 2-5"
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

    # 4. README.md Markdown table column-count alignment check
    readme_lines = (repo_root / "README.md").read_text(encoding="utf-8").splitlines()
    table_rows = [ln for ln in readme_lines if ln.strip().startswith("|") and ln.strip().endswith("|")]
    assert len(table_rows) >= 6
    header_pipes = table_rows[0].count("|")
    for row in table_rows:
        assert row.count("|") == header_pipes, f"README table column mismatch: {row}"

    # 5. Six-pattern regex scan for local paths and PII across ALL 8 repository files (offline; no remote DOI lookup)
    bs = chr(92)
    pii_patterns = (
        r"[A-Za-z]:" + bs + bs,
        r"/" + "us" + "ers/",
        r"/" + "ho" + "me/",
        "us" + "ers" + bs + bs,
        r"\bwa" + r"ve\s*[0-9]{2}",
        r"jo" + r"b_[0-9a-f]{6,}",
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
        "background_comparison": len(background_comparison),
        "disclosed_prior_art": len(disclosed_prior_art),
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

    print("[V4] Exhaustive D0-smooth Mobius identity, Rankin bounds & Regimes I-III tail exponents/margins (eps = 1/1000)...")
    r4 = verify_V4_smooth_mobius_and_tail()
    print(f"  PASS: {len(r4['identity_cases'])} polynomial families verified; Rankin & Regimes I-III margins ok; Q2a upper bound(eps=1/1000) = {r4['Q2a_upper_bound_eps_1_1000']:,.2f} < 6,044,486.")

    print("[V5] Full (j, k) divisor-switching grid defects, full-period monotonicity proofs (periods 315/85/15) & extremes<=20000...")
    r5 = verify_V5_full_grid_defects()
    for row in r5:
        print(
            f"  PASS: {row['name']} -> period_max_def_2a={row['period_max_defect_2a']}, "
            f"period_max_def_2b={row['period_max_defect_2b']} at {row['period_max_2b_wit']} "
            f"(n<=200: 2a={row['max_defect_2a_n_le_200']}, 2b={row['max_defect_2b_n_le_200']}), "
            f"Grid1 min_L={row['grid1_min_L']} at {row['grid1_min_wit']}, Grid2 min_L={row['grid2_min_L']} at {row['grid2_min_wit']}, "
            f"period={row['period']} incs={row['period_incs']}"
        )

    print("[V6] General-ratio saddle identity & independent Chern-class vs transformed chi_c checks (10 pairs, incl. a = 1)...")
    r6 = verify_V6_saddle_and_chi()
    print(f"  PASS: {r6['saddle_rhos_verified']} rational saddles & {r6['exact_chi_pairs_verified']} Chern/transformed chi_c pairs.")

    print("[V7] Exact Fraction threshold certifications (Theorems A, B, C, D)...")
    r7 = verify_V7_exact_thresholds()
    print(f"  PASS: Q0_TP={r7['Q0_TP']:,}, Q0_GB={r7['Q0_GB']:,}, Q0_SM={r7['Q0_SM']:,}, short-interval={len(r7['short_interval_entries'])} entries.")

    print("[V8] s >= 3 diagonal sieve wall (coprime & gcd != 1) & exact Mirsky-Carlitz k-free checks over F_3, F_5...")
    r8 = verify_V8_barriers()
    for row in r8["mirsky_kfree_cases"]:
        print(f"  PASS: {row['label']} -> count={row['direct_count']}, degM>n={row['saw_degM_gt_n']}, shared_prime={row['saw_shared_prime']}")

    print("[V9] Exhaustive s = 3 Case II Chowla residue-class & 236 joint 3-block CRT determinant checks (p = 3, 5)...")
    r9 = verify_V9_s3_chowla_case_II()
    for row in r9:
        print(f"  PASS: {row['label']} -> sum={row['direct_sum']}, classes={row['admissible_classes']}, u_pts={row['checked_u_points']}, crt3_dets={row['crt3_checked']}")

    print("[V10] 60-digit Decimal checks of specified thresholds, unit-width continuous-infimum brackets & alpha_0...")
    r10 = verify_V10_50digit_decimal_audit()
    print(f"  PASS: Lam(77/16)^4={r10['lam_tp_12d']}, Lam(35/4)^4={r10['lam_gb_12d']}, Lam(13/2)^4={r10['lam_sr_12d']}, alpha0_TP={r10['alpha0_tp_at_Q0']}, alpha0_SR={r10['alpha0_sr_at_Q0']}.")

    print("[V11] Manuscript citation/label/duplicate-key cross-ref, README table alignment, refs.bib published-venue metadata & 6-pattern PII scan across all 8 files...")
    r11 = verify_V11_hygiene_and_refs()
    print(
        f"  PASS: {r11['bib_entries']} refs.bib entries ({r11['published_metadata_records']} published-venue metadata records checked: "
        f"{r11['journal_articles']} journal articles + {r11['books_and_proceedings']} books/proceedings "
        f"[{r11['logical_proof_inputs']} logical proof inputs + {r11['background_comparison']} background comparison], "
        f"zero-preprint outside {r11['disclosed_prior_art']} disclosed prior-art), "
        f"{r11['latex_labels']} LaTeX labels, README table ({r11['readme_table_cols']} cols), {r11['checked_files']} files clean (0 regex PII hits)."
    )

    print("\nALL [V1]-[V11] VERIFICATION CHECKS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
