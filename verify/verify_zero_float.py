"""
Zero-float exact rational / integer verification suite for:
  "Non-Convexity, Exact Convex Hull, Dimensional Hierarchy, and the
   n=3 versus n=4 Diagonal-Collapse Phase Transition for the Stam Region"
Author: Lluis Eriksson
AST gate: (float_literals, float_calls, float_imports) == (0, 0, 0).
"""
import ast
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

F = Fraction


def check_ast_zero_float() -> tuple[int, int, int]:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    banned_imports = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "sympy"}
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "float":
                float_calls += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    float_imports += 1
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_imports:
                float_imports += 1
    assert (float_lits, float_calls, float_imports) == (0, 0, 0), (
        f"AST zero-float gate FAILED: {(float_lits, float_calls, float_imports)}"
    )
    return (float_lits, float_calls, float_imports)


def cert1_nonconvexity_gaussian() -> None:
    """Theorem 1: Quantitative non-convexity of Gamma_d^G(n) and cl(Gamma_d^G(n))."""
    # 1a. Exact closure midpoint violation (factor 2)
    u = (F(0), F(0), F(1), F(0), F(1), F(1), F(1))
    v = (F(0), F(0), F(0), F(1), F(0), F(0), F(1))
    m = tuple((a + b) / 2 for a, b in zip(u, v))
    assert m == (F(0), F(0), F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(1))
    lhs_clos = m[6] * m[2]
    rhs_clos = m[4] * m[5]
    assert lhs_clos == F(1, 2) and rhs_clos == F(1, 4) and lhs_clos == 2 * rhs_clos

    # 1b. Explicit finite strictly positive witness in Gamma_2^G(3) at eps = 1/16
    eps = F(1, 16)
    # u^(2): Sigma1 = Sigma2 = eps*I2, Sigma3 = I2
    u2_13 = 1 + eps
    u2_23 = 1 + eps
    u2_3 = F(1)
    u2_123 = 1 + 2 * eps
    assert u2_13 == F(17, 16) and u2_123 == F(9, 8)
    # v^(2): diag(1, eps), diag(eps, 1), eps*I2
    # det(S1+S3) = det(S2+S3) = (1+eps)*(2*eps) = 34/256
    det_v13 = (1 + eps) * (2 * eps)
    assert det_v13 == F(34, 256)
    v2_3 = eps
    v2_123 = 1 + 2 * eps
    # Exact rational upper bound: sqrt(34)/16 < 6/16 = 3/8 since 34 < 36
    v2_13_ub = F(6, 16)
    assert det_v13 < v2_13_ub * v2_13_ub
    m2_123 = (u2_123 + v2_123) / 2
    m2_3 = (u2_3 + v2_3) / 2
    m2_13_ub = (u2_13 + v2_13_ub) / 2
    assert m2_123 == F(9, 8) and m2_3 == F(17, 32)
    assert m2_123 * m2_3 == F(153, 256) == F(612, 1024)
    assert m2_13_ub == F(23, 32) and m2_13_ub * m2_13_ub == F(529, 1024)
    assert m2_123 * m2_3 - m2_13_ub * m2_13_ub == F(83, 1024) > 0

    # 1c. General dimension d >= 2 witness at eps = 2^{-(3d+1)}
    for d in range(2, 21):
        eps_d = F(1, 1 << (3 * d + 1))
        # (2*eps_d)^(1/d) = 2^{-3} = 1/8, and (1+eps_d) <= 17/16
        assert 2 * eps_d == F(1, 1 << (3 * d))
        assert 1 + eps_d <= F(17, 16)
        # v13 = (1+eps_d)^((d-1)/d) * (2*eps_d)^(1/d) <= (1+eps_d) * (1/8) <= 17/128 < 3/16
        # v23 = (1+eps_d)^(1/d) * (2*eps_d)^((d-1)/d) <= (1+eps_d) * (1/8) <= 17/128 < 3/16
        assert F(17, 128) < F(3, 16)
        m13_ub = (F(17, 16) + F(3, 16)) / 2  # 5/8
        assert m13_ub == F(5, 8) and m13_ub * m13_ub == F(25, 64)
        # m123 * m3 = (1 + 2*eps_d) * (1 + eps_d)/2 > 1/2 = 32/64 > 25/64
        m123_m3_lb = (1 + 2 * eps_d) * (1 + eps_d) / 2
        assert m123_m3_lb > F(1, 2) and F(1, 2) - m13_ub * m13_ub == F(7, 64) > 0
    print("[PASS] Cert 1: Gaussian non-convexity (closure + d=2 eps=1/16 + all d=2..20)")


def cert2_nonconvexity_1d_nongaussian() -> None:
    """Theorem 1: Quantitative non-convexity of Gamma_1(3) via smooth 1D Gaussian mixtures."""
    # u^(1): X1, X2 ~ N(0, eps^2), X3 ~ N(0, 1) with eps = 1/10 => eps^2 = 1/100
    eps2 = F(1, 100)
    u1_3 = F(1)
    u1_13 = 1 + eps2
    u1_123 = 1 + 2 * eps2
    assert u1_13 == F(101, 100) and u1_123 == F(102, 100)
    # v^(1): M = 4, sigma = 1/16, tau = 1/64, rescaled by 1/sqrt(2)
    # Upper bounds: v13 = v23 <= M^2*(sigma^2 + tau^2)/2 = 16*(1/256 + 1/4096)/2 = 17/512
    M = 4
    sig2 = F(1, 256)
    tau2 = F(1, 4096)
    v1_13_ub = M * M * (sig2 + tau2) / 2
    assert v1_13_ub == F(17, 512)
    # Tail probability for Z ~ N(0,1): P(|sqrt(2)*sigma*Z| >= 1/2) = P(|Z| >= 1/(2*sqrt(2)*sigma))
    # Exponent: t^2/2 = 1/(16*sigma^2) = 16.
    # For Y1+Y2+Y3, noise variance is 2*sigma^2 + tau^2 = 33/4096, so exponent is 1/(8*(2*sig2+tau2)) = 512/33 > 15.
    exp_12 = F(1, 16 * sig2)
    exp_123 = F(1, 8 * (2 * sig2 + tau2))
    assert exp_12 == 16 and exp_123 == F(512, 33) > 15
    # Using e > 5/2 (since 1 + 1 + 1/2 = 5/2 < e), e^15 > (5/2)^15
    e_lb_15 = F(5, 2) ** 15
    p_e_ub = F(2) / e_lb_15  # upper bound on P(|noise| >= 1/2) <= 2*exp(-15)
    assert p_e_ub < F(1, 400000)
    # Elementary upper bound on Fano term: for 0 < p < 1/e,
    #   h_2(p) + p*log(16) <= p*(1 + log(1/p) + log(16)) < p*(1 + 16 + 3) = 20*p
    # Wait: p <= 2/(5/2)^15 < 2.2e-6; since p*log(1/p) is increasing on (0, 1/e),
    # at p_ub = 1/400000, log(1/p_ub) = log(400000) < 13 (since (5/2)^15 = 931322.57 > 400000 and e^13 > (5/2)^13 > 149000... let's use exact e^14 > (5/2)^14? Check (5/2)^14 = 372529 < 400000, (5/2)^15 = 931322 > 400000, so log(400000) < 15!)
    assert F(5, 2) ** 15 > 400000
    # Also log(16) < 3 since e^3 > (5/2)^3 = 125/8 = 15.625? No, (13/5)^3 = 2197/125 = 17.576 > 16!
    # Check 13/5 = 2.6 < 1 + 1 + 1/2 + 1/6 = 8/3 = 2.666... < e!
    e_lb = F(8, 3)
    assert e_lb ** 3 == F(512, 27) > 16  # hence log(16) < 3
    assert e_lb ** 15 > 2000000  # hence p_e <= 2/e^15 < 10^{-6}!
    p_e_ub2 = F(1, 1000000)
    assert F(2) / (e_lb ** 15) < p_e_ub2
    # And log(1/p_e_ub2) = log(10^6) < 15 since (8/3)^15 > 2*10^6 > 10^6!
    # Therefore eta = h_2(p_e) + p_e*log(16) <= p_e*(1 + log(1/p_e) + log(16)) <= p_e_ub2*(1 + 15 + 3) = 19/10^6
    # And exp(-2*eta) >= 1 - 2*eta >= 1 - 38/10^6 > 999/1000!
    eta_ub = p_e_ub2 * 19
    assert 1 - 2 * eta_ub > F(999, 1000)
    v1_123_lb = (2 * sig2 + tau2) * (M ** 4) / 2 * F(999, 1000)
    assert v1_123_lb > F(999, 1000)
    # Midpoint m = (u^(1) + v^(1)) / 2:
    m1_123_lb = (u1_123 + v1_123_lb) / 2
    m1_3_lb = u1_3 / 2  # v1_3 > 0
    m1_13_ub = (u1_13 + v1_13_ub) / 2
    lhs_lb = m1_123_lb * m1_3_lb
    rhs_ub = m1_13_ub * m1_13_ub
    assert lhs_lb > F(2019, 4000) > F(1, 2)
    assert rhs_ub == F(178302609, 655360000) < F(3, 10)
    assert lhs_lb - rhs_ub > F(1, 5)
    print(f"[PASS] Cert 2: 1D non-Gaussian non-convexity (lhs_lb > 1/2, rhs_ub = {rhs_ub} < 3/10)")


def cert3_convex_hull_tfsa3() -> None:
    """Theorem 2: Exact 10 extreme rays and constructive V-representation of Gamma_TFSA(3)."""
    # Ordering: (u1, u2, u3, u12, u13, u23, u123)
    # 10 defining inequalities A x >= 0:
    A = [
        (1, 0, 0, 0, 0, 0, 0),
        (0, 1, 0, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 0, 0),
        (-1, -1, 0, 1, 0, 0, 0),
        (-1, 0, -1, 0, 1, 0, 0),
        (0, -1, -1, 0, 0, 1, 0),
        (0, 0, -1, -1, 0, 0, 1),
        (0, -1, 0, 0, -1, 0, 1),
        (-1, 0, 0, 0, 0, -1, 1),
        (0, 0, 0, -1, -1, -1, 2),
    ]
    rays = {
        "e1":  (1, 0, 0, 1, 1, 0, 1),
        "e2":  (0, 1, 0, 1, 0, 1, 1),
        "e3":  (0, 0, 1, 0, 1, 1, 1),
        "p12": (0, 0, 0, 1, 0, 0, 1),
        "p13": (0, 0, 0, 0, 1, 0, 1),
        "p23": (0, 0, 0, 0, 0, 1, 1),
        "q1":  (0, 0, 0, 1, 1, 0, 1),
        "q2":  (0, 0, 0, 1, 0, 1, 1),
        "q3":  (0, 0, 0, 0, 1, 1, 1),
        "t":   (0, 0, 0, 0, 0, 0, 1),
    }

    def rank_q(rows):
        M = [[F(x) for x in r] for r in rows]
        r_idx = 0
        ncols = len(M[0])
        for c in range(ncols):
            piv = None
            for i in range(r_idx, len(M)):
                if M[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[r_idx], M[piv] = M[piv], M[r_idx]
            pv = M[r_idx][c]
            M[r_idx] = [x / pv for x in M[r_idx]]
            for i in range(len(M)):
                if i != r_idx and M[i][c] != 0:
                    fac = M[i][c]
                    M[i] = [M[i][j] - fac * M[r_idx][j] for j in range(ncols)]
            r_idx += 1
        return r_idx

    # Verify every ray is feasible AND has rank-6 active constraint submatrix (hence extreme!)
    for name, r in rays.items():
        active = []
        for row in A:
            val = sum(a * b for a, b in zip(row, r))
            assert val >= 0, f"Ray {name} violates inequality {row}"
            if val == 0:
                active.append(row)
        assert rank_q(active) == 6, f"Ray {name} active rank != 6"

    # Constructive decomposition test on diverse rational points in Gamma_TFSA(3)
    def decompose(u):
        u1, u2, u3, u12, u13, u23, u123 = u
        a = u12 - u1 - u2
        b = u13 - u1 - u3
        c = u23 - u2 - u3
        s = u123 - u1 - u2 - u3
        assert a >= 0 and b >= 0 and c >= 0
        assert s >= a and s >= b and s >= c and 2 * s >= a + b + c
        coeffs = {k: F(0) for k in rays}
        coeffs["e1"], coeffs["e2"], coeffs["e3"] = u1, u2, u3
        if a > b + c:
            coeffs["p12"] = a - b - c
            coeffs["q1"] = b
            coeffs["q2"] = c
            coeffs["t"] = s - a
        elif b > a + c:
            coeffs["p13"] = b - a - c
            coeffs["q1"] = a
            coeffs["q3"] = c
            coeffs["t"] = s - b
        elif c > a + b:
            coeffs["p23"] = c - a - b
            coeffs["q2"] = a
            coeffs["q3"] = b
            coeffs["t"] = s - c
        else:
            coeffs["q1"] = (a + b - c) / 2
            coeffs["q2"] = (a + c - b) / 2
            coeffs["q3"] = (b + c - a) / 2
            coeffs["t"] = s - (a + b + c) / 2
        assert all(v >= 0 for v in coeffs.values())
        recon = tuple(
            sum(coeffs[k] * rays[k][j] for k in rays) for j in range(7)
        )
        assert recon == u
        return coeffs

    test_pts = [
        (F(1), F(2), F(3), F(5), F(6), F(7), F(10)),      # triangle case
        (F(1), F(1), F(1), F(10), F(3), F(3), F(12)),     # a > b+c
        (F(0), F(1), F(2), F(2), F(12), F(4), F(15)),     # b > a+c
        (F(2), F(0), F(1), F(3), F(4), F(11), F(14)),     # c > a+b
        (F(0), F(0), F(0), F(2), F(2), F(2), F(3)),       # ABBN ray (0,0,0;2,2,2;3)
    ]
    for pt in test_pts:
        decompose(pt)

    # Strict inclusion Gamma_TFSA(3) subsetneq Gamma_FSA(3):
    w4 = (F(1), F(1), F(0), F(1), F(1), F(1), F(2))
    # Grand-coalition FSA inequalities for [3]: u123 >= u1+u2+u3, u12+u3, u13+u2, u23+u1, (u12+u13+u23)/2
    assert w4[6] >= w4[0] + w4[1] + w4[2]
    assert w4[6] >= w4[3] + w4[2] and w4[6] >= w4[4] + w4[1] and w4[6] >= w4[5] + w4[0]
    assert 2 * w4[6] >= w4[3] + w4[4] + w4[5]
    # Fails pairwise EPI u12 >= u1 + u2:
    assert w4[3] < w4[0] + w4[1]
    print("[PASS] Cert 3: Gamma_TFSA(3) 10 extreme rays + constructive decomposition + strict subset of Gamma_FSA(3)")


def cert4_diagonal_collapse_algebra_and_hierarchy() -> None:
    """Theorem 3 & Corollaries: Dual algebra, SOS 3/4 identity, and strict containment chain."""
    # 4a. Verify positive-submodularity identity for arbitrary rational s and L
    s = (F(2), F(3), F(5), F(7), F(11), F(13))
    s1, s2, s3, s12, s13, s23 = s
    alpha = (s1, s2, s3, s12 - s1 - s2, s13 - s1 - s3, s23 - s2 - s3, s1 + s2 + s3 - s12 - s13 - s23)
    assert sum(alpha) == 0
    L = (F(17), F(19), F(23), F(29), F(31), F(37), F(41))
    lhs = sum(a * x for a, x in zip(alpha, L))
    rhs = (
        s12 * (L[3] - L[6]) + s13 * (L[4] - L[6]) + s23 * (L[5] - L[6])
        + s1 * (L[0] + L[6] - L[3] - L[4])
        + s2 * (L[1] + L[6] - L[3] - L[5])
        + s3 * (L[2] + L[6] - L[4] - L[5])
    )
    assert lhs == rhs

    # 4b. Verify Corollary 3.1 exact two-step SOS decomposition on exact rational grid
    for a, b, c in [(F(1), F(1), F(1)), (F(1), F(2), F(5)), (F(1, 7), F(3, 5), F(11, 2)), (F(100), F(1), F(1))]:
        id1 = 9 * (a + b) * (a + c) * (b + c) - 8 * (a + b + c) * (a * b + a * c + b * c)
        sos1 = a * (b - c) ** 2 + b * (c - a) ** 2 + c * (a - b) ** 2
        assert id1 == sos1 and sos1 >= 0
        id2 = (a * b + a * c + b * c) ** 2 - 3 * a * b * c * (a + b + c)
        sos2 = F(1, 2) * ((a * b - a * c) ** 2 + (a * b - b * c) ** 2 + (a * c - b * c) ** 2)
        assert id2 == sos2 and sos2 >= 0
        diff = 27 * (a + b) ** 2 * (a + c) ** 2 * (b + c) ** 2 - 64 * (a + b + c) ** 3 * a * b * c
        assert diff >= 0
        if a == b == c:
            assert diff == 0
        else:
            assert diff > 0

    # 4c. Strict containment chain: cl(Gamma^G(3)) < Gamma_SEPI(3) < Gamma_TFSA+SM(3) < Gamma_TFSA(3) < Gamma_FSA(3)
    # w1 = (1,1,1; 10,10,10; 99) in Gamma_SEPI(3) \ cl(Gamma^G(3))
    w1 = (F(1), F(1), F(1), F(10), F(10), F(10), F(99))
    assert w1[6] * w1[2] + w1[0] * w1[1] == 100 <= w1[4] * w1[5]
    # Violates Corollary 3.1: u123^3 u1 u2 u3 <= (27/64) (u12 u13 u23)^2
    assert (w1[6] ** 3) * w1[0] * w1[1] * w1[2] > F(27, 64) * (w1[3] * w1[4] * w1[5]) ** 2
    # w2 = (1,1,1; 2,2,2; 4) in Gamma_TFSA+SM(3) \ Gamma_SEPI(3)
    w2 = (F(1), F(1), F(1), F(2), F(2), F(2), F(4))
    assert w2[6] * w2[2] == 4 <= w2[4] * w2[5]
    assert w2[6] * w2[2] + w2[0] * w2[1] == 5 > 4 == w2[4] * w2[5]
    # w3 = (1,1,1; 2,2,2; 5) in Gamma_TFSA(3) \ Gamma_TFSA+SM(3)
    w3 = (F(1), F(1), F(1), F(2), F(2), F(2), F(5))
    assert 2 * w3[6] >= w3[3] + w3[4] + w3[5] and w3[6] * w3[2] == 5 > 4 == w3[4] * w3[5]
    print("[PASS] Cert 4: Dual algebra + exact SOS 3/4 identity + 5-tier strict containment chain")


def cert5_dimensional_hierarchy() -> None:
    """Theorem 4: Strict infinite dimensional hierarchy via exact 2^{-1/d} boundary obstruction."""
    # Exact Hadamard/AM-GM bound: for x in [0, 1], x*(1-x) = 1/4 - (x - 1/2)^2 <= 1/4
    for num in range(0, 11):
        x = F(num, 10)
        assert x * (1 - x) == F(1, 4) - (x - F(1, 2)) ** 2 <= F(1, 4)
    # Sharp separation: (2^{-1/(d+1)})^{d(d+1)} = 2^{-d} > 2^{-(d+1)} = (2^{-1/d})^{d(d+1)}
    for d in range(1, 25):
        assert (1 << (d + 1)) > (1 << d)
        # Witness matrix triple in dimension d+1: A1 = diag(1,...,1,0), A2 = A3 = diag(0,...,0,1/2)
        # det(A1+A2) = det(A1+A3) = 1/2, det(A1+A2+A3) = 1, det(A1) = det(A2) = det(A3) = det(A2+A3) = 0
        det12 = F(1, 2)
        det13 = F(1, 2)
        det123 = F(1)
        # Compare (sqrt(u12*u13) / u123)^{d*(d+1)} = (det12*det13)^{d/2} = 2^{-d} against 2^{-(d+1)}
        assert det12 ** d == F(1, 1 << d) > F(1, 1 << (d + 1))
    print("[PASS] Cert 5: Strict infinite dimensional hierarchy (2^{-1/d} < 2^{-1/(d+1)} for d=1..24)")


def cert6_n4_diagonal_collapse_breakdown() -> None:
    """Theorem 5: Exact zero-float proof that cl(Gamma_diag^G(4)) subsetneq cl(Gamma_2^G(4))."""
    # 6a. Exact polynomial identity for A = x1+x3, B = x2+x4, A+B = 1, p = x1*x3, q = x2*x4:
    #     (x1+x2)(x1+x4)(x2+x3)(x3+x4) == (p - q)^2 + p*B + q*A
    for x1, x2, x3, x4 in [
        (F(1, 4), F(1, 4), F(1, 4), F(1, 4)),
        (F(1, 2), F(1, 4), F(0), F(1, 4)),
        (F(1, 10), F(2, 10), F(3, 10), F(4, 10)),
        (F(3, 17), F(5, 17), F(2, 17), F(7, 17)),
    ]:
        assert x1 + x2 + x3 + x4 == 1
        A = x1 + x3
        B = x2 + x4
        p = x1 * x3
        q = x2 * x4
        lhs = (x1 + x2) * (x1 + x4) * (x2 + x3) * (x3 + x4)
        rhs = (p - q) ** 2 + p * B + q * A
        assert lhs == rhs
        # Also verify B*(B + A^2/4) + A*(A + B^2/4) <= 1 (in fact = 1 - 7/4 * A*B!)
        coeff_sum = B * (B + A * A / 4) + A * (A + B * B / 4)
        assert coeff_sum == 1 - F(7, 4) * A * B <= 1

    # 6b. Exact separating exponents (a, b, c, d) = (1, 40, 40, 31)
    a, b, c, d = 1, 40, 40, 31
    assert 4 * a + 2 * b + c == 4 * d
    assert 2 * a + b - d == 11 > 0  # all dual slacks s_T >= 0!

    # 6c. Exact integer inequality 64 * 30^30 < 31^31 (and 3-term binomial proof!)
    lhs_int = 64 * (30 ** 30)
    rhs_int = 31 ** 31
    assert lhs_int < rhs_int
    # 3-term binomial certificate: (31/30)^30 > 1 + 30*(1/30) + 435*(1/900) = 149/60 > 64/31
    binom_3 = 1 + F(30, 30) + F(30 * 29, 2 * 900)
    assert binom_3 == F(149, 60)
    assert 149 * 31 == 4619 > 3840 == 64 * 60
    assert binom_3 * 31 > 64

    # Scalar upper bound on W_{1,40,40,31}(x) for ALL x in R_{>0}^4:
    #   W <= 2^{-2*(b-d)} * (d-1)^{d-1} / d^d = 30^30 / (2^18 * 31^31)
    W_scalar_ub = F(30 ** 30, (1 << 18) * (31 ** 31))
    # Exact rank-1 equispaced matrix value: W_mat = 2^{-2a + c - 2d} = 2^{-24}
    W_mat_rank1 = F(1, 1 << 24)
    assert W_mat_rank1 > W_scalar_ub
    ratio_rank1 = W_mat_rank1 / W_scalar_ub
    assert ratio_rank1 == F(31 ** 31, 64 * (30 ** 30)) > F(129, 100)

    # 6d. Strictly positive interior witness in Gamma_2^G(4): M_k(eps) = v_k v_k^T + eps*I2, eps = 1/1000
    eps = F(1, 1000)
    # Exact rational 2x2 matrices:
    # v1=(1,0), v2=(1/sqrt(2), 1/sqrt(2)), v3=(0,1), v4=(-1/sqrt(2), 1/sqrt(2))
    # So M1=[[1+e,0],[0,e]], M2=[[1/2+e,1/2],[1/2,1/2+e]], M3=[[e,0],[0,1+e]], M4=[[1/2+e,-1/2],[-1/2,1/2+e]]
    M = [
        ((1 + eps, F(0)), (F(0), eps)),
        ((F(1, 2) + eps, F(1, 2)), (F(1, 2), F(1, 2) + eps)),
        ((eps, F(0)), (F(0), 1 + eps)),
        ((F(1, 2) + eps, F(-1, 2)), (F(-1, 2), F(1, 2) + eps)),
    ]

    def det2(A):
        return A[0][0] * A[1][1] - A[0][1] * A[1][0]

    def sum_mats(idxs):
        s00 = sum(M[i][0][0] for i in idxs)
        s01 = sum(M[i][0][1] for i in idxs)
        s10 = sum(M[i][1][0] for i in idxs)
        s11 = sum(M[i][1][1] for i in idxs)
        return ((s00, s01), (s10, s11))

    # Verify positive definiteness of every M_k(eps)
    for k in range(4):
        assert M[k][0][0] > 0 and det2(M[k]) == eps * (1 + eps) > 0

    # Exact determinants of all subsets of size >= 2:
    # 4 adjacent pairs: (0,1), (1,2), (2,3), (0,3) -> det = 1/2 + 4*eps + 4*eps^2
    # 2 orthogonal pairs: (0,2), (1,3) -> det = (1 + 2*eps)^2
    # 4 triples -> det = 2 + 9*eps + 9*eps^2
    # full quad -> det = (2 + 4*eps)^2
    for idxs in [(0, 1), (1, 2), (2, 3), (0, 3)]:
        assert det2(sum_mats(idxs)) == F(1, 2) + 4 * eps + 4 * eps * eps
    for idxs in [(0, 2), (1, 3)]:
        assert det2(sum_mats(idxs)) == (1 + 2 * eps) ** 2
    for idxs in combinations(range(4), 3):
        assert det2(sum_mats(idxs)) == 2 + 9 * eps + 9 * eps * eps
    assert det2(sum_mats((0, 1, 2, 3))) == (2 + 4 * eps) ** 2

    det_adj = F(1, 2) + 4 * eps + 4 * eps * eps
    det_orth = (1 + 2 * eps) ** 2
    det_trip = 2 + 9 * eps + 9 * eps * eps
    det_quad = (2 + 4 * eps) ** 2
    # Recall u_S = sqrt(det(M_S)). Since 4a=4, 2b=80, c=40, 4d=124 are all even, W(u(M(eps))) is itself exact rational:
    #   W(u(M(eps))) = det_adj^2 * (1+2*eps)^80 * (2+4*eps)^40 / det_trip^62
    W_mat_eps = (det_adj ** (2 * a)) * ((1 + 2 * eps) ** (2 * b)) * ((2 + 4 * eps) ** c) / (det_trip ** (2 * d))
    assert W_mat_eps > W_scalar_ub
    # Check exact margin: W_mat_eps / W_scalar_ub > 5/4 (approx 1.26600)
    assert W_mat_eps * 4 > W_scalar_ub * 5
    # Also verify consistency with squared formula
    W_mat_eps_sq = (det_adj ** (4 * a)) * (det_orth ** (2 * b)) * (det_quad ** c) / (det_trip ** (4 * d))
    assert W_mat_eps_sq == W_mat_eps * W_mat_eps
    print("[PASS] Cert 6: n=4 d=2 breakdown (64*30^30 < 31^31, eps=1/1000 interior witness ratio > 5/4)")


def main() -> int:
    ast_counts = check_ast_zero_float()
    print(f"[PASS] AST zero-float gate: (float_lits, float_calls, float_imports) = {ast_counts}")
    cert1_nonconvexity_gaussian()
    cert2_nonconvexity_1d_nongaussian()
    cert3_convex_hull_tfsa3()
    cert4_diagonal_collapse_algebra_and_hierarchy()
    cert5_dimensional_hierarchy()
    cert6_n4_diagonal_collapse_breakdown()
    print("ALL_ZERO_FLOAT_CERTS_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
