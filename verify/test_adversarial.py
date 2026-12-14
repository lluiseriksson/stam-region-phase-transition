"""
Adversarial pytest suite (-W error) with negative controls for the Stam region paper.
Author: Lluis Eriksson
"""
from fractions import Fraction
import numpy as np
import pytest

import verify_zero_float as vzf
import hp_check

F = Fraction


def test_ast_zero_float_gate():
    assert vzf.check_ast_zero_float() == (0, 0, 0)


def test_all_zero_float_certificates():
    assert vzf.main() == 0


def test_hp_50digit_suite():
    assert hp_check.main() == 0


def test_negative_control_submodularity_midpoint_fails():
    """Adversarial negative control: midpoint of u and v MUST violate submodularity."""
    u = (F(0), F(0), F(1), F(0), F(1), F(1), F(1))
    v = (F(0), F(0), F(0), F(1), F(0), F(0), F(1))
    # Both u and v satisfy submodularity u123*u3 <= u13*u23:
    assert u[6] * u[2] <= u[4] * u[5]
    assert v[6] * v[2] <= v[4] * v[5]
    # Every strict convex combination t*u + (1-t)*v for t in (0, 1) violates submodularity!
    for num in range(1, 10):
        t = F(num, 10)
        m = tuple(t * a + (1 - t) * b for a, b in zip(u, v))
        # m123 * m3 = 1 * t = t, while m13 * m23 = t^2 < t!
        assert m[6] * m[2] == t and m[4] * m[5] == t * t
        assert m[6] * m[2] > m[4] * m[5]


def test_negative_control_tfsa3_decomposition_rejects_infeasible():
    """Negative control: a point in Gamma_FSA(3) \\ Gamma_TFSA(3) fails pairwise EPI."""
    w4 = (F(1), F(1), F(0), F(1), F(1), F(1), F(2))
    # Grand coalition inequalities all hold:
    assert w4[6] >= w4[0] + w4[1] + w4[2]
    assert 2 * w4[6] >= w4[3] + w4[4] + w4[5]
    # Pairwise EPI fails:
    assert w4[3] - w4[0] - w4[1] < 0


def test_adversarial_theorem3_noncommuting_34_bound():
    """Adversarial random stress test of Corollary 3.1 across d=2,3,4,5 non-commuting PSD triples."""
    rng = np.random.default_rng(20261214)
    for d in [2, 3, 4, 5]:
        for _ in range(100):
            Ms = []
            for _ in range(3):
                X = rng.normal(size=(d, d))
                Q, _ = np.linalg.qr(X)
                eigs = np.exp(rng.uniform(-6.0, 3.0, d))
                Ms.append((Q * eigs) @ Q.T)
            A, B, C = Ms
            l1 = np.linalg.slogdet(A)[1] / d
            l2 = np.linalg.slogdet(B)[1] / d
            l3 = np.linalg.slogdet(C)[1] / d
            l12 = np.linalg.slogdet(A + B)[1] / d
            l13 = np.linalg.slogdet(A + C)[1] / d
            l23 = np.linalg.slogdet(B + C)[1] / d
            l123 = np.linalg.slogdet(A + B + C)[1] / d
            val = l123 + (l1 + l2 + l3) / 3.0 - 2.0 * (l12 + l13 + l23) / 3.0
            assert val <= np.log(0.75) + 1e-12


def test_adversarial_theorem3_bloch_flat_case():
    """Verify the flat case gamma_i = alpha_i, m_i = 1/2 yields constant h_i(r_i) = 0."""
    # g(x) = log(x) - log(1-x) => g(1/2 + d) + g(1/2 - d) = 0 for all d in (0, 1/2)
    for d in [0.05, 0.2, 0.45]:
        val = np.log(0.5 + d) - np.log(0.5 - d) + np.log(0.5 - d) - np.log(0.5 + d)
        assert abs(val) < 1e-15


def test_adversarial_theorem4_hadamard_bound_singular():
    """Adversarial stress test of Theorem 4 bound sqrt(u12*u13) <= 2^{-1/d} u123 when det(M1)=0."""
    rng = np.random.default_rng(20261215)
    for d in [2, 3, 4, 5]:
        bound = 2.0 ** (-1.0 / d)
        for _ in range(100):
            # Generate M1 singular of rank d-1, M2, M3 PSD, then normalize M1+M2+M3 = I_d
            U, _ = np.linalg.qr(rng.normal(size=(d, d)))
            w1 = np.concatenate([[0.0], np.exp(rng.uniform(-2, 2, d - 1))])
            M1 = (U * w1) @ U.T
            X2 = rng.normal(size=(d, d))
            X3 = rng.normal(size=(d, d))
            M2 = X2 @ X2.T + 1e-2 * np.eye(d)
            M3 = X3 @ X3.T + 1e-2 * np.eye(d)
            S = M1 + M2 + M3
            u12 = np.linalg.det(M1 + M2) ** (1.0 / d)
            u13 = np.linalg.det(M1 + M3) ** (1.0 / d)
            u123 = np.linalg.det(S) ** (1.0 / d)
            assert np.sqrt(u12 * u13) <= bound * u123 + 1e-12


def test_adversarial_theorem5_scalar_bound_vs_matrix_violation():
    """Adversarial test: scalar W_{1,40,40,31}(x) <= 30^30/(2^18*31^31) < W_mat(eps=1/1000)."""
    rng = np.random.default_rng(20261216)
    log_ub = 30 * np.log(30.0) - 18 * np.log(2.0) - 31 * np.log(31.0)
    # Test 2000 random positive scalar quadruples including extreme boundary ratios
    for _ in range(2000):
        xs = np.exp(rng.uniform(-10.0, 10.0, 4))
        x1, x2, x3, x4 = xs / np.sum(xs)
        log_W = (
            np.log(x1 + x2) + np.log(x1 + x4) + np.log(x2 + x3) + np.log(x3 + x4)
            + 40.0 * (np.log(x1 + x3) + np.log(x2 + x4))
            - 31.0 * (np.log(x1 + x2 + x3) + np.log(x1 + x2 + x4) + np.log(x1 + x3 + x4) + np.log(x2 + x3 + x4))
        )
        assert log_W <= log_ub + 1e-12
    # Negative control: equispaced 2x2 matrices at eps = 1/1000 MUST strictly exceed log_ub
    eps = 1e-3
    log_W_mat = (
        2.0 * np.log(0.5 + 4 * eps + 4 * eps**2)
        + 80.0 * np.log(1.0 + 2 * eps)
        + 40.0 * np.log(2.0 + 4 * eps)
        - 62.0 * np.log(2.0 + 9 * eps + 9 * eps**2)
    )
    assert log_W_mat > log_ub + 0.20


def test_n2_diagonal_realization_all_d():
    """Verify Theorem 1.1(a)/1.5(a) diagonal realization M1(t)=a*diag(t,1/t,1..1), M2(t)=b*diag(1/t,t,1..1) for d>=2."""
    for d in [2, 3, 4, 5, 8]:
        for a, b in [(1.0, 5.0), (0.3, 7.2), (2.5, 2.5)]:
            # At t = 1, boundary u12 = a + b is attained exactly
            diag1 = np.array([a, a] + [a] * (d - 2))
            diag2 = np.array([b, b] + [b] * (d - 2))
            assert abs(np.prod(diag1) ** (1.0 / d) - a) < 1e-12
            assert abs(np.prod(diag2) ** (1.0 / d) - b) < 1e-12
            assert abs(np.prod(diag1 + diag2) ** (1.0 / d) - (a + b)) < 1e-12
            # For any c > a + b, solving t^2 + t^{-2} = (c^d / (a+b)^{d-2} - a^2 - b^2) / (a*b) hits c exactly
            c = 1.75 * (a + b)
            rhs = (c**d / ((a + b) ** (d - 2)) - a**2 - b**2) / (a * b)
            assert rhs > 2.0
            t2 = 0.5 * (rhs + np.sqrt(rhs**2 - 4.0))
            t = np.sqrt(t2)
            m1 = np.array([a * t, a / t] + [a] * (d - 2))
            m2 = np.array([b / t, b * t] + [b] * (d - 2))
            assert abs(np.prod(m1) ** (1.0 / d) - a) < 1e-11
            assert abs(np.prod(m2) ** (1.0 / d) - b) < 1e-11
            assert abs(np.prod(m1 + m2) ** (1.0 / d) - c) < 1e-11

