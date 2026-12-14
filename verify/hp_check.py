"""
50-digit mpmath independent verification suite for the Stam region paper.
Author: Lluis Eriksson
Prints HP_ALL_PASS on full verification.
"""
import sys
import mpmath as mp

mp.mp.dps = 50


def hp_cert1_nonconvexity() -> None:
    # 1a. d=2 Gaussian witness at eps = 1/16
    eps = mp.mpf(1) / 16
    u3 = mp.mpf(1)
    u13 = 1 + eps
    u123 = 1 + 2 * eps
    v3 = eps
    v13 = mp.sqrt((1 + eps) * (2 * eps))
    v123 = 1 + 2 * eps
    m3 = (u3 + v3) / 2
    m13 = (u13 + v13) / 2
    m123 = (u123 + v123) / 2
    gap = m123 * m3 - m13 * m13
    assert gap > mp.mpf("0.088"), f"Expected gap > 0.088, got {gap}"
    print(f"[HP PASS] Cert 1a (d=2 Gauss eps=1/16): m123*m3 - m13*m23 = {mp.nstr(gap, 16)}")

    # 1b. Exact 1D Gaussian mixture at M=4, sigma=1/16, tau=1/64 (rescaled by 1/sqrt(2))
    # Verify exact tail probability and exact Fano bound at 50 digits!
    sig = mp.mpf(1) / 16
    tau = mp.mpf(1) / 64
    s123 = mp.sqrt(2 * sig**2 + tau**2)
    # P(|s123 * Z| >= 1/2) = erfc(1 / (2*sqrt(2)*s123))
    pe = mp.erfc(mp.mpf(1) / (2 * mp.sqrt(2) * s123))
    assert pe < mp.mpf("1e-7"), f"Tail prob too large: {pe}"
    h2_pe = -pe * mp.log(pe) - (1 - pe) * mp.log(1 - pe)
    eta = h2_pe + pe * mp.log(16)
    v123_lb = (2 * sig**2 + tau**2) * (4**4) / 2 * mp.exp(-2 * eta)
    v13_ub = (4**2) * (sig**2 + tau**2) / 2
    u1_3 = mp.mpf(1)
    u1_13 = mp.mpf(101) / 100
    u1_123 = mp.mpf(102) / 100
    m1_123_lb = (u1_123 + v123_lb) / 2
    m1_3_lb = (u1_3 + tau**2 / 2) / 2
    m1_13_ub = (u1_13 + v13_ub) / 2
    gap_1d = m1_123_lb * m1_3_lb - m1_13_ub**2
    assert gap_1d > mp.mpf("0.23"), f"Expected 1D gap > 0.23, got {gap_1d}"
    print(f"[HP PASS] Cert 1b (1D smooth mixture M=4): gap_lb = {mp.nstr(gap_1d, 16)}, pe = {mp.nstr(pe, 10)}")


def hp_cert2_extreme_ray_q1_limit() -> None:
    # Verify q1 = (0,0,0; 1,1,0; 1) realization in Gamma_diag^G(3) as d -> inf with eps = exp(-d^2)
    for d in [10, 30, 100]:
        eps = mp.exp(-d * d)
        u1 = eps ** (mp.mpf(1) / d)
        u2 = eps ** (mp.mpf(d - 1) / d)
        u23 = 2 * eps ** (mp.mpf(d - 1) / d)
        u12 = 1 + eps
        u123 = (1 + 2 * eps) ** (mp.mpf(d - 1) / d) * (2 + eps) ** (mp.mpf(1) / d)
        assert u1 < mp.exp(-d + 1) and u2 < mp.exp(-d) and u23 < 3 * mp.exp(-d)
        assert abs(u12 - 1) < mp.mpf("1e-30")
        assert abs(u123 - 2 ** (mp.mpf(1) / d)) < mp.mpf("1e-30")
    print(f"[HP PASS] Cert 2 (ray q1 realization): d=100 u123 = {mp.nstr(u123, 14)}, u1 = {mp.nstr(u1, 8)}")


def hp_cert3_diagonal_collapse_and_34() -> None:
    # 3a. Verify 3/4 symmetric determinant inequality for 50-digit non-commuting 2x2 and 3x3 PSD matrices
    def det_mp(M):
        return mp.det(mp.matrix(M))

    # Non-commuting 2x2 test
    A = [[mp.mpf(3), mp.mpf(1)], [mp.mpf(1), mp.mpf(2)]]
    B = [[mp.mpf(4), mp.mpf(-1)], [mp.mpf(-1), mp.mpf(5)]]
    C = [[mp.mpf(2), mp.mpf(1) / 2], [mp.mpf(1) / 2, mp.mpf(7)]]
    add = lambda X, Y: [[X[i][j] + Y[i][j] for j in range(len(X))] for i in range(len(X))]
    d = 2
    phi = (det_mp(add(add(A, B), C)) * (det_mp(A) * det_mp(B) * det_mp(C)) ** (mp.mpf(1) / 3)
           / (det_mp(add(A, B)) * det_mp(add(A, C)) * det_mp(add(B, C))) ** (mp.mpf(2) / 3)) ** (mp.mpf(1) / d)
    assert phi < mp.mpf(3) / 4
    # Equality at A = B = C:
    phi_eq = (det_mp(add(add(A, A), A)) * (det_mp(A) ** 3) ** (mp.mpf(1) / 3)
              / (det_mp(add(A, A)) ** 3) ** (mp.mpf(2) / 3)) ** (mp.mpf(1) / d)
    assert abs(phi_eq - mp.mpf(3) / 4) < mp.mpf("1e-45")

    # 3b. Verify Bloch sum lower bound >= 1 on diverse positive triples
    for s1, s2, s3 in [(1, 1, 1), (1, 10, 100), (1, 1, 1000), (mp.mpf("0.01"), 2, 3)]:
        s1, s2, s3 = mp.mpf(s1), mp.mpf(s2), mp.mpf(s3)
        val = (mp.sqrt(s1) / (mp.sqrt(s1) + mp.sqrt(s2 + s3))
               + mp.sqrt(s2) / (mp.sqrt(s2) + mp.sqrt(s1 + s3))
               + mp.sqrt(s3) / (mp.sqrt(s3) + mp.sqrt(s1 + s2)))
        assert val > 1
    print(f"[HP PASS] Cert 3 (3/4 det inequality + Bloch bound): phi(A,B,C) = {mp.nstr(phi, 14)} < 0.75")


def hp_cert4_dimensional_hierarchy() -> None:
    for d in range(1, 16):
        c_d = mp.power(2, -mp.mpf(1) / d)
        c_d1 = mp.power(2, -mp.mpf(1) / (d + 1))
        assert c_d1 - c_d > 0
    print(f"[HP PASS] Cert 4 (dimensional hierarchy): c_1={mp.nstr(mp.mpf(1)/2,8)}, c_2={mp.nstr(1/mp.sqrt(2),12)}, c_3={mp.nstr(mp.power(2,-mp.mpf(1)/3),12)}")


def hp_cert5_n4_breakdown() -> None:
    a, b, c, d = 1, 40, 40, 31
    W_ub = mp.mpf(30) ** 30 / (mp.mpf(2) ** 18 * mp.mpf(31) ** 31)
    W_r1 = mp.mpf(2) ** (-24)
    eps = mp.mpf(1) / 1000
    det_adj = mp.mpf(1) / 2 + 4 * eps + 4 * eps**2
    det_orth = (1 + 2 * eps) ** 2
    det_trip = 2 + 9 * eps + 9 * eps**2
    det_quad = (2 + 4 * eps) ** 2
    W_eps = (det_adj ** (2 * a)) * (det_orth ** b) * (det_quad ** (mp.mpf(c) / 2)) / (det_trip ** (2 * d))
    assert W_r1 > W_eps > W_ub
    ratio_r1 = W_r1 / W_ub
    ratio_eps = W_eps / W_ub
    assert ratio_r1 > mp.mpf("1.295") and ratio_eps > mp.mpf("1.23")
    print(f"[HP PASS] Cert 5 (n=4 d=2 breakdown): W_r1/W_ub = {mp.nstr(ratio_r1, 14)}, W_eps/W_ub = {mp.nstr(ratio_eps, 14)}")


def main() -> int:
    hp_cert1_nonconvexity()
    hp_cert2_extreme_ray_q1_limit()
    hp_cert3_diagonal_collapse_and_34()
    hp_cert4_dimensional_hierarchy()
    hp_cert5_n4_breakdown()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
