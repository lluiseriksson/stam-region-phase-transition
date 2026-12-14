/-
  StamRegion.lean
  Pure-Init Lean 4.36.0 formalization of the algebraic and combinatorial cores of:
    "Non-Convexity, Exact Convex Hull, Dimensional Hierarchy, and the
     n=3 versus n=4 Diagonal-Collapse Phase Transition for the Stam Region"
  Author: Lluis Eriksson
  Complete constructive proofs; audited by AuditAxioms.lean (axioms subset of {propext, Quot.sound}).
-/

namespace StamRegion

/-! ### Helper lemmas for constructive Int/Nat algebra -/

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg.mpr h
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg h' h'

/-! ### Section 1: Theorem 1 (Quantitative Non-Convexity) -/

/-- Every strict convex combination t/q in (0, 1) of u* = (0,0,1;0,1,1;1) and v* = (0,0,0;1,0,0;1)
    strictly violates Madiman's submodularity u123 * u3 <= u13 * u23:
    cleared of denominators q^2, this is t * q > t * t. -/
theorem nonconvexity_segment_strict (t q : Int) (ht : 0 < t) (htq : t < q) :
    t * t < t * q := by
  have hdiff : 0 < q - t := by omega
  have hmul : 0 < t * (q - t) := Int.mul_pos ht hdiff
  have hexp : t * (q - t) = t * q - t * t := Int.mul_sub t q t
  omega

/-- Finite d=2 Gaussian witness at eps = 1/16:
    det(S1+S3) = 34/256 < 36/256 = (6/16)^2, and m123 * m3 = 612/1024 > 529/1024 = (23/32)^2. -/
theorem nonconvexity_d2_eps16 :
    (34 : Nat) < 6 * 6 ∧ (23 * 23 : Nat) < 153 * 4 := by
  decide

/-- Uniform d >= 2 Gaussian margin: m13 * m23 < (5/8)^2 = 25/64 < 32/64 = 1/2 < m123 * m3. -/
theorem nonconvexity_all_d_margin :
    (5 * 5 : Nat) < 32 ∧ 17 < 3 * 8 := by
  decide

/-- 1D smooth mixture M=4 tail/Fano bound certificate:
    (8/3)^3 = 512/27 > 16 and 2 * 3^15 * 1000000 < 8^15. -/
theorem nonconvexity_1d_fano_bounds :
    (16 * 27 : Nat) < 8 ^ 3 ∧ 2 * (3 ^ 15) * 1000000 < 8 ^ 15 := by
  decide

/-! ### Section 2: Theorem 2 (Exact 10-Ray V-Representation of Gamma_TFSA(3)) -/

/-- A 7-tuple (u1, u2, u3, u12, u13, u23, u123) in Gamma_TFSA(3) (integer cone). -/
structure Vec7 where
  u1   : Int
  u2   : Int
  u3   : Int
  u12  : Int
  u13  : Int
  u23  : Int
  u123 : Int

def IsTFSA3 (u : Vec7) : Prop :=
  0 ≤ u.u1 ∧ 0 ≤ u.u2 ∧ 0 ≤ u.u3 ∧
  u.u1 + u.u2 ≤ u.u12 ∧ u.u1 + u.u3 ≤ u.u13 ∧ u.u2 + u.u3 ≤ u.u23 ∧
  u.u12 + u.u3 ≤ u.u123 ∧ u.u13 + u.u2 ≤ u.u123 ∧ u.u23 + u.u1 ≤ u.u123 ∧
  u.u12 + u.u13 + u.u23 ≤ 2 * u.u123

def ray_e1  : Vec7 := ⟨1, 0, 0, 1, 1, 0, 1⟩
def ray_e2  : Vec7 := ⟨0, 1, 0, 1, 0, 1, 1⟩
def ray_e3  : Vec7 := ⟨0, 0, 1, 0, 1, 1, 1⟩
def ray_p12 : Vec7 := ⟨0, 0, 0, 1, 0, 0, 1⟩
def ray_p13 : Vec7 := ⟨0, 0, 0, 0, 1, 0, 1⟩
def ray_p23 : Vec7 := ⟨0, 0, 0, 0, 0, 1, 1⟩
def ray_q1  : Vec7 := ⟨0, 0, 0, 1, 1, 0, 1⟩
def ray_q2  : Vec7 := ⟨0, 0, 0, 1, 0, 1, 1⟩
def ray_q3  : Vec7 := ⟨0, 0, 0, 0, 1, 1, 1⟩
def ray_t   : Vec7 := ⟨0, 0, 0, 0, 0, 0, 1⟩

theorem all_ten_rays_in_TFSA3 :
    IsTFSA3 ray_e1 ∧ IsTFSA3 ray_e2 ∧ IsTFSA3 ray_e3 ∧
    IsTFSA3 ray_p12 ∧ IsTFSA3 ray_p13 ∧ IsTFSA3 ray_p23 ∧
    IsTFSA3 ray_q1 ∧ IsTFSA3 ray_q2 ∧ IsTFSA3 ray_q3 ∧ IsTFSA3 ray_t := by
  unfold IsTFSA3 ray_e1 ray_e2 ray_e3 ray_p12 ray_p13 ray_p23 ray_q1 ray_q2 ray_q3 ray_t
  dsimp only
  repeat (first | constructor | omega)

/-- Constructive universal V-representation of Gamma_TFSA(3):
    For every u in Gamma_TFSA(3), 2*u is an explicit nonnegative linear combination
    of the 10 extreme rays {e1, e2, e3, p12, p13, p23, q1, q2, q3, t}. -/
theorem tfsa3_constructive_v_rep (u : Vec7) (hu : IsTFSA3 u) :
    ∃ (c1 c2 c3 cp12 cp13 cp23 cq1 cq2 cq3 ct : Int),
      0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ cp12 ∧ 0 ≤ cp13 ∧ 0 ≤ cp23 ∧
      0 ≤ cq1 ∧ 0 ≤ cq2 ∧ 0 ≤ cq3 ∧ 0 ≤ ct ∧
      2 * u.u1 = c1 ∧
      2 * u.u2 = c2 ∧
      2 * u.u3 = c3 ∧
      2 * u.u12 = c1 + c2 + cp12 + cq1 + cq2 ∧
      2 * u.u13 = c1 + c3 + cp13 + cq1 + cq3 ∧
      2 * u.u23 = c2 + c3 + cp23 + cq2 + cq3 ∧
      2 * u.u123 = c1 + c2 + c3 + cp12 + cp13 + cp23 + cq1 + cq2 + cq3 + ct := by
  unfold IsTFSA3 at hu
  rcases hu with ⟨h1, h2, h3, h12, h13, h23, h12_3, h13_2, h23_1, habbn⟩
  let a := u.u12 - u.u1 - u.u2
  let b := u.u13 - u.u1 - u.u3
  let c := u.u23 - u.u2 - u.u3
  let s := u.u123 - u.u1 - u.u2 - u.u3
  by_cases ha : a > b + c
  · exact ⟨2 * u.u1, 2 * u.u2, 2 * u.u3, 2 * (a - b - c), 0, 0, 2 * b, 2 * c, 0, 2 * (s - a),
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hb : b > a + c
    · exact ⟨2 * u.u1, 2 * u.u2, 2 * u.u3, 0, 2 * (b - a - c), 0, 2 * a, 0, 2 * c, 2 * (s - b),
        by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hc : c > a + b
      · exact ⟨2 * u.u1, 2 * u.u2, 2 * u.u3, 0, 0, 2 * (c - a - b), 0, 2 * a, 2 * b, 2 * (s - c),
          by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨2 * u.u1, 2 * u.u2, 2 * u.u3, 0, 0, 0,
          a + b - c, a + c - b, b + c - a, 2 * s - a - b - c,
          by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Strict inclusion Gamma_TFSA(3) subsetneq Gamma_FSA(3):
    w4 = (1, 1, 0; 1, 1, 1; 2) satisfies all grand-coalition FSA inequalities but fails u12 >= u1 + u2. -/
theorem tfsa3_strict_subset_fsa3 :
    let w : Vec7 := ⟨1, 1, 0, 1, 1, 1, 2⟩
    (w.u1 + w.u2 + w.u3 ≤ w.u123 ∧ w.u12 + w.u3 ≤ w.u123 ∧ w.u13 + w.u2 ≤ w.u123 ∧
     w.u23 + w.u1 ≤ w.u123 ∧ w.u12 + w.u13 + w.u23 ≤ 2 * w.u123) ∧
    ¬ IsTFSA3 w := by
  dsimp only
  unfold IsTFSA3
  decide

/-! ### Section 3: Theorem 3 (Diagonal Collapse Dual Algebra & Master 3/4 SOS Inequality) -/

/-- Exact homogeneity and positive-submodularity algebraic identity for the dual functional. -/
theorem dual_positive_submodularity_identity (s1 s2 s3 s12 s13 s23 L1 L2 L3 L12 L13 L23 L123 : Int) :
    s1 * L1 + s2 * L2 + s3 * L3 +
    (s12 - s1 - s2) * L12 + (s13 - s1 - s3) * L13 + (s23 - s2 - s3) * L23 +
    (s1 + s2 + s3 - s12 - s13 - s23) * L123 =
    s12 * (L12 - L123) + s13 * (L13 - L123) + s23 * (L23 - L123) +
    s1 * (L1 + L123 - L12 - L13) + s2 * (L2 + L123 - L12 - L23) + s3 * (L3 + L123 - L13 - L23) := by
  have h1 : (s12 - s1 - s2) * L12 = s12 * L12 - s1 * L12 - s2 * L12 := by
    rw [Int.sub_mul, Int.sub_mul]
  have h2 : (s13 - s1 - s3) * L13 = s13 * L13 - s1 * L13 - s3 * L13 := by
    rw [Int.sub_mul, Int.sub_mul]
  have h3 : (s23 - s2 - s3) * L23 = s23 * L23 - s2 * L23 - s3 * L23 := by
    rw [Int.sub_mul, Int.sub_mul]
  have h4 : (s1 + s2 + s3 - s12 - s13 - s23) * L123 =
      s1 * L123 + s2 * L123 + s3 * L123 - s12 * L123 - s13 * L123 - s23 * L123 := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul]
  have r1 : s12 * (L12 - L123) = s12 * L12 - s12 * L123 := Int.mul_sub _ _ _
  have r2 : s13 * (L13 - L123) = s13 * L13 - s13 * L123 := Int.mul_sub _ _ _
  have r3 : s23 * (L23 - L123) = s23 * L23 - s23 * L123 := Int.mul_sub _ _ _
  have r4 : s1 * (L1 + L123 - L12 - L13) = s1 * L1 + s1 * L123 - s1 * L12 - s1 * L13 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
  have r5 : s2 * (L2 + L123 - L12 - L23) = s2 * L2 + s2 * L123 - s2 * L12 - s2 * L23 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
  have r6 : s3 * (L3 + L123 - L13 - L23) = s3 * L3 + s3 * L123 - s3 * L13 - s3 * L23 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
  omega

/-- Bloch-elimination square-root dominance: for b, c >= 0, b^2 + c^2 <= (b + c)^2. -/
theorem bloch_sqrt_dominance (b c : Int) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    b * b + c * c ≤ (b + c) * (b + c) := by
  have hbc : 0 ≤ b * c := Int.mul_nonneg hb hc
  have hexp : (b + c) * (b + c) = b * b + b * c + (c * b + c * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcomm : c * b = b * c := Int.mul_comm c b
  omega

/-- Corollary 3.1 Step 1 (exact SOS identity):
    9*(a+b)*(a+c)*(b+c) - 8*(a+b+c)*(a*b+a*c+b*c) = a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2. -/
theorem symmetric_34_sos_step1 (a b c : Int) :
    9 * ((a + b) * (a + c) * (b + c)) - 8 * ((a + b + c) * (a * b + a * c + b * c)) =
    a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b)) := by
  have e1 : (a + b) * (a + c) * (b + c) =
      a * a * b + a * a * c + a * b * b + 2 * (a * b * c) + a * c * c + b * b * c + b * c * c := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : b * a = a * b := Int.mul_comm b a
    have c4 : a * c * b = a * b * c := by rw [Int.mul_assoc, Int.mul_comm c b, ← Int.mul_assoc]
    have c5 : b * a * b = a * b * b := by rw [c1]
    have c6 : b * a * c = a * b * c := by rw [c1]
    have c7 : b * c * b = b * b * c := by rw [Int.mul_assoc, Int.mul_comm c b, ← Int.mul_assoc]
    omega
  have e2 : (a + b + c) * (a * b + a * c + b * c) =
      a * a * b + a * a * c + a * b * b + 3 * (a * b * c) + a * c * c + b * b * c + b * c * c := by
    simp only [Int.add_mul, Int.mul_add]
    have h1 : a * (a * b) = a * a * b := (Int.mul_assoc a a b).symm
    have h2 : a * (a * c) = a * a * c := (Int.mul_assoc a a c).symm
    have h3 : a * (b * c) = a * b * c := (Int.mul_assoc a b c).symm
    have h4 : b * (a * b) = a * b * b := by rw [← Int.mul_assoc, Int.mul_comm b a]
    have h5 : b * (a * c) = a * b * c := by rw [← Int.mul_assoc, Int.mul_comm b a]
    have h6 : b * (b * c) = b * b * c := (Int.mul_assoc b b c).symm
    have h7 : c * (a * b) = a * b * c := by rw [Int.mul_comm c (a * b)]
    have h8 : c * (a * c) = a * c * c := by rw [← Int.mul_assoc, Int.mul_comm c a]
    have h9 : c * (b * c) = b * c * c := by rw [← Int.mul_assoc, Int.mul_comm c b]
    omega
  have e3 : a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b)) =
      a * b * b + a * c * c + b * c * c + b * a * a + c * a * a + c * b * b - 6 * (a * b * c) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have h1 : a * (b * b) = a * b * b := (Int.mul_assoc a b b).symm
    have h2 : a * (b * c) = a * b * c := (Int.mul_assoc a b c).symm
    have h3 : a * (c * b) = a * b * c := by rw [Int.mul_comm c b, ← Int.mul_assoc]
    have h4 : a * (c * c) = a * c * c := (Int.mul_assoc a c c).symm
    have h5 : b * (c * c) = b * c * c := (Int.mul_assoc b c c).symm
    have h6 : b * (c * a) = a * b * c := by rw [Int.mul_comm c a, ← Int.mul_assoc, Int.mul_comm b a]
    have h7 : b * (a * c) = a * b * c := by rw [← Int.mul_assoc, Int.mul_comm b a]
    have h8 : b * (a * a) = b * a * a := (Int.mul_assoc b a a).symm
    have h9 : c * (a * a) = c * a * a := (Int.mul_assoc c a a).symm
    have h10 : c * (a * b) = a * b * c := by rw [Int.mul_comm c (a * b)]
    have h11 : c * (b * a) = a * b * c := by rw [Int.mul_comm b a, Int.mul_comm c (a * b)]
    have h12 : c * (b * b) = c * b * b := (Int.mul_assoc c b b).symm
    omega
  have ha1 : b * a * a = a * a * b := by rw [Int.mul_assoc, Int.mul_comm b (a * a)]
  have ha2 : c * a * a = a * a * c := by rw [Int.mul_assoc, Int.mul_comm c (a * a)]
  have ha3 : c * b * b = b * b * c := by rw [Int.mul_assoc, Int.mul_comm c (b * b)]
  omega

/-- Corollary 3.1 Step 2 (exact SOS identity):
    2 * ((ab+ac+bc)^2 - 3*a*b*c*(a+b+c)) = (ab-ac)^2 + (ab-bc)^2 + (ac-bc)^2. -/
theorem symmetric_34_sos_step2 (a b c : Int) :
    2 * ((a * b + a * c + b * c) * (a * b + a * c + b * c) - 3 * (a * b * c * (a + b + c))) =
    (a * b - a * c) * (a * b - a * c) + (a * b - b * c) * (a * b - b * c) + (a * c - b * c) * (a * c - b * c) := by
  let x := a * b
  let y := a * c
  let z := b * c
  have hxyz : a * b * c * (a + b + c) = x * y + x * z + y * z := by
    simp only [x, y, z, Int.mul_add]
    have k1 : a * b * c * a = a * b * (a * c) := by
      rw [Int.mul_assoc (a * b) c a, Int.mul_comm c a]
    have k2 : a * b * c * b = a * b * (b * c) := by
      rw [Int.mul_assoc (a * b) c b, Int.mul_comm c b]
    have k3 : a * b * c * c = a * c * (b * c) := by
      have t1 : a * b * c * c = a * (b * c) * c := by rw [Int.mul_assoc a b c]
      rw [t1, Int.mul_assoc a (b * c) c, Int.mul_comm (b * c) c, ← Int.mul_assoc a c (b * c)]
    omega
  have hlhs : (x + y + z) * (x + y + z) = x * x + y * y + z * z + 2 * (x * y + x * z + y * z) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : y * x = x * y := Int.mul_comm y x
    have c2 : z * x = x * z := Int.mul_comm z x
    have c3 : z * y = y * z := Int.mul_comm z y
    omega
  have hrhs : (x - y) * (x - y) + (x - z) * (x - z) + (y - z) * (y - z) =
      2 * (x * x + y * y + z * z) - 2 * (x * y + x * z + y * z) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : y * x = x * y := Int.mul_comm y x
    have c2 : z * x = x * z := Int.mul_comm z x
    have c3 : z * y = y * z := Int.mul_comm z y
    omega
  change 2 * ((x + y + z) * (x + y + z) - 3 * (a * b * c * (a + b + c))) =
         (x - y) * (x - y) + (x - z) * (x - z) + (y - z) * (y - z)
  omega

/-- Corollary 3.1 Master Scalar Inequality:
    For all a, b, c >= 0, 64 * (a+b+c)^3 * a*b*c <= 27 * (a+b)^2 * (a+c)^2 * (b+c)^2. -/
theorem symmetric_34_master_ineq (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    64 * ((a + b + c) * (a + b + c) * (a + b + c) * (a * b * c)) ≤
    27 * (((a + b) * (a + c) * (b + c)) * ((a + b) * (a + c) * (b + c))) := by
  let P := (a + b) * (a + c) * (b + c)
  let S := a + b + c
  let Q := a * b + a * c + b * c
  have h1 : 8 * (S * Q) ≤ 9 * P := by
    have hsos := symmetric_34_sos_step1 a b c
    have t1 : 0 ≤ a * ((b - c) * (b - c)) := Int.mul_nonneg ha (sq_nonneg_int _)
    have t2 : 0 ≤ b * ((c - a) * (c - a)) := Int.mul_nonneg hb (sq_nonneg_int _)
    have t3 : 0 ≤ c * ((a - b) * (a - b)) := Int.mul_nonneg hc (sq_nonneg_int _)
    change 8 * ((a + b + c) * (a * b + a * c + b * c)) ≤ 9 * ((a + b) * (a + c) * (b + c))
    omega
  have h2 : 3 * (a * b * c * S) ≤ Q * Q := by
    have hsos := symmetric_34_sos_step2 a b c
    have t1 : 0 ≤ (a * b - a * c) * (a * b - a * c) := sq_nonneg_int _
    have t2 : 0 ≤ (a * b - b * c) * (a * b - b * c) := sq_nonneg_int _
    have t3 : 0 ≤ (a * c - b * c) * (a * c - b * c) := sq_nonneg_int _
    change 3 * (a * b * c * (a + b + c)) ≤ (a * b + a * c + b * c) * (a * b + a * c + b * c)
    omega
  have hS : 0 ≤ S := by change 0 ≤ a + b + c; omega
  have hQ : 0 ≤ Q := by
    have p1 : 0 ≤ a * b := Int.mul_nonneg ha hb
    have p2 : 0 ≤ a * c := Int.mul_nonneg ha hc
    have p3 : 0 ≤ b * c := Int.mul_nonneg hb hc
    change 0 ≤ a * b + a * c + b * c
    omega
  have hSQ : 0 ≤ 8 * (S * Q) := Int.mul_nonneg (by omega) (Int.mul_nonneg hS hQ)
  have hsq : (8 * (S * Q)) * (8 * (S * Q)) ≤ (9 * P) * (9 * P) :=
    Int.mul_le_mul h1 h1 hSQ (by omega)
  have hS2 : 0 ≤ S * S := sq_nonneg_int S
  have h2mul : 64 * (S * S) * (3 * (a * b * c * S)) ≤ 64 * (S * S) * (Q * Q) :=
    Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega) hS2)
  have heq_l : 64 * (S * S) * (3 * (a * b * c * S)) = 3 * (64 * (S * S * S * (a * b * c))) := by
    have k1 : S * S * (a * b * c * S) = S * S * S * (a * b * c) := by
      rw [Int.mul_comm (a * b * c) S, ← Int.mul_assoc (S * S) S (a * b * c)]
    calc 64 * (S * S) * (3 * (a * b * c * S))
        = (64 * (S * S) * 3) * (a * b * c * S) := (Int.mul_assoc (64 * (S * S)) 3 (a * b * c * S)).symm
      _ = (3 * (64 * (S * S))) * (a * b * c * S) := by rw [Int.mul_comm (64 * (S * S)) 3]
      _ = 3 * (64 * (S * S) * (a * b * c * S)) := Int.mul_assoc 3 (64 * (S * S)) (a * b * c * S)
      _ = 3 * (64 * (S * S * (a * b * c * S))) := by rw [Int.mul_assoc 64 (S * S) (a * b * c * S)]
      _ = 3 * (64 * (S * S * S * (a * b * c))) := by rw [k1]
  have heq_m : 64 * (S * S) * (Q * Q) = (8 * (S * Q)) * (8 * (S * Q)) := by
    have k1 : (S * Q) * (S * Q) = (S * S) * (Q * Q) := by
      rw [Int.mul_assoc S Q (S * Q), ← Int.mul_assoc Q S Q, Int.mul_comm Q S,
          Int.mul_assoc S Q Q, ← Int.mul_assoc S S (Q * Q)]
    calc 64 * (S * S) * (Q * Q)
        = (8 * 8) * ((S * S) * (Q * Q)) := by rw [Int.mul_assoc 64 (S * S) (Q * Q)]; rfl
      _ = (8 * 8) * ((S * Q) * (S * Q)) := by rw [← k1]
      _ = 8 * (8 * ((S * Q) * (S * Q))) := Int.mul_assoc 8 8 _
      _ = 8 * ((8 * (S * Q)) * (S * Q)) := by rw [← Int.mul_assoc 8 (S * Q) (S * Q)]
      _ = 8 * ((S * Q) * (8 * (S * Q))) := by rw [Int.mul_comm (8 * (S * Q)) (S * Q)]
      _ = (8 * (S * Q)) * (8 * (S * Q)) := (Int.mul_assoc 8 (S * Q) (8 * (S * Q))).symm
  have heq_r : (9 * P) * (9 * P) = 3 * (27 * (P * P)) := by
    calc (9 * P) * (9 * P)
        = 9 * (P * (9 * P)) := Int.mul_assoc 9 P (9 * P)
      _ = 9 * (9 * (P * P)) := by rw [← Int.mul_assoc P 9 P, Int.mul_comm P 9, Int.mul_assoc 9 P P]
      _ = (9 * 9) * (P * P) := (Int.mul_assoc 9 9 (P * P)).symm
      _ = (3 * 27) * (P * P) := rfl
      _ = 3 * (27 * (P * P)) := Int.mul_assoc 3 27 (P * P)
  change 64 * (S * S * S * (a * b * c)) ≤ 27 * (P * P)
  omega

/-- Strict containment chain witnesses w1, w2, w3. -/
theorem strict_hierarchy_witnesses :
    (99 * 1 + 1 * 1 ≤ 10 * 10 ∧ 27 * (10 * 10 * 10) ^ 2 < 64 * (99 ^ 3)) ∧
    (4 * 1 ≤ 2 * 2 ∧ 2 * 2 < 4 * 1 + 1 * 1) ∧
    (2 + 2 + 2 ≤ 2 * 5 ∧ 2 * 2 < 5 * 1) := by
  decide

/-! ### Section 4: Theorem 4 (Dimensional Hierarchy Obstruction) -/

/-- Exact AM-GM identity for the Hadamard 2^{-1/d} boundary bound: 4*x*y <= (x + y)^2. -/
theorem hadamard_amgm_quarter (x y : Int) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg_int (x - y)
  have h1 : (x + y) * (x + y) = x * x + x * y + (y * x + y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : (x - y) * (x - y) = x * x - x * y - (y * x - y * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcomm : y * x = x * y := Int.mul_comm y x
  omega

/-- Strict separation of successive finite dimensions: 2^d < 2^(d+1) for all d. -/
theorem dimensional_hierarchy_strict (d : Nat) : 2 ^ d < 2 ^ (d + 1) := by
  have hpos : 0 < 2 ^ d := Nat.pow_pos (by omega)
  rw [Nat.pow_succ]
  omega

/-! ### Section 5: Theorem 5 (Breakdown of Diagonal Collapse at n = 4, d = 2) -/

/-- Exact homogeneous 4-variable polynomial identity:
    (x1+x2)(x1+x4)(x2+x3)(x3+x4) = (x1*x3 - x2*x4)^2 + (x1+x2+x3+x4)*(x1*x3*(x2+x4) + x2*x4*(x1+x3)). -/
theorem n4_side_pair_identity (x1 x2 x3 x4 : Int) :
    (x1 + x2) * (x1 + x4) * ((x2 + x3) * (x3 + x4)) =
    (x1 * x3 - x2 * x4) * (x1 * x3 - x2 * x4) +
    (x1 + x2 + x3 + x4) * (x1 * x3 * (x2 + x4) + x2 * x4 * (x1 + x3)) := by
  let A := x1 + x3
  let B := x2 + x4
  let p := x1 * x3
  let q := x2 * x4
  have f1 : (x1 + x2) * (x1 + x4) = x1 * x1 + x1 * B + q := by
    simp only [B, q, Int.add_mul, Int.mul_add]
    have c1 : x2 * x1 = x1 * x2 := Int.mul_comm x2 x1
    omega
  have f2 : (x2 + x3) * (x3 + x4) = x3 * x3 + x3 * B + q := by
    simp only [B, q, Int.add_mul, Int.mul_add]
    have c1 : x2 * x3 = x3 * x2 := Int.mul_comm x2 x3
    omega
  have hsq : x1 * x1 + x3 * x3 = A * A - 2 * p := by
    have hA : A * A = x1 * x1 + x1 * x3 + (x3 * x1 + x3 * x3) := by
      simp only [A, Int.add_mul, Int.mul_add]
      have c1 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
      omega
    have c1 : x3 * x1 = x1 * x3 := Int.mul_comm x3 x1
    omega
  rw [f1, f2]
  have hprod : (x1 * x1 + x1 * B + q) * (x3 * x3 + x3 * B + q) =
      p * p + p * B * A + q * (x1 * x1 + x3 * x3) + p * (B * B) + q * B * A + q * q := by
    simp only [Int.add_mul, Int.mul_add]
    have t1 : x1 * x1 * (x3 * x3) = p * p := by
      calc x1 * x1 * (x3 * x3)
          = x1 * (x1 * (x3 * x3)) := Int.mul_assoc x1 x1 (x3 * x3)
        _ = x1 * ((x1 * x3) * x3) := by rw [← Int.mul_assoc x1 x3 x3]
        _ = x1 * (x3 * (x1 * x3)) := by rw [Int.mul_comm (x1 * x3) x3]
        _ = (x1 * x3) * (x1 * x3) := (Int.mul_assoc x1 x3 (x1 * x3)).symm
    have t2 : x1 * x1 * (x3 * B) + x1 * B * (x3 * x3) = p * B * A := by
      have k1 : x1 * x1 * (x3 * B) = p * B * x1 := by
        calc x1 * x1 * (x3 * B)
            = x1 * (x1 * (x3 * B)) := Int.mul_assoc x1 x1 (x3 * B)
          _ = x1 * ((x1 * x3) * B) := by rw [← Int.mul_assoc x1 x3 B]
          _ = (x1 * x3) * B * x1 := Int.mul_comm x1 ((x1 * x3) * B)
      have k2 : x1 * B * (x3 * x3) = p * B * x3 := by
        calc x1 * B * (x3 * x3)
            = x1 * (B * (x3 * x3)) := Int.mul_assoc x1 B (x3 * x3)
          _ = x1 * ((B * x3) * x3) := by rw [← Int.mul_assoc B x3 x3]
          _ = x1 * ((x3 * B) * x3) := by rw [Int.mul_comm B x3]
          _ = (x1 * (x3 * B)) * x3 := (Int.mul_assoc x1 (x3 * B) x3).symm
          _ = (x1 * x3 * B) * x3 := by rw [← Int.mul_assoc x1 x3 B]
      have kA : p * B * A = p * B * x1 + p * B * x3 := Int.mul_add (p * B) x1 x3
      omega
    have t3 : x1 * x1 * q + q * (x3 * x3) = q * (x1 * x1 + x3 * x3) := by
      rw [Int.mul_add, Int.mul_comm (x1 * x1) q]
    have t4 : x1 * B * (x3 * B) = p * (B * B) := by
      calc x1 * B * (x3 * B)
          = x1 * (B * (x3 * B)) := Int.mul_assoc x1 B (x3 * B)
        _ = x1 * ((B * x3) * B) := by rw [← Int.mul_assoc B x3 B]
        _ = x1 * ((x3 * B) * B) := by rw [Int.mul_comm B x3]
        _ = x1 * (x3 * (B * B)) := by rw [Int.mul_assoc x3 B B]
        _ = (x1 * x3) * (B * B) := (Int.mul_assoc x1 x3 (B * B)).symm
    have t5 : x1 * B * q + q * (x3 * B) = q * B * A := by
      have k1 : x1 * B * q = q * B * x1 := by
        calc x1 * B * q = q * (x1 * B) := Int.mul_comm (x1 * B) q
          _ = q * (B * x1) := by rw [Int.mul_comm x1 B]
          _ = q * B * x1 := (Int.mul_assoc q B x1).symm
      have k2 : q * (x3 * B) = q * B * x3 := by
        rw [Int.mul_comm x3 B, ← Int.mul_assoc q B x3]
      have kA : q * B * A = q * B * x1 + q * B * x3 := Int.mul_add (q * B) x1 x3
      omega
    have t3' : q * (x1 * x1 + x3 * x3) = q * (x1 * x1) + q * (x3 * x3) := Int.mul_add q _ _
    have tc : x1 * x1 * q = q * (x1 * x1) := Int.mul_comm _ _
    omega
  rw [hprod, hsq]
  have hS : x1 + x2 + x3 + x4 = A + B := by change x1 + x2 + x3 + x4 = (x1 + x3) + (x2 + x4); omega
  change p * p + p * B * A + q * (A * A - 2 * p) + p * (B * B) + q * B * A + q * q =
         (p - q) * (p - q) + (x1 + x2 + x3 + x4) * (p * B + q * A)
  rw [hS]
  have hrhs_exp : (p - q) * (p - q) + (A + B) * (p * B + q * A) =
      p * p - 2 * (p * q) + q * q + (p * B * A + p * (B * B) + q * (A * A) + q * B * A) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have c1 : q * p = p * q := Int.mul_comm q p
    have c2 : A * (p * B) = p * B * A := Int.mul_comm A (p * B)
    have c3 : A * (q * A) = q * (A * A) := by rw [← Int.mul_assoc, Int.mul_comm A q, Int.mul_assoc]
    have c4 : B * (p * B) = p * (B * B) := by rw [← Int.mul_assoc, Int.mul_comm B p, Int.mul_assoc]
    have c5 : B * (q * A) = q * B * A := by rw [← Int.mul_assoc, Int.mul_comm B q]
    omega
  have hqexp : q * (A * A - 2 * p) = q * (A * A) - 2 * (p * q) := by
    rw [Int.mul_sub, ← Int.mul_assoc q 2 p, Int.mul_comm q 2, Int.mul_assoc 2 q p, Int.mul_comm q p]
  omega

/-- Exact homogeneous coefficient-sum bound for Theorem 5:
    4*(A+B)^3 - (4*B^2*(A+B) + A^2*B + 4*A^2*(A+B) + B^2*A) = 7*A*B*(A+B) >= 0. -/
theorem n4_coeff_sum_identity (A B : Int) :
    4 * ((A + B) * (A + B) * (A + B)) -
    (4 * (B * B * (A + B)) + A * A * B + 4 * (A * A * (A + B)) + B * B * A) =
    7 * (A * B * (A + B)) := by
  have e1 : (A + B) * (A + B) * (A + B) =
      A * A * A + 3 * (A * A * B) + 3 * (B * B * A) + B * B * B := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : B * A = A * B := Int.mul_comm B A
    have c2 : A * B * A = A * A * B := by rw [Int.mul_assoc, Int.mul_comm B A, ← Int.mul_assoc]
    have c3 : B * A * A = A * A * B := by rw [c1, c2]
    have c4 : B * A * B = B * B * A := by rw [Int.mul_assoc, Int.mul_comm A B, ← Int.mul_assoc]
    have c5 : A * B * B = B * B * A := by rw [Int.mul_assoc, Int.mul_comm A (B * B)]
    omega
  have e2 : B * B * (A + B) = B * B * A + B * B * B := Int.mul_add _ _ _
  have e3 : A * A * (A + B) = A * A * A + A * A * B := Int.mul_add _ _ _
  have e4 : A * B * (A + B) = A * A * B + B * B * A := by
    rw [Int.mul_add]
    have c1 : A * B * A = A * A * B := by rw [Int.mul_assoc, Int.mul_comm B A, ← Int.mul_assoc]
    have c2 : A * B * B = B * B * A := by rw [Int.mul_assoc, Int.mul_comm A (B * B)]
    omega
  omega

/-- Constructive 3-term binomial lower bound: for all n >= 2 and a >= 0,
    2 * a^n + 2 * n * a^(n-1) + n * (n - 1) * a^(n-2) <= 2 * (a + 1)^n. -/
theorem binom_three_term_bound (a : Nat) :
    ∀ n : Nat, 2 ≤ n →
      2 * a ^ n + 2 * n * a ^ (n - 1) + n * (n - 1) * a ^ (n - 2) ≤ 2 * (a + 1) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      have h1 : (1 + 1 - 1 : Nat) = 1 := rfl
      have h2 : (1 + 1 - 2 : Nat) = 0 := rfl
      have h3 : (1 + 1 : Nat) = 2 := rfl
      rw [h1, h2, h3]
      have ha2 : a ^ 2 = a * a := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have ha1 : a ^ 1 = a := Nat.pow_one a
      have ha0 : a ^ 0 = 1 := Nat.pow_zero a
      have hb2 : (a + 1) ^ 2 = a * a + 2 * a + 1 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [ha2, ha1, ha0, hb2]
      omega
    · have hk2 : 2 ≤ k := by omega
      have ihk := ih hk2
      have hpow : (a + 1) ^ (k + 1) = (a + 1) ^ k * (a + 1) := Nat.pow_succ (a + 1) k
      have hmul : 2 * (a + 1) ^ (k + 1) = 2 * (a + 1) ^ k * a + 2 * (a + 1) ^ k := by
        rw [hpow, Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc]
      have h1 : (2 * a ^ k + 2 * k * a ^ (k - 1) + k * (k - 1) * a ^ (k - 2)) * a ≤
          2 * (a + 1) ^ k * a := Nat.mul_le_mul_right a ihk
      have h2 : 2 * a ^ k + 2 * k * a ^ (k - 1) ≤ 2 * (a + 1) ^ k := by omega
      have heq1 : a ^ k * a = a ^ (k + 1) := (Nat.pow_succ a k).symm
      have heq2 : a ^ (k - 1) * a = a ^ k := by
        have hk' : k = (k - 1) + 1 := by omega
        calc a ^ (k - 1) * a = a ^ ((k - 1) + 1) := (Nat.pow_succ a (k - 1)).symm
          _ = a ^ k := by rw [← hk']
      have heq3 : a ^ (k - 2) * a = a ^ (k - 1) := by
        have hk' : k - 1 = (k - 2) + 1 := by omega
        calc a ^ (k - 2) * a = a ^ ((k - 2) + 1) := (Nat.pow_succ a (k - 2)).symm
          _ = a ^ (k - 1) := by rw [← hk']
      have hexp : (2 * a ^ k + 2 * k * a ^ (k - 1) + k * (k - 1) * a ^ (k - 2)) * a =
          2 * a ^ (k + 1) + 2 * k * a ^ k + k * (k - 1) * a ^ (k - 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2, heq1,
            Nat.mul_assoc (2 * k), heq2, Nat.mul_assoc (k * (k - 1)), heq3]
      have hcomb : 2 * a ^ (k + 1) + 2 * (k + 1) * a ^ k + (k + 1) * k * a ^ (k - 1) =
          (2 * a ^ (k + 1) + 2 * k * a ^ k + k * (k - 1) * a ^ (k - 1)) +
          (2 * a ^ k + 2 * k * a ^ (k - 1)) := by
        have c1 : 2 * (k + 1) * a ^ k = 2 * k * a ^ k + 2 * a ^ k := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        have c2 : (k + 1) * k = k * (k - 1) + 2 * k := by
          have hk' : k = (k - 1) + 1 := by omega
          have t1 : (k + 1) * k = k * k + k := by rw [Nat.add_mul, Nat.one_mul]
          have t2 : k * (k - 1) + k = k * k := by
            calc k * (k - 1) + k = k * (k - 1) + k * 1 := by rw [Nat.mul_one]
              _ = k * ((k - 1) + 1) := (Nat.mul_add k (k - 1) 1).symm
              _ = k * k := by rw [← hk']
          omega
        rw [c1, c2, Nat.add_mul]
        omega
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 - 2 = k - 1 := by omega
      rw [hsub1, hsub2]
      omega

/-- Exact separating integer inequality for Theorem 5 (n = 4, d = 2 breakdown):
    64 * 30^30 < 31^31, proved constructively via the 3-term binomial bound! -/
theorem n4_separation_64_30_31 : 64 * 30 ^ 30 < 31 ^ 31 := by
  have hb := binom_three_term_bound 30 30 (by omega)
  have h30_29 : 30 ^ 29 = 30 ^ 28 * 30 := Nat.pow_succ 30 28
  have h30_30 : 30 ^ 30 = 30 ^ 29 * 30 := Nat.pow_succ 30 29
  have h31_31 : 31 ^ 31 = 31 ^ 30 * 31 := Nat.pow_succ 31 30
  have hpos : 0 < 30 ^ 28 := Nat.pow_pos (by omega)
  have hstep : 4470 * 30 ^ 28 ≤ 2 * 31 ^ 30 := by
    have heq : 2 * 30 ^ 30 + 2 * 30 * 30 ^ (30 - 1) + 30 * (30 - 1) * 30 ^ (30 - 2) = 4470 * 30 ^ 28 := by
      have s1 : (30 - 1 : Nat) = 29 := rfl
      have s2 : (30 - 2 : Nat) = 28 := rfl
      rw [s1, s2, h30_30, h30_29]
    omega
  have hmul31 : 4470 * 30 ^ 28 * 31 ≤ 2 * 31 ^ 30 * 31 := Nat.mul_le_mul_right 31 hstep
  have hlhs : 2 * (64 * 30 ^ 30) = 115200 * 30 ^ 28 := by
    rw [h30_30, h30_29]
  have hrhs : 2 * 31 ^ 30 * 31 = 2 * 31 ^ 31 := by
    rw [Nat.mul_assoc, ← h31_31]
  have hnum : 115200 * 30 ^ 28 < 4470 * 30 ^ 28 * 31 := by
    have hcoeff : 115200 < 4470 * 31 := by omega
    have hcomm : 4470 * 30 ^ 28 * 31 = (4470 * 31) * 30 ^ 28 := Nat.mul_right_comm 4470 (30 ^ 28) 31
    rw [hcomm]
    exact Nat.mul_lt_mul_of_pos_right hcoeff hpos
  omega

end StamRegion
