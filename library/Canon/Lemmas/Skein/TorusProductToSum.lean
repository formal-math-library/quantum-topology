/-
The Frohman–Gelca product-to-sum formula for the threaded elements of an abstract family.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Frohman–Gelca product-to-sum formula, abstractly

Frohman and Gelca prove that the Chebyshev-threaded curves `(p, q)_T` on the torus satisfy
`(p, q)_T * (r, s)_T = t ^ (p * s - q * r) • (p + r, q + s)_T
  + t ^ (-(p * s - q * r)) • (p - r, q - s)_T` for all integers. Their induction is pure algebra
once three facts about the classes `c (p, q)` of the primitive curves are known. This file
isolates that algebra: in any algebra `K` over a commutative ring `R` with a unit `z`, a family
`c : ℤ × ℤ → K` (used only at coprime pairs) such that

* `c (-p, -q) = c (p, q)` (curves are unoriented),
* `c v * c w = z • c (v + w) + z⁻¹ • c (v - w)` whenever `det v w = 1` (one crossing),
* `c (u + u') * c (u - u') = z ^ (-2) • (c u ^ 2 - 2) + z ^ 2 • (c u' ^ 2 - 2)` whenever
  `det u u' = 1` (two crossings; this is where the torus being closed enters: on the torus with
  one puncture the first two facts hold and this one fails),

satisfies the product-to-sum formula for the threaded elements
`thr R c (p, q) = T_g (c (p / g, q / g))`, `g = gcd p q`, where `T_n` is Mathlib's
`Polynomial.Chebyshev.C` (`T_0 = 2`, `T_1 = X`).

## Main results

* `Skein.TorusProductToSum.product_to_sum`: the formula from the three facts.

The proof follows Frohman–Gelca, Theorem 1: strong induction on `|det|`; parallel vectors by
`T_m * T_n = T_(m + n) + T_(m - n)`; a non-primitive factor by the Chebyshev recursion; two
primitive vectors by their Lemma 1. The paper treats determinant `2` as evident from the picture;
here it is the third hypothesis.
-/

open Polynomial

namespace Skein
namespace TorusProductToSum
/-- The determinant `p * s - q * r` of the integer matrix with rows `v = (p, q)` and
`w = (r, s)`. -/
def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- `det` is additive in the first vector. -/
theorem det_add_left (u v w : ℤ × ℤ) : det (u + v) w = det u w + det v w := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

/-- `det` is additive in the second vector. -/
theorem det_add_right (u v w : ℤ × ℤ) : det u (v + w) = det u v + det u w := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

/-- `det` of a difference in the first vector. -/
theorem det_sub_left (u v w : ℤ × ℤ) : det (u - v) w = det u w - det v w := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-- `det` of a difference in the second vector. -/
theorem det_sub_right (u v w : ℤ × ℤ) : det u (v - w) = det u v - det u w := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-- `det` changes sign when the second vector is negated. -/
theorem det_neg_right (v w : ℤ × ℤ) : det v (-w) = -det v w := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

/-- `det` is homogeneous in the first vector. -/
theorem det_smul_left (n : ℤ) (v w : ℤ × ℤ) : det (n • v) w = n * det v w := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- `det` is homogeneous in the second vector. -/
theorem det_smul_right (n : ℤ) (v w : ℤ × ℤ) : det v (n • w) = n * det v w := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- `det v v = 0`. -/
theorem det_self (v : ℤ × ℤ) : det v v = 0 := by
  simp only [det]; ring

/-- `det` is antisymmetric. -/
theorem det_swap (v w : ℤ × ℤ) : det w v = -det v w := by
  simp only [det]; ring

/-- Vectors `v`, `w` with `det v w = ±1` are primitive. -/
theorem isCoprime_left_of_det {v w : ℤ × ℤ} (h : det v w = 1 ∨ det v w = -1) :
    IsCoprime v.1 v.2 := by
  rcases h with h | h
  · exact ⟨w.2, -w.1, by simp only [det] at h; linarith⟩
  · exact ⟨-w.2, w.1, by simp only [det] at h; linarith⟩

/-- Vectors `v`, `w` with `det v w = ±1` are primitive (second vector). -/
theorem isCoprime_right_of_det {v w : ℤ × ℤ} (h : det v w = 1 ∨ det v w = -1) :
    IsCoprime w.1 w.2 := by
  refine isCoprime_left_of_det (w := v) ?_
  rw [det_swap]; rcases h with h | h
  · right; rw [h]
  · left; rw [h]; norm_num

/-- Every integer vector is a natural multiple of a primitive one. -/
theorem exists_eq_smul_primitive (v : ℤ × ℤ) :
    ∃ (n : ℕ) (u : ℤ × ℤ), IsCoprime u.1 u.2 ∧ v = (n : ℤ) • u := by
  by_cases hv : v = 0
  · exact ⟨0, (1, 0), isCoprime_one_left, by simp [hv]⟩
  · have hg : Int.gcd v.1 v.2 ≠ 0 := by
      intro h
      rw [Int.gcd_eq_zero_iff] at h
      exact hv (Prod.ext h.1 h.2)
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left v.1 v.2
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right v.1 v.2
    refine ⟨Int.gcd v.1 v.2, (a, b), ?_, Prod.ext ?_ ?_⟩
    · have h1 : (Int.gcd v.1 v.2 : ℤ) = v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2 :=
        Int.gcd_eq_gcd_ab v.1 v.2
      have hg' : (Int.gcd v.1 v.2 : ℤ) ≠ 0 := by exact_mod_cast hg
      refine ⟨Int.gcdA v.1 v.2, Int.gcdB v.1 v.2, ?_⟩
      apply mul_left_cancel₀ hg'
      calc (Int.gcd v.1 v.2 : ℤ) * (Int.gcdA v.1 v.2 * a + Int.gcdB v.1 v.2 * b)
          = (Int.gcd v.1 v.2 * a) * Int.gcdA v.1 v.2
            + (Int.gcd v.1 v.2 * b) * Int.gcdB v.1 v.2 := by ring
        _ = (Int.gcd v.1 v.2 : ℤ) * 1 := by rw [← ha, ← hb, mul_one]; exact h1.symm
    · simpa using ha
    · simpa using hb

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K]

/-- The integer power `z ^ k` of the unit `z`, as an element of the ring. -/
def zp (z : Rˣ) (k : ℤ) : R := ((z ^ k : Rˣ) : R)

/-- `z ^ a * z ^ b = z ^ (a + b)`. -/
theorem zp_mul (z : Rˣ) (a b : ℤ) : zp z a * zp z b = zp z (a + b) := by
  simp only [zp, ← Units.val_mul, ← zpow_add]

/-- `z ^ 0 = 1`. -/
theorem zp_zero (z : Rˣ) : zp z 0 = 1 := by simp [zp]

/-- `z ^ 1 = z`. -/
theorem zp_one (z : Rˣ) : zp z 1 = z := by simp [zp]

/-- `z ^ (-1) = z⁻¹`. -/
theorem zp_neg_one (z : Rˣ) : zp z (-1) = ((z⁻¹ : Rˣ) : R) := by simp [zp]

/-- Two scalings by powers of `z` combine. -/
theorem zp_smul_smul (z : Rˣ) (a b : ℤ) (x : K) : zp z a • zp z b • x = zp z (a + b) • x := by
  rw [smul_smul, zp_mul]

/-- The Chebyshev-threaded element `(p, q)_T = T_g (c (p / g, q / g))`, `g = gcd p q`, of a
family `c` of classes of primitive curves; `T_n` is the Chebyshev polynomial with `T_0 = 2`,
`T_1 = X`, so `(0, 0)_T = 2` whatever `c (0, 0)` is. -/
noncomputable def thr (R : Type*) {K : Type*} [CommRing R] [Ring K] [Algebra R K]
    (c : ℤ × ℤ → K) (v : ℤ × ℤ) : K :=
  aeval (c (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ)))
    (Chebyshev.C R (Int.gcd v.1 v.2 : ℤ))

/-- `(0, 0)_T = 2`. -/
theorem thr_zero (c : ℤ × ℤ → K) : thr R c 0 = 2 := by
  simp [thr, map_ofNat]

/-- On a multiple `n • u` of a primitive vector the threaded element is `T_n (c u)`. -/
theorem thr_zsmul {c : ℤ × ℤ → K} (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (n : ℤ) :
    thr R c (n • u) = aeval (c u) (Chebyshev.C R n) := by
  have hgu : Int.gcd u.1 u.2 = 1 := Int.isCoprime_iff_gcd_eq_one.mp hu
  have hg : Int.gcd (n • u).1 (n • u).2 = n.natAbs := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Int.gcd_mul_left, hgu, mul_one]
  unfold thr
  rw [hg]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have habs : (n.natAbs : ℤ) = -n := by omega
    have h1 : (n • u).1 / (n.natAbs : ℤ) = (-u).1 := by
      rw [habs]; simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_neg]
      rw [Int.ediv_neg, Int.mul_ediv_cancel_left _ (by omega)]
    have h2 : (n • u).2 / (n.natAbs : ℤ) = (-u).2 := by
      rw [habs]; simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_neg]
      rw [Int.ediv_neg, Int.mul_ediv_cancel_left _ (by omega)]
    rw [h1, h2, Prod.mk.eta, hA u hu, habs, Chebyshev.C_neg]
  · subst hn
    simp [map_ofNat]
  · have habs : (n.natAbs : ℤ) = n := by omega
    have h1 : (n • u).1 / (n.natAbs : ℤ) = u.1 := by
      rw [habs]; simp only [Prod.smul_fst, smul_eq_mul]
      rw [Int.mul_ediv_cancel_left _ (by omega)]
    have h2 : (n • u).2 / (n.natAbs : ℤ) = u.2 := by
      rw [habs]; simp only [Prod.smul_snd, smul_eq_mul]
      rw [Int.mul_ediv_cancel_left _ (by omega)]
    rw [h1, h2, Prod.mk.eta, habs]

/-- At a primitive vector the threaded element is the class itself. -/
theorem thr_primitive {c : ℤ × ℤ → K} (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) : thr R c u = c u := by
  have := thr_zsmul (R := R) hA hu 1
  simpa using this

/-- `(-p, -q)_T = (p, q)_T`. -/
theorem thr_neg {c : ℤ × ℤ → K} (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    (v : ℤ × ℤ) : thr R c (-v) = thr R c v := by
  obtain ⟨n, u, hu, rfl⟩ := exists_eq_smul_primitive v
  rw [← neg_smul, thr_zsmul hA hu, thr_zsmul hA hu, Chebyshev.C_neg]

/-- The product-to-sum identity for the pair `v`, `w`. -/
def PTS (z : Rˣ) (c : ℤ × ℤ → K) (v w : ℤ × ℤ) : Prop :=
  thr R c v * thr R c w
    = zp z (det v w) • thr R c (v + w) + zp z (-det v w) • thr R c (v - w)

/-- The identity for `(v, -w)` gives the identity for `(v, w)`. -/
theorem pts_of_neg_right {z : Rˣ} {c : ℤ × ℤ → K}
    (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v) {v w : ℤ × ℤ}
    (h : PTS z c v (-w)) : PTS z c v w := by
  unfold PTS at h ⊢
  rw [thr_neg hA, det_neg_right, neg_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  rw [h, add_comm]

/-- Parallel vectors: the identity is `T_m T_n = T_(m+n) + T_(m-n)`. -/
theorem pts_of_det_eq_zero {z : Rˣ} {c : ℤ × ℤ → K}
    (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v) {v w : ℤ × ℤ}
    (h : det v w = 0) : PTS z c v w := by
  have key : ∃ (u : ℤ × ℤ) (m n : ℤ), IsCoprime u.1 u.2 ∧ v = m • u ∧ w = n • u := by
    obtain ⟨m, u, hu, rfl⟩ := exists_eq_smul_primitive v
    by_cases hm : m = 0
    · subst hm
      obtain ⟨n, u', hu', rfl⟩ := exists_eq_smul_primitive w
      exact ⟨u', 0, n, hu', by simp, rfl⟩
    · have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
      rw [det_smul_left] at h
      have h0 : det u w = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hm'
        · exact h
      obtain ⟨a, b, hab⟩ := hu
      refine ⟨u, m, a * w.1 + b * w.2, ⟨a, b, hab⟩, rfl, Prod.ext ?_ ?_⟩
      · simp only [det] at h0
        simp only [Prod.smul_fst, smul_eq_mul]
        linear_combination (-w.1) * hab - b * h0
      · simp only [det] at h0
        simp only [Prod.smul_snd, smul_eq_mul]
        linear_combination (-w.2) * hab + a * h0
  obtain ⟨u, m, n, hu, rfl, rfl⟩ := key
  unfold PTS
  rw [h, neg_zero, zp_zero, one_smul, one_smul, ← add_smul, ← sub_smul, thr_zsmul hA hu,
    thr_zsmul hA hu, thr_zsmul hA hu, thr_zsmul hA hu, ← map_mul, Chebyshev.C_mul_C, map_add]

/-- Chebyshev recursion `T_m = X * T_(m - 1) - T_(m - 2)` for threaded elements. -/
theorem thr_zsmul_rec_left {c : ℤ × ℤ → K}
    (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (m : ℤ) :
    thr R c (m • u) = thr R c u * thr R c ((m - 1) • u) - thr R c ((m - 2) • u) := by
  rw [thr_zsmul hA hu, thr_zsmul hA hu, thr_zsmul hA hu, thr_primitive hA hu, Chebyshev.C_eq R m,
    map_sub, map_mul, aeval_X]

/-- Chebyshev recursion `T_m = T_(m - 1) * X - T_(m - 2)` for threaded elements. -/
theorem thr_zsmul_rec_right {c : ℤ × ℤ → K}
    (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (m : ℤ) :
    thr R c (m • u) = thr R c ((m - 1) • u) * thr R c u - thr R c ((m - 2) • u) := by
  rw [thr_zsmul hA hu, thr_zsmul hA hu, thr_zsmul hA hu, thr_primitive hA hu, Chebyshev.C_eq R m,
    map_sub, mul_comm, map_mul, aeval_X]

/-- Chebyshev step on the left factor. -/
theorem pts_smul_left {z : Rˣ} {c : ℤ × ℤ → K}
    (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    {u w : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (m : ℤ)
    (h1 : PTS z c ((m - 1) • u) w) (h2 : PTS z c ((m - 2) • u) w)
    (h3 : PTS z c u ((m - 1) • u + w)) (h4 : PTS z c u ((m - 1) • u - w)) :
    PTS z c (m • u) w := by
  unfold PTS at *
  have e3 : det u ((m - 1) • u + w) = det u w := by
    rw [det_add_right, det_smul_right, det_self, mul_zero, zero_add]
  have e4 : det u ((m - 1) • u - w) = -det u w := by
    rw [det_sub_right, det_smul_right, det_self, mul_zero, zero_sub]
  have v3a : u + ((m - 1) • u + w) = m • u + w := by module
  have v3b : u - ((m - 1) • u + w) = -((m - 2) • u + w) := by module
  have v4a : u + ((m - 1) • u - w) = m • u - w := by module
  have v4b : u - ((m - 1) • u - w) = -((m - 2) • u - w) := by module
  rw [e3, v3a, v3b, thr_neg hA] at h3
  rw [e4, v4a, v4b, thr_neg hA, neg_neg] at h4
  rw [det_smul_left] at h1 h2 ⊢
  rw [thr_zsmul_rec_left hA hu, sub_mul, mul_assoc, h1, h2, mul_add, Algebra.mul_smul_comm,
    Algebra.mul_smul_comm, h3, h4]
  simp only [smul_add, zp_smul_smul]
  have x1 : (m - 1) * det u w + det u w = m * det u w := by ring
  have x2 : (m - 1) * det u w + -det u w = (m - 2) * det u w := by ring
  have x3 : -((m - 1) * det u w) + -det u w = -(m * det u w) := by ring
  have x4 : -((m - 1) * det u w) + det u w = -((m - 2) * det u w) := by ring
  rw [x1, x2, x3, x4]
  abel

/-- Chebyshev step on the right factor. -/
theorem pts_smul_right {z : Rˣ} {c : ℤ × ℤ → K}
    (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    {v u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (n : ℤ)
    (h1 : PTS z c v ((n - 1) • u)) (h2 : PTS z c v ((n - 2) • u))
    (h3 : PTS z c (v + (n - 1) • u) u) (h4 : PTS z c (v - (n - 1) • u) u) :
    PTS z c v (n • u) := by
  unfold PTS at *
  have e3 : det (v + (n - 1) • u) u = det v u := by
    rw [det_add_left, det_smul_left, det_self, mul_zero, add_zero]
  have e4 : det (v - (n - 1) • u) u = det v u := by
    rw [det_sub_left, det_smul_left, det_self, mul_zero, sub_zero]
  have v3a : v + (n - 1) • u + u = v + n • u := by module
  have v3b : v + (n - 1) • u - u = v + (n - 2) • u := by module
  have v4a : v - (n - 1) • u + u = v - (n - 2) • u := by module
  have v4b : v - (n - 1) • u - u = v - n • u := by module
  rw [e3, v3a, v3b] at h3
  rw [e4, v4a, v4b] at h4
  rw [det_smul_right] at h1 h2 ⊢
  rw [thr_zsmul_rec_right hA hu, mul_sub, ← mul_assoc, h1, h2, add_mul, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, h3, h4]
  simp only [smul_add, zp_smul_smul]
  have x1 : (n - 1) * det v u + det v u = n * det v u := by ring
  have x2 : (n - 1) * det v u + -det v u = (n - 2) * det v u := by ring
  have x3 : -((n - 1) * det v u) + -det v u = -(n * det v u) := by ring
  have x4 : -((n - 1) * det v u) + det v u = -((n - 2) * det v u) := by ring
  rw [x1, x2, x3, x4]
  abel

/-- Primitive vectors with determinant `-2` are `u + u'`, `u - u'` with `det u u' = 1`. -/
theorem exists_half_of_det_eq_neg_two {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2)
    (hw : IsCoprime w.1 w.2) (h : det v w = -2) :
    ∃ u u' : ℤ × ℤ, v = u + u' ∧ w = u - u' ∧ det u u' = 1 := by
  obtain ⟨a, b, hab⟩ := hv
  obtain ⟨a', b', hab'⟩ := hw
  simp only [det] at h
  have key : ∀ x y x' y' p q p' q' : ZMod 2, p * x + q * y = 1 → p' * x' + q' * y' = 1 →
      x * y' - y * x' = 0 → x = x' ∧ y = y' := by decide
  have h1 : ((a : ZMod 2)) * (v.1 : ZMod 2) + (b : ZMod 2) * (v.2 : ZMod 2) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) hab
  have h2 : ((a' : ZMod 2)) * (w.1 : ZMod 2) + (b' : ZMod 2) * (w.2 : ZMod 2) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) hab'
  have h3 : (v.1 : ZMod 2) * (w.2 : ZMod 2) - (v.2 : ZMod 2) * (w.1 : ZMod 2) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at this
    rw [this]
    decide
  obtain ⟨k1, k2⟩ := key _ _ _ _ _ _ _ _ h1 h2 h3
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at k1 k2
  obtain ⟨s, hs⟩ := k1
  obtain ⟨t, ht⟩ := k2
  push_cast at hs ht
  refine ⟨(v.1 + s, v.2 + t), (-s, -t), Prod.ext ?_ ?_, Prod.ext ?_ ?_, ?_⟩
  · simp
  · simp
  · simp only [Prod.fst_sub]; linarith
  · simp only [Prod.snd_sub]; linarith
  · simp only [det]
    have hs' : w.1 = v.1 + 2 * s := by linarith
    have ht' : w.2 = v.2 + 2 * t := by linarith
    rw [hs', ht'] at h
    linarith

/-- Frohman–Gelca, Lemma 1: a primitive `v` with `det v w ≥ 3`, `w` primitive, splits as
`a + b` with `det a b = ±1`, `0 < det a w` and `det a w + 2 ≤ det v w`. -/
theorem exists_decomposition {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hw : IsCoprime w.1 w.2)
    (h : 3 ≤ det v w) :
    ∃ a b : ℤ × ℤ, a + b = v ∧ (det a b = 1 ∨ det a b = -1) ∧ 0 < det a w ∧
      det a w + 2 ≤ det v w := by
  obtain ⟨x, y, hxy⟩ := hw
  obtain ⟨a', b', hab'⟩ := hv
  set D := det v w with hD
  -- `w' = (y, -x)` has `det w' w = 1`; `q = det w' v`
  set q : ℤ := y * v.2 + x * v.1 with hq
  have hcop : IsCoprime D q := by
    refine ⟨a' * y - b' * x, a' * w.1 + b' * w.2, ?_⟩
    simp only [hD, hq, det]
    linear_combination (x * w.1 + y * w.2) * hab' + hxy
  obtain ⟨s, t, hst⟩ := hcop
  set u : ℤ := t % D with hu
  have hDpos : 0 < D := by omega
  have hu0 : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have hu1 : u < D := Int.emod_lt_of_pos _ hDpos
  have htu : t = D * (t / D) + u := (Int.mul_ediv_add_emod t D).symm
  -- `u * q - X * D = 1`
  set X : ℤ := -(s + (t / D) * q) with hX
  have hrel : u * q - X * D = 1 := by
    rw [hX]
    have : u = t - D * (t / D) := by linarith
    rw [this]
    linear_combination hst
  have hune : u ≠ 0 := by
    intro h0
    rw [h0] at hrel
    have : D ∣ 1 := ⟨-X, by linarith⟩
    have := Int.le_of_dvd one_pos this
    omega
  have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hune)
  set a : ℤ × ℤ := (u * y + X * w.1, -(u * x) + X * w.2) with ha
  have hdaw : det a w = u := by
    simp only [ha, det]
    linear_combination u * hxy
  have hdav : det a v = 1 := by
    simp only [ha, det]
    simp only [hD, hq, det] at hrel
    linear_combination hrel
  by_cases hcase : u + 2 ≤ D
  · refine ⟨a, v - a, by abel, Or.inl ?_, ?_, ?_⟩
    · rw [det_sub_right, det_self, sub_zero, hdav]
    · rw [hdaw]; exact hupos
    · rw [hdaw]; exact hcase
  · refine ⟨v - a, a, by abel, Or.inr ?_, ?_, ?_⟩
    · rw [det_sub_left, det_self, sub_zero, det_swap, hdav]
    · rw [det_sub_left, hdaw, ← hD]; omega
    · rw [det_sub_left, hdaw, ← hD]; omega

/-- The computation in Case 1 of Frohman–Gelca's proof, with the curves replaced by
arbitrary elements of an algebra. -/
theorem primitive_step (z : Rˣ) (δ α β : ℤ) {xa xb xw P0 Pm Q1 Q2 P1 P2 P3 P4 : K}
    (Fab : xa * xb = zp z δ • P0 + zp z (-δ) • Pm)
    (Fbw : xb * xw = zp z β • Q1 + zp z (-β) • Q2)
    (F1 : xa * Q1 = zp z (δ + α) • P1 + zp z (-(δ + α)) • P2)
    (F2 : xa * Q2 = zp z (δ - α) • P3 + zp z (-(δ - α)) • P4)
    (F3 : Pm * xw = zp z (α - β) • P4 + zp z (-(α - β)) • P2) :
    P0 * xw = zp z (α + β) • P1 + zp z (-(α + β)) • P3 := by
  have h0 : P0 = zp z (-δ) • (xa * xb) - zp z (-δ + -δ) • Pm := by
    rw [Fab, smul_add, zp_smul_smul, zp_smul_smul, neg_add_cancel, zp_zero, one_smul]
    abel
  rw [h0, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc, Fbw, mul_add,
    Algebra.mul_smul_comm, Algebra.mul_smul_comm, F1, F2, F3]
  simp only [smul_add, zp_smul_smul]
  have y1 : -δ + (β + (δ + α)) = α + β := by ring
  have y2 : -δ + (β + -(δ + α)) = -δ + -δ + -(α - β) := by ring
  have y3 : -δ + (-β + (δ - α)) = -(α + β) := by ring
  have y4 : -δ + (-β + -(δ - α)) = -δ + -δ + (α - β) := by ring
  rw [y1, y2, y3, y4]
  abel

/-- Absolute values: `|k| < |k'|` gives `|k * e| < |k' * e|` for `e ≠ 0`. -/
theorem natAbs_mul_lt {k k' e : ℤ} (he : e ≠ 0) (hk : k.natAbs < k'.natAbs) :
    (k * e).natAbs < (k' * e).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.mul_lt_mul_of_pos_right hk (Int.natAbs_pos.mpr he)

section main

variable {z : Rˣ} {c : ℤ × ℤ → K}

/-- Primitive vectors with positive determinant, given the identity for all pairs of smaller
determinant. -/
theorem pts_primitive_pos (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    (hB : ∀ v w : ℤ × ℤ, det v w = 1 →
      c v * c w = zp z 1 • c (v + w) + zp z (-1) • c (v - w))
    (hC : ∀ u u' : ℤ × ℤ, det u u' = 1 →
      c (u + u') * c (u - u') = zp z (-2) • (c u ^ 2 - 2) + zp z 2 • (c u' ^ 2 - 2))
    {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hw : IsCoprime w.1 w.2) (hD : 0 < det v w)
    (IH : ∀ v' w' : ℤ × ℤ, (det v' w').natAbs < (det v w).natAbs → PTS z c v' w') :
    PTS z c v w := by
  have hnw : IsCoprime (-w).1 (-w).2 := by
    obtain ⟨a, b, hab⟩ := hw
    exact ⟨-a, -b, by simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩
  rcases (show det v w = 1 ∨ det v w = 2 ∨ 3 ≤ det v w by omega) with h1 | h2 | h3
  · -- one crossing
    unfold PTS
    have p1 : IsCoprime (v + w).1 (v + w).2 :=
      isCoprime_right_of_det (v := v) (by rw [det_add_right, det_self, zero_add]; exact Or.inl h1)
    have p2 : IsCoprime (v - w).1 (v - w).2 :=
      isCoprime_right_of_det (v := v)
        (by rw [det_sub_right, det_self, zero_sub, h1]; exact Or.inr rfl)
    rw [thr_primitive hA hv, thr_primitive hA hw, thr_primitive hA p1, thr_primitive hA p2, h1]
    exact hB v w h1
  · -- two crossings
    apply pts_of_neg_right hA
    have h2' : det v (-w) = -2 := by rw [det_neg_right, h2]
    obtain ⟨u, u', rfl, huw, hdet⟩ := exists_half_of_det_eq_neg_two hv hnw h2'
    unfold PTS
    rw [h2', huw]
    have e1 : u + u' + (u - u') = (2 : ℤ) • u := by module
    have e2 : u + u' - (u - u') = (2 : ℤ) • u' := by module
    have pu : IsCoprime u.1 u.2 := isCoprime_left_of_det (Or.inl hdet)
    have pu' : IsCoprime u'.1 u'.2 := isCoprime_right_of_det (Or.inl hdet)
    rw [e1, e2, thr_primitive hA hv, ← huw, thr_primitive hA hnw, thr_zsmul hA pu,
      thr_zsmul hA pu', huw, hC u u' hdet, Chebyshev.C_two]
    simp [map_ofNat]
  · -- at least three crossings: Frohman–Gelca, Lemma 1
    obtain ⟨a, b, rfl, hδ, hα0, hα1⟩ := exists_decomposition hv hw h3
    rw [det_add_left] at hα1 h3 IH
    have hsplit : det (a + b) w = det a w + det b w := det_add_left a b w
    have Fab : PTS z c a b := IH a b (by rcases hδ with h | h <;> rw [h] <;> omega)
    have Fbw : PTS z c b w := IH b w (by omega)
    have F1 : PTS z c a (b + w) := IH a (b + w) (by
      rw [det_add_right]; rcases hδ with h | h <;> rw [h] <;> omega)
    have F2 : PTS z c a (b - w) := IH a (b - w) (by
      rw [det_sub_right]; rcases hδ with h | h <;> rw [h] <;> omega)
    have F3 : PTS z c (a - b) w := IH (a - b) w (by rw [det_sub_left]; omega)
    unfold PTS at Fab Fbw F1 F2 F3 ⊢
    rw [det_add_right] at F1
    rw [det_sub_right] at F2
    rw [det_sub_left] at F3
    have v1 : a + (b + w) = a + b + w := by abel
    have v2 : a - (b + w) = a - b - w := by abel
    have v3 : a + (b - w) = a + b - w := by abel
    have v4 : a - (b - w) = a - b + w := by abel
    rw [v1, v2] at F1
    rw [v3, v4] at F2
    rw [hsplit]
    exact primitive_step z (det a b) (det a w) (det b w) Fab Fbw F1 F2 F3

/-- **Abstract Frohman–Gelca product-to-sum formula**, in terms of the helper `PTS`. -/
theorem pts_all (hA : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → c (-v) = c v)
    (hB : ∀ v w : ℤ × ℤ, det v w = 1 →
      c v * c w = zp z 1 • c (v + w) + zp z (-1) • c (v - w))
    (hC : ∀ u u' : ℤ × ℤ, det u u' = 1 →
      c (u + u') * c (u - u') = zp z (-2) • (c u ^ 2 - 2) + zp z 2 • (c u' ^ 2 - 2))
    (v w : ℤ × ℤ) : PTS z c v w := by
  suffices H : ∀ d : ℕ, ∀ v w : ℤ × ℤ, (det v w).natAbs = d → PTS z c v w from H _ v w rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro v w hd
  have IH' : ∀ v' w' : ℤ × ℤ, (det v' w').natAbs < (det v w).natAbs → PTS z c v' w' :=
    fun v' w' h => IH _ (hd ▸ h) v' w' rfl
  by_cases h0 : det v w = 0
  · exact pts_of_det_eq_zero hA h0
  obtain ⟨m, v', hv', rfl⟩ := exists_eq_smul_primitive v
  obtain ⟨n, w', hw', rfl⟩ := exists_eq_smul_primitive w
  by_cases hm : 2 ≤ m
  · -- Chebyshev recursion in the first factor
    have he : det v' ((n : ℤ) • w') ≠ 0 := by
      intro h; apply h0; rw [det_smul_left, h, mul_zero]
    rw [det_smul_left] at IH'
    apply pts_smul_left hA hv' <;> apply IH'
    · rw [det_smul_left]; exact natAbs_mul_lt he (by omega)
    · rw [det_smul_left]; exact natAbs_mul_lt he (by omega)
    · rw [det_add_right, det_smul_right, det_self, mul_zero, zero_add]
      have := natAbs_mul_lt (k := 1) (k' := m) he (by omega)
      rwa [one_mul] at this
    · rw [det_sub_right, det_smul_right, det_self, mul_zero, zero_sub, Int.natAbs_neg]
      have := natAbs_mul_lt (k := 1) (k' := m) he (by omega)
      rwa [one_mul] at this
  by_cases hn : 2 ≤ n
  · -- Chebyshev recursion in the second factor
    have he : det ((m : ℤ) • v') w' ≠ 0 := by
      intro h; apply h0; rw [det_smul_right, h, mul_zero]
    rw [det_smul_right] at IH'
    apply pts_smul_right hA hw' <;> apply IH'
    · rw [det_smul_right]; exact natAbs_mul_lt he (by omega)
    · rw [det_smul_right]; exact natAbs_mul_lt he (by omega)
    · rw [det_add_left, det_smul_left (n - 1 : ℤ), det_self, mul_zero, add_zero]
      have := natAbs_mul_lt (k := 1) (k' := n) he (by omega)
      rwa [one_mul] at this
    · rw [det_sub_left, det_smul_left (n - 1 : ℤ), det_self, mul_zero, sub_zero]
      have := natAbs_mul_lt (k := 1) (k' := n) he (by omega)
      rwa [one_mul] at this
  -- both primitive
  have hm1 : m = 1 := by
    have : m ≠ 0 := by rintro rfl; apply h0; simp [det]
    omega
  have hn1 : n = 1 := by
    have : n ≠ 0 := by rintro rfl; apply h0; simp [det]
    omega
  subst hm1 hn1
  simp only [Nat.cast_one, one_smul] at h0 IH' ⊢
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · apply pts_of_neg_right hA
    have hnw : IsCoprime (-w').1 (-w').2 := by
      obtain ⟨a, b, hab⟩ := hw'
      exact ⟨-a, -b, by simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩
    apply pts_primitive_pos hA hB hC hv' hnw (by rw [det_neg_right]; omega)
    intro v'' w'' h
    apply IH'
    rwa [det_neg_right, Int.natAbs_neg] at h
  · exact pts_primitive_pos hA hB hC hv' hw' hpos IH'

end main

/-- **Abstract Frohman–Gelca product-to-sum formula** (Frohman–Gelca, Theorem 1). Let `K` be an
algebra over a commutative ring `R`, `z` a unit of `R` and `c : ℤ × ℤ → K` a family with
`c (-p, -q) = c (p, q)` at coprime pairs, the one-crossing resolution `hB` and the two-crossing
resolution `hC` for pairs of determinant `1`. Then the threaded elements
`thr R c (p, q) = T_(gcd p q) (c (p / gcd p q, q / gcd p q))` satisfy the product-to-sum
formula for all integers `p`, `q`, `r`, `s`. -/
theorem product_to_sum (z : Rˣ) (c : ℤ × ℤ → K)
    (hA : ∀ p q : ℤ, IsCoprime p q → c (-p, -q) = c (p, q))
    (hB : ∀ p q r s : ℤ, p * s - q * r = 1 →
      c (p, q) * c (r, s) = (z : R) • c (p + r, q + s) + ((z⁻¹ : Rˣ) : R) • c (p - r, q - s))
    (hC : ∀ p q r s : ℤ, p * s - q * r = 1 →
      c (p + r, q + s) * c (p - r, q - s) = ((z ^ (-2 : ℤ) : Rˣ) : R) • (c (p, q) ^ 2 - 2)
        + ((z ^ (2 : ℤ) : Rˣ) : R) • (c (r, s) ^ 2 - 2))
    (p q r s : ℤ) :
    thr R c (p, q) * thr R c (r, s)
      = ((z ^ (p * s - q * r) : Rˣ) : R) • thr R c (p + r, q + s)
        + ((z ^ (-(p * s - q * r)) : Rˣ) : R) • thr R c (p - r, q - s) := by
  refine pts_all (z := z) (c := c) (fun v hv => hA v.1 v.2 hv) (fun v w h => ?_)
    (fun u u' h => ?_) (p, q) (r, s)
  · rw [zp_one, zp_neg_one]
    exact hB v.1 v.2 w.1 w.2 h
  · exact hC u.1 u.2 u'.1 u'.2 h

end TorusProductToSum
end Skein
