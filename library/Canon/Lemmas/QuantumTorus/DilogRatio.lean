import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite quantum dilogarithm ratios

For a unit `q` of a commutative ring `K` and an element `x` of a `K`-algebra `D`, the products
`(1 + q x)(1 + q³ x) ⋯ (1 + q^(2n-1) x)` and, when `D` is a division ring, their extension
`dilogRatio q x s` to all integers `s`. These are the ratios `Ψ(x) / Ψ(q^(2s) x)` of the formal
product `Ψ(x) = (1 + q x)(1 + q³ x) ⋯`, which govern the coordinate changes of quantum tori under
a flip (quantum mutation).
-/

namespace Skein

variable {K : Type*} [CommRing K]

section Ring

variable {D : Type*} [Ring D] [Algebra K D]

/-- The factor `1 + q ^ (2 * a + 1) • x`. -/
def dilogFactor (q : Kˣ) (x : D) (a : ℤ) : D :=
  1 + ((q ^ (2 * a + 1) : Kˣ) : K) • x

/-- The product `(1 + q x)(1 + q³ x) ⋯ (1 + q^(2n-1) x)` of the first `n` factors. -/
def dilogPoly (q : Kˣ) (x : D) : ℕ → D
  | 0 => 1
  | n + 1 => dilogPoly q x n * dilogFactor q x n

/-- The empty product is `1`. -/
theorem dilogPoly_zero (q : Kˣ) (x : D) : dilogPoly q x 0 = 1 := rfl

/-- Adding one factor on the right. -/
theorem dilogPoly_succ (q : Kˣ) (x : D) (n : ℕ) :
    dilogPoly q x (n + 1) = dilogPoly q x n * dilogFactor q x n := rfl

/-- The first factor is `1 + q x`. -/
theorem dilogPoly_one (q : Kˣ) (x : D) : dilogPoly q x 1 = 1 + (q : K) • x := by
  simp [dilogPoly, dilogFactor]

/-- The product of the first `n` factors as the ordered product of the list of the factors
`1 + q ^ (2 k + 1) x`, `k = 0, …, n - 1`. -/
theorem dilogPoly_eq_prod_range (q : Kˣ) (x : D) (n : ℕ) :
    dilogPoly q x n = ((List.range n).map fun k : ℕ => 1 + (q : K) ^ (2 * k + 1) • x).prod := by
  induction n with
  | zero => simp [dilogPoly]
  | succ n ih =>
    rw [dilogPoly_succ, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    have h : dilogFactor q x (n : ℤ) = 1 + (q : K) ^ (2 * n + 1) • x := by
      unfold dilogFactor
      have h : (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [h]

/-- Rescaling `x` by `q ^ (2 * m)` shifts the index of a factor by `m`. -/
theorem dilogFactor_smul (q : Kˣ) (x : D) (m a : ℤ) :
    dilogFactor q (((q ^ (2 * m) : Kˣ) : K) • x) a = dilogFactor q x (m + a) := by
  unfold dilogFactor
  rw [smul_smul, ← Units.val_mul, ← zpow_add]
  congr 4
  ring

/-- Splitting the product of `m + n` factors after the first `m`. -/
theorem dilogPoly_add (q : Kˣ) (x : D) (m n : ℕ) :
    dilogPoly q x (m + n) =
      dilogPoly q x m * dilogPoly q (((q ^ (2 * (m : ℤ)) : Kˣ) : K) • x) n := by
  induction n with
  | zero => simp [dilogPoly]
  | succ n ih =>
    rw [← add_assoc, dilogPoly_succ, ih, dilogPoly_succ, dilogFactor_smul, mul_assoc]
    push_cast
    rfl

/-- A ring homomorphism commuting with the scalars maps factors to factors. -/
theorem map_dilogFactor {E : Type*} [Ring E] [Algebra K E] (f : D →ₐ[K] E) (q : Kˣ) (x : D)
    (a : ℤ) : f (dilogFactor q x a) = dilogFactor q (f x) a := by
  simp [dilogFactor]

/-- A ring homomorphism commuting with the scalars maps the products to the products. -/
theorem map_dilogPoly {E : Type*} [Ring E] [Algebra K E] (f : D →ₐ[K] E) (q : Kˣ) (x : D)
    (n : ℕ) : f (dilogPoly q x n) = dilogPoly q (f x) n := by
  induction n with
  | zero => simp [dilogPoly]
  | succ n ih => rw [dilogPoly_succ, map_mul, ih, map_dilogFactor, dilogPoly_succ]

/-- If `g x = q ^ (2 m) x g`, then moving `g` across a factor rescales `x`. -/
theorem mul_dilogFactor_of_comm {q : Kˣ} {x g : D} {m : ℤ}
    (h : g * x = (((q ^ (2 * m) : Kˣ) : K) • x) * g) (a : ℤ) :
    g * dilogFactor q x a = dilogFactor q (((q ^ (2 * m) : Kˣ) : K) • x) a * g := by
  unfold dilogFactor
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h]

/-- If `g x = q ^ (2 m) x g`, then moving `g` across the product rescales `x`. -/
theorem mul_dilogPoly_of_comm {q : Kˣ} {x g : D} {m : ℤ}
    (h : g * x = (((q ^ (2 * m) : Kˣ) : K) • x) * g) (n : ℕ) :
    g * dilogPoly q x n = dilogPoly q (((q ^ (2 * m) : Kˣ) : K) • x) n * g := by
  induction n with
  | zero => simp [dilogPoly]
  | succ n ih =>
    rw [dilogPoly_succ, ← mul_assoc, ih, mul_assoc, mul_dilogFactor_of_comm h, ← mul_assoc,
      dilogPoly_succ]

end Ring

section DivisionRing

variable {D : Type*} [DivisionRing D] [Algebra K D]

/-- The finite dilogarithm ratio: `(1 + q x)(1 + q³ x) ⋯ (1 + q^(2s-1) x)` for `s ≥ 0` and the
inverse of `(1 + q⁻¹ x)(1 + q⁻³ x) ⋯ (1 + q^(2s+1) x)` for `s < 0`. -/
noncomputable def dilogRatio (q : Kˣ) (x : D) (s : ℤ) : D :=
  if 0 ≤ s then dilogPoly q x s.toNat
  else (dilogPoly q (((q ^ (2 * s) : Kˣ) : K) • x) (-s).toNat)⁻¹

/-- On natural numbers the ratio is the product of the first factors. -/
theorem dilogRatio_natCast (q : Kˣ) (x : D) (n : ℕ) : dilogRatio q x n = dilogPoly q x n := by
  simp [dilogRatio]

/-- The ratio at `0` is `1`. -/
theorem dilogRatio_zero (q : Kˣ) (x : D) : dilogRatio q x 0 = 1 := by
  simp [dilogRatio, dilogPoly]

/-- The ratio at `1` is `1 + q x`. -/
theorem dilogRatio_one (q : Kˣ) (x : D) : dilogRatio q x 1 = 1 + (q : K) • x := by
  simpa using (dilogRatio_natCast q x 1).trans (dilogPoly_one q x)

/-- On negative integers the ratio is the inverse of a product of factors. -/
theorem dilogRatio_neg_natCast (q : Kˣ) (x : D) (n : ℕ) :
    dilogRatio q x (-(n : ℤ)) =
      (dilogPoly q (((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x) n)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dilogRatio, dilogPoly]
  · have h : ¬ (0 : ℤ) ≤ -(n : ℤ) := by
      have : (0 : ℤ) < n := by exact_mod_cast hn
      linarith
    unfold dilogRatio
    rw [if_neg h, neg_neg, Int.toNat_natCast]

/-- The ratio at `-1` is the inverse of `1 + q⁻¹ x`. -/
theorem dilogRatio_neg_one (q : Kˣ) (x : D) :
    dilogRatio q x (-1) = (1 + ((q⁻¹ : Kˣ) : K) • x)⁻¹ := by
  have h := dilogRatio_neg_natCast q x 1
  rw [Nat.cast_one] at h
  rw [h, dilogPoly_one, smul_smul, ← Units.val_mul]
  congr 4
  rw [← zpow_one_add]
  norm_num

/-- Rescaling `x` by `q ^ (2 m)` keeps the factors non-zero. -/
theorem dilogFactor_smul_ne_zero {q : Kˣ} {x : D} (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0)
    (m a : ℤ) : dilogFactor q (((q ^ (2 * m) : Kˣ) : K) • x) a ≠ 0 := by
  rw [dilogFactor_smul]
  exact hx _

/-- Products of non-zero factors are non-zero. -/
theorem dilogPoly_ne_zero {q : Kˣ} {x : D} (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0) (n : ℕ) :
    dilogPoly q x n ≠ 0 := by
  induction n with
  | zero => simp [dilogPoly]
  | succ n ih => exact mul_ne_zero ih (hx n)

/-- The recursion of the ratios: passing from `s` to `s + 1` multiplies by `1 + q^(2s+1) x`. -/
theorem dilogRatio_add_one {q : Kˣ} {x : D} (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0) (s : ℤ) :
    dilogRatio q x (s + 1) = dilogRatio q x s * dilogFactor q x s := by
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    have : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, dilogRatio_natCast, dilogRatio_natCast, dilogPoly_succ]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = -((n + 1 : ℕ) : ℤ) := by
      refine ⟨(-s - 1).toNat, ?_⟩
      have : 0 ≤ -s - 1 := by linarith
      push_cast
      rw [Int.toNat_of_nonneg this]
      ring
    have h1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    rw [h1, dilogRatio_neg_natCast, dilogRatio_neg_natCast]
    set y : D := ((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x with hy
    have h2 : dilogPoly q y (n + 1) =
        dilogFactor q x (-((n + 1 : ℕ) : ℤ)) *
          dilogPoly q (((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x) n := by
      have h0 : dilogPoly q y (n + 1) = dilogPoly q y (1 + n) := by rw [add_comm]
      rw [h0, dilogPoly_add q y 1 n, dilogPoly_succ, dilogPoly_zero, one_mul, hy,
        dilogFactor_smul, Nat.cast_zero, add_zero, smul_smul, ← Units.val_mul, ← zpow_add]
      congr 5
      push_cast
      ring
    rw [h2, mul_inv_rev, inv_mul_cancel_right₀ (hx _)]

/-- The cocycle identity of the ratios: `F_(s+t)(x) = F_s(x) F_t(q^(2s) x)`. -/
theorem dilogRatio_add {q : Kˣ} {x : D} (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0) (s t : ℤ) :
    dilogRatio q x (s + t) =
      dilogRatio q x s * dilogRatio q (((q ^ (2 * s) : Kˣ) : K) • x) t := by
  have hy := dilogFactor_smul_ne_zero hx s
  induction t using Int.induction_on with
  | zero => simp [dilogRatio_zero]
  | succ t ih =>
    rw [← add_assoc, dilogRatio_add_one hx, ih, dilogRatio_add_one hy, dilogFactor_smul,
      mul_assoc]
  | pred t ih =>
    have e1 : s + (-(t : ℤ) - 1) + 1 = s + -(t : ℤ) := by ring
    have e2 : (-(t : ℤ) - 1) + 1 = -(t : ℤ) := by ring
    have h1 := dilogRatio_add_one hx (s + (-(t : ℤ) - 1))
    have h2 := dilogRatio_add_one hy (-(t : ℤ) - 1)
    rw [e1] at h1
    rw [e2, dilogFactor_smul] at h2
    rw [h1, h2, ← mul_assoc] at ih
    exact mul_right_cancel₀ (hx _) ih

/-- Twisted commutation: if `g x = q ^ (2 m) x g`, then `g F_t(x) = F_t(q^(2m) x) g`. -/
theorem mul_dilogRatio_of_comm {q : Kˣ} {x g : D} {m : ℤ}
    (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0)
    (h : g * x = (((q ^ (2 * m) : Kˣ) : K) • x) * g) (t : ℤ) :
    g * dilogRatio q x t = dilogRatio q (((q ^ (2 * m) : Kˣ) : K) • x) t * g := by
  have hy := dilogFactor_smul_ne_zero hx m
  induction t using Int.induction_on with
  | zero => simp [dilogRatio_zero]
  | succ t ih =>
    rw [dilogRatio_add_one hx, ← mul_assoc, ih, mul_assoc, mul_dilogFactor_of_comm h,
      ← mul_assoc, dilogRatio_add_one hy]
  | pred t ih =>
    have e2 : (-(t : ℤ) - 1) + 1 = -(t : ℤ) := by ring
    have h1 := dilogRatio_add_one hx (-(t : ℤ) - 1)
    have h2 := dilogRatio_add_one hy (-(t : ℤ) - 1)
    rw [e2] at h1 h2
    rw [h1, h2, ← mul_assoc, mul_assoc _ _ g, ← mul_dilogFactor_of_comm h, ← mul_assoc] at ih
    exact mul_right_cancel₀ (hx _) ih

/-- Twisted commutation combined with the cocycle identity: if `g x = q ^ (2 m) x g`, then
`F_m(x) g F_t(x) = F_(m+t)(x) g`. -/
theorem dilogRatio_mul_mul_dilogRatio {q : Kˣ} {x g : D} {m : ℤ}
    (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0)
    (h : g * x = (((q ^ (2 * m) : Kˣ) : K) • x) * g) (t : ℤ) :
    dilogRatio q x m * (g * dilogRatio q x t) = dilogRatio q x (m + t) * g := by
  rw [mul_dilogRatio_of_comm hx h, ← mul_assoc, ← dilogRatio_add hx]

/-- The ratios are non-zero. -/
theorem dilogRatio_ne_zero {q : Kˣ} {x : D} (hx : ∀ a : ℤ, dilogFactor q x a ≠ 0) (s : ℤ) :
    dilogRatio q x s ≠ 0 := by
  intro h0
  have h := dilogRatio_add hx s (-s)
  rw [add_neg_cancel, dilogRatio_zero, h0, zero_mul] at h
  exact one_ne_zero h

end DivisionRing

end Skein
