/-
The tensor square of the vector representation of the h-adic quantum group in rank one.
-/
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.DividedPower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tensor squares of the vector representation of `U_h`

A representation `ρ` of `QuantumGroup.UhB k C t` on `k⟦X⟧²` in which `E_i`, `F_i`, `H_i` act by
the matrices `!![0, 1; 0, 0]`, `!![0, 0; 1, 0]`, `!![1, 0; 0, -1]`, together with an algebra map
`Φ` from the completed tensor square to the `4 × 4` matrices with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`,
evaluates the factors of universal R-matrices.  This file computes the images of the
exponentials and `q`-exponentials that occur there; it does not depend on the R-matrices.

## Main statements

* `QuantumGroup.UhB.exists_q_pow_sub_inv_eq`: `u - u⁻¹` is a multiple of `h` for `u = q ^ n`.
* `QuantumGroup.UhB.map_qExp_smul_tmul_E_F`: the image of a `q`-exponential of a multiple of
  `E_i ⊗̂ F_i`.
* `QuantumGroup.UhB.map_exp_smul_tmul_H_H`: the image of an exponential of a multiple of
  `H_i ⊗̂ H_i`.
* `QuantumGroup.UhB.vector_intertwine_E`, `QuantumGroup.UhB.vector_intertwine_F`: the matrix
  `(1 + (x² - y²) E ⊗ F) diag (x, y, y, x)` intertwines the two coproducts of `E` and of `F` in
  the vector representation.
* `QuantumGroup.UhB.vector_intertwine_op_E`, `QuantumGroup.UhB.vector_intertwine_op_F`: so does
  the matrix `diag (x, y, y, x) (1 + (x² - y²) F ⊗ E)`, for the other action of `K`.
* `QuantumGroup.UhB.vector_op_mul_flip`: the second matrix is the inverse of the flip of the
  first, taken at `(y, x)`.
* `QuantumGroup.UhB.map_tensorSq_apply`: in the tensor square of the vector representation, where
  `E_i² ≠ 0` and `E_i³ = 0`, one matrix entry of the image of a sum
  `∑_n a_n • F_i^{(n)} ⊗̂ E_i^n` is `a_2 (v + v⁻¹)`.
* `QuantumGroup.UhB.map_qExp_tensorSq_apply`: there, one matrix entry of the image of a
  `q`-exponential `exp_b (c • E_i ⊗̂ F_i)` is `c² (v + v⁻¹)² / (1 + b)`.
* `QuantumGroup.UhB.map_qExp_smul_tmul_E_F_mixed`, `QuantumGroup.UhB.map_exp_smul_tmul_H_H_mixed`:
  the same two images in the product `V ⊗ (V ⊗ V)` of the vector representation and its tensor
  square, `Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`, where the two factors no longer commute.
* `QuantumGroup.UhB.coeff_q_one_zpow`: the coefficients of the powers of `q = e^h`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

section Q

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- Every power of `q = e^{t h}` has constant coefficient `1`. -/
theorem constantCoeff_q_zpow (t : k⟦X⟧) (m : ℤ) :
    constantCoeff ((q k t ^ m : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
  have h1 : constantCoeff ((q k t : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact q_coeff_zero k t
  have h := (Units.map (constantCoeff (R := k)).toMonoidHom).map_zpow (q k t) m
  have h2 : Units.map (constantCoeff (R := k)).toMonoidHom (q k t) = 1 := Units.ext h1
  rw [h2, one_zpow] at h
  exact congrArg Units.val h

/-- The numbers `(m)_p!` at the bases `p = (q ^ n) ^ (-2)`, `q = e^{t h}`, of the `q`-exponentials
of the universal R-matrix are units of `k⟦X⟧`: their constant coefficients are the factorials. -/
theorem isUnit_prod_sum_range_q_pow (t : k⟦X⟧) (n m : ℕ) :
    IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      (((q k t ^ n) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) :=
  Hadic.isUnit_prod_sum_range_pow
    (by rw [← zpow_natCast, ← zpow_mul]; exact constantCoeff_q_zpow k t _) m

/-- The difference `u - u⁻¹` is a multiple of `h` for every power `u` of `q = e^{t h}`. -/
theorem exists_q_pow_sub_inv_eq (t : k⟦X⟧) (n : ℕ) :
    ∃ c : k⟦X⟧, ((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = X * c := by
  refine X_dvd_iff.2 ?_
  have h1 := constantCoeff_q_zpow k t n
  have h2 := constantCoeff_q_zpow k t (-(n : ℤ))
  rw [zpow_natCast] at h1
  rw [zpow_neg, zpow_natCast] at h2
  rw [map_sub, h1, h2, sub_self]

/-- The square of `e^{t h d / 2}` is `(e^{t h})^d`. -/
theorem q_half_sq (t : k⟦X⟧) (d : ℕ) :
    q k (t * PowerSeries.C (algebraMap ℚ k (d / 2))) ^ 2 = q k t ^ d := by
  rw [← q_nsmul_eq, ← q_nsmul_eq]
  congr 1
  have h2 : (PowerSeries.C (algebraMap ℚ k (d / 2)) : k⟦X⟧) * 2 = (d : k⟦X⟧) := by
    rw [← map_ofNat (PowerSeries.C : k →+* k⟦X⟧) 2, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul,
      ← map_mul, div_mul_cancel₀ _ (two_ne_zero' ℚ), map_natCast, map_natCast]
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ← h2]
  ring

/-- The linear coefficient of `u - u⁻¹` for `u = q ^ n`, `q = e^{t h}`, is `2 n` times the
constant coefficient of `t`. -/
theorem coeff_one_q_pow_sub_inv (t : k⟦X⟧) (n : ℕ) :
    coeff 1 (((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) =
      2 * n * constantCoeff t := by
  have h1 := coeff_one_q_zpow t (n : ℤ)
  have h2 := coeff_one_q_zpow t (-(n : ℤ))
  rw [zpow_natCast] at h1
  rw [zpow_neg, zpow_natCast] at h2
  rw [map_sub, h1, h2]
  push_cast
  ring

/-- The constant coefficient of `u - u⁻¹` vanishes for `u = q ^ n`. -/
theorem constantCoeff_q_pow_sub_inv (t : k⟦X⟧) (n : ℕ) :
    constantCoeff (((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) = 0 := by
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k t n
  rw [hc]
  simp

/-- The sum `v + v⁻¹` is a unit of `k⟦X⟧` for every power `v` of `q = e^{t h}`. -/
theorem isUnit_q_pow_add_inv (t : k⟦X⟧) (n : ℕ) :
    IsUnit (((q k t ^ n : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ n)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  have h1 := constantCoeff_q_zpow k t n
  have h2 := constantCoeff_q_zpow k t (-(n : ℤ))
  rw [zpow_natCast] at h1
  rw [zpow_neg, zpow_natCast] at h2
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, h1, h2]
  have h : (1 + 1 : k) = algebraMap ℚ k 2 := by
    rw [map_ofNat, one_add_one_eq_two]
  rw [h]
  exact (isUnit_iff_ne_zero.2 two_ne_zero).map (algebraMap ℚ k)

/-- The coefficients of the powers of `q = e^h`: the coefficient of `h ^ n` in `q ^ m` is
`m ^ n / n!`. -/
theorem coeff_q_one_zpow (m : ℤ) (n : ℕ) :
    coeff n ((q k 1 ^ m : k⟦X⟧ˣ) : k⟦X⟧) = algebraMap ℚ k ((m : ℚ) ^ n / n.factorial) := by
  have h : (PowerSeries.C (m : k) * (X * 1) : k⟦X⟧) = (m : k) • (X : k⟦X⟧) := by
    rw [mul_one, smul_eq_C_mul]
  rw [q_zpow_val, h, ← rescale_eq_subst, coeff_rescale, coeff_exp,
    div_eq_mul_one_div ((m : ℚ) ^ n), map_mul, map_pow, map_intCast]

/-- The coefficients of the powers of `v = q ^ d`, `q = e^h`: the coefficient of `h ^ n` in
`v ^ a` is `(d a) ^ n / n!`. -/
theorem coeff_q_one_pow_pow (d a n : ℕ) :
    coeff n (((q k 1 ^ d : k⟦X⟧ˣ) : k⟦X⟧) ^ a) =
      algebraMap ℚ k (((d : ℚ) * a) ^ n / n.factorial) := by
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast, coeff_q_one_zpow]
  push_cast
  rfl

/-- The coefficients of the powers of `v⁻¹`, `v = q ^ d`, `q = e^h`: the coefficient of `h ^ n`
in `v⁻¹ ^ a` is `(-(d a)) ^ n / n!`. -/
theorem coeff_q_one_pow_inv_pow (d a n : ℕ) :
    coeff n ((((q k 1 ^ d)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ a) =
      algebraMap ℚ k ((-((d : ℚ) * a)) ^ n / n.factorial) := by
  rw [← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg,
    coeff_q_one_zpow]
  push_cast
  rfl

end Q

section Matrices

open Kronecker

variable {R : Type*} [CommRing R]

/-- The matrix `(1 + (x² - y²) E ⊗ F) diag (x, y, y, x)`, for `x y = 1`, intertwines
`E ⊗ 1 + K ⊗ E` and `1 ⊗ E + E ⊗ K`, where `K = diag (y², x²)`. -/
theorem vector_intertwine_E (x y : R) (hxy : x * y = 1) :
    ((1 + (x ^ 2 - y ^ 2) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
        Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
      ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) +
        (!![y ^ 2, 0; 0, x ^ 2] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) +
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![y ^ 2, 0; 0, x ^ 2] : Matrix (Fin 2) (Fin 2) R)) *
      ((1 + (x ^ 2 - y ^ 2) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
        Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply]
  all_goals first
    | linear_combination y * hxy
    | linear_combination (-x) * hxy
    | linear_combination (x ^ 3 - y * (x * y + 1)) * hxy
    | linear_combination x * hxy

/-- The matrix `(1 + (x² - y²) E ⊗ F) diag (x, y, y, x)`, for `x y = 1`, intertwines
`F ⊗ K⁻¹ + 1 ⊗ F` and `K⁻¹ ⊗ F + F ⊗ 1`, where `K⁻¹ = diag (x², y²)`. -/
theorem vector_intertwine_F (x y : R) (hxy : x * y = 1) :
    ((1 + (x ^ 2 - y ^ 2) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
        Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![x ^ 2, 0; 0, y ^ 2] : Matrix (Fin 2) (Fin 2) R) +
        (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)) =
    ((!![x ^ 2, 0; 0, y ^ 2] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) +
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) *
      ((1 + (x ^ 2 - y ^ 2) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
        Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply]
  all_goals first
    | linear_combination y * hxy
    | linear_combination (-x) * hxy
    | linear_combination (x ^ 3 - y * (x * y + 1)) * hxy
    | linear_combination x * hxy

/-- The matrix `(1 + c E ⊗ F) diag (x, y, y, x)` commutes with `H ⊗ 1 + 1 ⊗ H`. -/
theorem vector_intertwine_H (c x y : R) :
    ((1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
        Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
      ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) +
        (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R)) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) +
        (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) *
      ((1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
        Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply]
  all_goals ring

/-- The matrix `diag (x, y, y, x) (1 + (x² - y²) F ⊗ E)`, for `x y = 1`, intertwines
`E ⊗ 1 + K ⊗ E` and `1 ⊗ E + E ⊗ K`, where `K = diag (x², y²)`. -/
theorem vector_intertwine_op_E (x y : R) (hxy : x * y = 1) :
    ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + (x ^ 2 - y ^ 2) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) *
      ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) +
        (!![x ^ 2, 0; 0, y ^ 2] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) +
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![x ^ 2, 0; 0, y ^ 2] : Matrix (Fin 2) (Fin 2) R)) *
      ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + (x ^ 2 - y ^ 2) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply]
  all_goals first
    | linear_combination y * hxy
    | linear_combination (-x) * hxy
    | linear_combination (x ^ 3 - y * (x * y + 1)) * hxy
    | linear_combination x * hxy
    | linear_combination (-y) * hxy
    | linear_combination (-x ^ 3 + y * (x * y + 1)) * hxy

/-- The matrix `diag (x, y, y, x) (1 + (x² - y²) F ⊗ E)`, for `x y = 1`, intertwines
`F ⊗ K⁻¹ + 1 ⊗ F` and `K⁻¹ ⊗ F + F ⊗ 1`, where `K⁻¹ = diag (y², x²)`. -/
theorem vector_intertwine_op_F (x y : R) (hxy : x * y = 1) :
    ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + (x ^ 2 - y ^ 2) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) *
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![y ^ 2, 0; 0, x ^ 2] : Matrix (Fin 2) (Fin 2) R) +
        (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)) =
    ((!![y ^ 2, 0; 0, x ^ 2] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) +
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) *
      ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + (x ^ 2 - y ^ 2) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply]
  all_goals first
    | linear_combination y * hxy
    | linear_combination (-x) * hxy
    | linear_combination (x ^ 3 - y * (x * y + 1)) * hxy
    | linear_combination x * hxy
    | linear_combination (-y) * hxy
    | linear_combination (-x ^ 3 + y * (x * y + 1)) * hxy

/-- The matrix `diag (x, y, y, x) (1 + c F ⊗ E)` commutes with `H ⊗ 1 + 1 ⊗ H`. -/
theorem vector_intertwine_op_H (c x y : R) :
    ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) *
      ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) +
        (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R)) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) +
        (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) *
      ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply]
  all_goals ring

/-- The matrix `diag (x, y, y, x) (1 + (x² - y²) F ⊗ E)`, for `x y = 1`, is the inverse of the
flip of `(1 + (y² - x²) E ⊗ F) diag (y, x, x, y)`. -/
theorem vector_op_mul_flip (x y : R) (hxy : x * y = 1) :
    ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + (x ^ 2 - y ^ 2) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) *
      Matrix.reindex (Equiv.prodComm (Fin 2) (Fin 2)) (Equiv.prodComm (Fin 2) (Fin 2))
        ((1 + (y ^ 2 - x ^ 2) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
          Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then y else x) = 1 := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.add_apply, Matrix.smul_apply]
  all_goals first
    | linear_combination y * hxy
    | linear_combination (-x) * hxy
    | linear_combination x * hxy
    | linear_combination hxy
    | ring

/-- The matrix `E ⊗ 1 + K ⊗ E` of `E` in the tensor square of the vector representation,
`K = diag (x, y)`, has cube zero. -/
theorem tensorSq_E_pow_three (x y : R) :
    ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) +
      (!![x, 0; 0, y] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) ^ 3 = 0 := by
  rw [pow_succ, pow_two]
  refine Matrix.ext fun a b => ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.add_apply]

/-- The square of `E ⊗ 1 + K ⊗ E`, `K = diag (x, y)`, has the entry `x + y` from the lowest
weight vector to the highest. -/
theorem tensorSq_E_sq_apply (x y : R) :
    (((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) +
      (!![x, 0; 0, y] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) ^ 2) (0, 0) (1, 1) = x + y := by
  rw [pow_two]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.add_apply]

/-- The square of `F ⊗ K⁻¹ + 1 ⊗ F`, `K⁻¹ = diag (y, x)`, has the entry `x + y` from the
highest weight vector to the lowest. -/
theorem tensorSq_F_sq_apply (x y : R) :
    (((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![y, 0; 0, x] : Matrix (Fin 2) (Fin 2) R) +
      (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)) ^ 2) (1, 1) (0, 0) = x + y := by
  rw [pow_two]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.add_apply]

end Matrices

section VectorRep

open Kronecker

variable {k : Type*} [CommRing k]

/-- The Kronecker product of the matrices of `E` and `F` in the vector representation has
square zero. -/
theorem kronecker_E_F_sq :
    ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) ^ 2 = 0 := by
  rw [pow_two, ← Matrix.mul_kronecker_mul]
  have h0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![0, 1; 0, 0] = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [h0, Matrix.zero_kronecker]

variable [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}

variable (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)

/-- In the tensor square of the vector representation, the `q`-exponential of a multiple
`c • E_i ⊗̂ F_i`, with `c` divisible by `h`, is `1 + c • E ⊗ F`, at every base. -/
theorem map_qExp_smul_tmul_E_F (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (p : k⟦X⟧) {c : k⟦X⟧} (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Φ (Hadic.qExp k p (c • Hadic.tmul k (E k C t i) (F k C t i))) =
      1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  obtain ⟨c', rfl⟩ := hc
  rw [Hadic.map_qExp_of_sq_eq_zero k Φ p
    ⟨c' • Hadic.tmul k (E k C t i) (F k C t i), by rw [mul_smul]⟩
    (by rw [map_smul, hΦ, hE, hF, smul_pow, kronecker_E_F_sq, smul_zero]), map_smul, hΦ, hE, hF]

/-- In the tensor square of the vector representation, the exponential of
`h s c • H_i ⊗̂ H_i` is the diagonal matrix with entries `e^{± h s c}`. -/
theorem map_exp_smul_tmul_H_H (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) (i : I)
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (s c : k⟦X⟧) :
    Φ (Hadic.exp k ((X * s : k⟦X⟧) • (c • Hadic.tmul k (H k C t i) (H k C t i)))) =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
        ((q k (s * c * (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [Hadic.map_exp k Φ ⟨s • (c • Hadic.tmul k (H k C t i) (H k C t i)), by rw [mul_smul]⟩,
    map_smul, map_smul, hΦ, hH, rankOneH_eq, Matrix.diagonal_kronecker_diagonal]
  have hd : ((X * s : k⟦X⟧) • c • Matrix.diagonal fun mn : Fin 2 × Fin 2 =>
      (PowerSeries.C (![1, -1] mn.1 : k) : k⟦X⟧) * PowerSeries.C (![1, -1] mn.2 : k)) =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
        X * (s * c * (![1, -1] ab.1 * ![1, -1] ab.2) : k⟦X⟧) := by
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst hab
      obtain ⟨a1, a2⟩ := a
      fin_cases a1 <;> fin_cases a2 <;> simp <;> ring
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.smul_apply]
  rw [hd, Hadic.exp_diagonal k fun ab => by simp]
  rfl

/-- **The tensor square of the vector representation.**  Let `ρ` be a representation of
`UhB k C t` on `k⟦X⟧²` with the standard matrices of `E_i`, `F_i`, `H_i`, let `Φ` be an algebra
map on the completed tensor square with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`, so that `x ↦ Φ (Δ x)` is the
tensor square of `ρ`, and let `Ψ` be an algebra map with `Ψ (a ⊗̂ b) = Φ (Δ a) ⊗ₖ Φ (Δ b)`.  In
the tensor square `E_i² ≠ 0` and `E_i³ = 0`, and for a sum `s = ∑_n a_n • F_i^{(n)} ⊗̂ E_i^n` the
entry of `Ψ s` from (lowest) ⊗ (highest) to (highest) ⊗ (lowest) is `a_2 (v + v⁻¹)`,
`v = e^{t h d_i}`: it sees the term of second order alone. -/
theorem map_tensorSq_apply
    (Ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧)
    (i : I) (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hΨ : ∀ a b, Ψ (Hadic.tmul k a b) = Φ (comul k C t a) ⊗ₖ Φ (comul k C t b))
    (a : ℕ → k⟦X⟧) {s : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hs : Hadic.HasSum k (fun n : ℕ => a n •
      Hadic.tmul k (dividedPowerB (q k t ^ C.d i) (F k C t i) n) (E k C t i ^ n)) s) :
    Ψ s ((1, 1), (0, 0)) ((0, 0), (1, 1)) =
      a 2 * (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  have hσE : Φ (comul k C t (E k C t i)) =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (!![((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0; 0, (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)] :
          Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [comul_E, map_add, hΦ, hΦ, hE, map_one, map_K_of_map_H k C t ρ i hH]
  have hσF : Φ (comul k C t (F k C t i)) =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧), 0; 0, ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧)] :
            Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [comul_F, map_add, hΦ, hΦ, hF, map_one, map_K_inv_of_map_H k C t ρ i hH]
  have h := hs.map_eq_sum_range k Ψ.toLinearMap 3 fun m hm => by
    rw [AlgHom.toLinearMap_apply, map_smul, hΨ, map_pow, map_pow, hσE,
      pow_eq_zero_of_le hm (tensorSq_E_pow_three _ _), Matrix.kronecker_zero, smul_zero]
  rw [AlgHom.toLinearMap_apply] at h
  have e0 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧) (0, 0) (1, 1) = 0 := by simp
  have e1 : (Φ (comul k C t (E k C t i))) (0, 0) (1, 1) = 0 := by
    rw [hσE]
    simp
  have e2 : (Φ (comul k C t (E k C t i)) ^ 2) (0, 0) (1, 1) =
      ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [hσE, tensorSq_E_sq_apply]
  have e3 : (Φ (comul k C t (dividedPowerB (q k t ^ C.d i) (F k C t i) 2))) (1, 1) (0, 0) = 1 := by
    rw [dividedPowerB, map_smul, map_smul, map_pow, map_pow, hσF, Matrix.smul_apply,
      tensorSq_F_sq_apply, qFactorial_two, smul_eq_mul,
      Ring.inverse_mul_cancel _ (isUnit_q_pow_add_inv k t (C.d i))]
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [AlgHom.toLinearMap_apply, map_smul, hΨ, map_pow, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, pow_zero, pow_one, map_one, e0,
    e1, e2, e3]
  ring

/-- In the setting of `map_tensorSq_apply`, the entry from (highest) ⊗ (lowest) to
(lowest) ⊗ (highest) of the image of the `q`-exponential at the base `b` of a multiple
`c • E_i ⊗̂ F_i`, with `c` divisible by `h`, is `c² (v + v⁻¹)² / (1 + b)`, `v = e^{t h d_i}`: it
sees the term of second order alone, with its `q`-factorial `1 + b`. -/
theorem map_qExp_tensorSq_apply
    (Ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) k⟦X⟧)
    (i : I) (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hΨ : ∀ a b, Ψ (Hadic.tmul k a b) = Φ (comul k C t a) ⊗ₖ Φ (comul k C t b))
    (b : k⟦X⟧) (hb : IsUnit (1 + b)) {c : k⟦X⟧} (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Ψ (Hadic.qExp k b (c • Hadic.tmul k (E k C t i) (F k C t i))) ((0, 0), (1, 1))
        ((1, 1), (0, 0)) =
      Ring.inverse (1 + b) * c ^ 2 *
        (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 := by
  have hσE : Φ (comul k C t (E k C t i)) =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (!![((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0; 0, (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)] :
          Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [comul_E, map_add, hΦ, hΦ, hE, map_one, map_K_of_map_H k C t ρ i hH]
  have hσF : Φ (comul k C t (F k C t i)) =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧), 0; 0, ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧)] :
            Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
    rw [comul_F, map_add, hΦ, hΦ, hF, map_one, map_K_inv_of_map_H k C t ρ i hH]
  obtain ⟨c', rfl⟩ := hc
  have hpow : ∀ n : ℕ, (Φ (comul k C t (E k C t i)) ⊗ₖ Φ (comul k C t (F k C t i))) ^ n =
      (Φ (comul k C t (E k C t i)) ^ n) ⊗ₖ (Φ (comul k C t (F k C t i)) ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_zero, Matrix.one_kronecker_one]
    | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ, Matrix.mul_kronecker_mul]
  have h3 : ((X * c' : k⟦X⟧) •
      (Φ (comul k C t (E k C t i)) ⊗ₖ Φ (comul k C t (F k C t i)))) ^ 3 = 0 := by
    rw [smul_pow, hpow, hσE, tensorSq_E_pow_three, Matrix.zero_kronecker, smul_zero]
  have e1 : (Φ (comul k C t (E k C t i))) (0, 0) (1, 1) = 0 := by
    rw [hσE]
    simp
  have e2 : (Φ (comul k C t (E k C t i)) ^ 2) (0, 0) (1, 1) =
      ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [hσE, tensorSq_E_sq_apply]
  have e3 : (Φ (comul k C t (F k C t i)) ^ 2) (1, 1) (0, 0) =
      ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [hσF, tensorSq_F_sq_apply]
  rw [Hadic.map_qExp_of_pow_three_eq_zero k Ψ b hb
    ⟨c' • Hadic.tmul k (E k C t i) (F k C t i), by rw [mul_smul]⟩ (by rw [map_smul, hΨ, h3]),
    map_smul, hΨ, smul_pow, hpow]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, e1,
    e2, e3]
  rw [Matrix.one_apply_ne (by decide)]
  ring

/-- The series of the quasi-R-matrix in rank one, with an arbitrary exponent `e n` of `v` in
the term of order `n`: the family `n ↦ (-1)^n v^{e n} (v - v⁻¹)^n • F_i^{(n)} ⊗̂ E_i^n` has as sum
the chosen sum of the same family written on the index type `Fin 1 → ℕ`, each factor carrying
its scalar. -/
theorem hasSum_tsum_fin_one_tmul (e : ℕ → ℤ) (i : I) :
    Hadic.HasSum k
      (fun n : ℕ =>
        ((-1) ^ n * (((q k t ^ C.d i) ^ e n : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n) •
          Hadic.tmul k (dividedPowerB (q k t ^ C.d i) (F k C t i) n) (E k C t i ^ n))
      (Hadic.tsum k fun n : Fin 1 → ℕ =>
        Hadic.tmul k
          (((-1) ^ n 0 * (((q k t ^ C.d i) ^ e (n 0) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0))
          ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0 •
            E k C t i ^ n 0)) := by
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k t (C.d i)
  have hconv : Hadic.IsZeroConvergent k fun n : Fin 1 → ℕ =>
      Hadic.tmul k
        (((-1) ^ n 0 * (((q k t ^ C.d i) ^ e (n 0) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0))
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0 •
          E k C t i ^ n 0) :=
    Hadic.isZeroConvergent_of_X_pow_sum_smul k fun n => by
      rw [Hadic.tmul_smul, hc, mul_pow, mul_smul, Fin.sum_univ_one]
      exact ⟨_, rfl⟩
  have h := (hconv.hasSum_tsum k).comp_equiv k (Equiv.funUnique (Fin 1) ℕ).symm
  convert h using 2 with n
  rw [Function.comp_apply, Hadic.smul_tmul, Hadic.tmul_smul, smul_smul]
  rfl

end VectorRep

section Mixed

open Kronecker

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}
  (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
  (Ξ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) k⟦X⟧)

/-- In the product `V ⊗ (V ⊗ V)` of the vector representation and its tensor square, where
`Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`, the `q`-exponential of a multiple `c • E_i ⊗̂ F_i`, with `c`
divisible by `h`, is `1 + c • E ⊗ Φ (Δ F_i)`, at every base. -/
theorem map_qExp_smul_tmul_E_F_mixed (i : I) (hE : ρ (E k C t i) = !![0, 1; 0, 0])
    (hΞ : ∀ a b, Ξ (Hadic.tmul k a b) = ρ a ⊗ₖ Φ (comul k C t b))
    (p : k⟦X⟧) {c : k⟦X⟧} (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Ξ (Hadic.qExp k p (c • Hadic.tmul k (E k C t i) (F k C t i))) =
      1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
        Φ (comul k C t (F k C t i))) := by
  obtain ⟨c', rfl⟩ := hc
  have h0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![0, 1; 0, 0] = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hsq : ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
      Φ (comul k C t (F k C t i))) ^ 2 = 0 := by
    rw [pow_two, ← Matrix.mul_kronecker_mul, h0, Matrix.zero_kronecker]
  rw [Hadic.map_qExp_of_sq_eq_zero k Ξ p
    ⟨c' • Hadic.tmul k (E k C t i) (F k C t i), by rw [mul_smul]⟩
    (by rw [map_smul, hΞ, hE, smul_pow, hsq, smul_zero]), map_smul, hΞ, hE]

/-- In the product `V ⊗ (V ⊗ V)`, where `Ξ (a ⊗̂ b) = ρ a ⊗ₖ Φ (Δ b)`, the exponential of
`h s c • H_i ⊗̂ H_i` is the diagonal matrix with the entries `e^{h s c m (m₁ + m₂)}`, for the
weights `m`, `m₁`, `m₂ = ± 1` of the three factors. -/
theorem map_exp_smul_tmul_H_H_mixed (i : I) (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (hΞ : ∀ a b, Ξ (Hadic.tmul k a b) = ρ a ⊗ₖ Φ (comul k C t b)) (s c : k⟦X⟧) :
    Ξ (Hadic.exp k ((X * s : k⟦X⟧) • (c • Hadic.tmul k (H k C t i) (H k C t i)))) =
      Matrix.diagonal fun a : Fin 2 × (Fin 2 × Fin 2) =>
        ((q k (s * c * (![1, -1] a.1 * (![1, -1] a.2.1 + ![1, -1] a.2.2))) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have hσ : Φ (comul k C t (H k C t i)) = Matrix.diagonal fun b : Fin 2 × Fin 2 =>
      (PowerSeries.C (![1, -1] b.1 + ![1, -1] b.2 : k) : k⟦X⟧) := by
    rw [comul_H, map_add, hΦ, hΦ, hH, map_one]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp
  rw [Hadic.map_exp k Ξ ⟨s • (c • Hadic.tmul k (H k C t i) (H k C t i)), by rw [mul_smul]⟩,
    map_smul, map_smul, hΞ, hH, hσ, rankOneH_eq, Matrix.diagonal_kronecker_diagonal]
  have hd : ((X * s : k⟦X⟧) • c • Matrix.diagonal fun mn : Fin 2 × (Fin 2 × Fin 2) =>
      (PowerSeries.C (![1, -1] mn.1 : k) : k⟦X⟧) *
        PowerSeries.C (![1, -1] mn.2.1 + ![1, -1] mn.2.2 : k)) =
      Matrix.diagonal fun a : Fin 2 × (Fin 2 × Fin 2) =>
        X * (s * c * (![1, -1] a.1 * (![1, -1] a.2.1 + ![1, -1] a.2.2)) : k⟦X⟧) := by
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst hab
      obtain ⟨a1, a2, a3⟩ := a
      fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp <;> ring
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.smul_apply]
  rw [hd, Hadic.exp_diagonal k fun ab => by simp]
  rfl

end Mixed

end UhB

end QuantumGroup
