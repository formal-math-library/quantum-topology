/-
The first coefficients of an R-matrix, of its edge series and of its translation.
-/
import Canon.AlgebraicGeometry.Moduli.GiventalAction

/-!
# Low coefficients of `R`-matrices

An `R`-matrix `R(z) = 1 + R₁ z + …` has inverse `1 - R₁ z + …`, a self-adjoint linear term,
edge series with constant term `(R₁ ⊗ 1)η⁻¹` and translation `T(z) = R₁1 z² + …`.  These are the
terms that enter the classes of complex degree one of `R(Tω)`.

## Main results

* `StableMappingClass.rMatrix_ext`: an `R`-matrix is its series.
* `StableMappingClass.sum_coeff_mul_invCoeff`, `StableMappingClass.sum_invCoeff_mul_coeff`: the
  inverse series inverts on both sides.
* `StableMappingClass.pairing_coeff_one_apply`: `R₁` is self-adjoint.
* `StableMappingClass.edgeCoeff_zero_zero`, `StableMappingClass.translationCoeff_two`.
-/

open Finset TensorProduct

noncomputable section

namespace StableMappingClass

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V}

omit [FiniteDimensional ℂ V] in
/-- Two `R`-matrices with the same series are equal. -/
theorem rMatrix_ext {R R' : RMatrix η} (h : R.series = R'.series) : R = R' := by
  cases R
  cases R'
  cases h
  rfl

omit [FiniteDimensional ℂ V] in
/-- An `R`-matrix has leading coefficient the identity. -/
theorem coeff_zero_series (R : RMatrix η) : PowerSeries.coeff 0 R.series = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, R.constantCoeff_series]

omit [FiniteDimensional ℂ V] in
/-- `R(z) R⁻¹(z) = 1`, coefficient by coefficient. -/
theorem sum_coeff_mul_invCoeff (R : RMatrix η) (k : ℕ) :
    ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 R.series * R.invCoeff p.2 =
      if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k)
    (PowerSeries.mul_invOfUnit R.series 1 (by rw [R.constantCoeff_series, Units.val_one]))
  rwa [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h

omit [FiniteDimensional ℂ V] in
/-- `R⁻¹(z) R(z) = 1`, coefficient by coefficient. -/
theorem sum_invCoeff_mul_coeff (R : RMatrix η) (k : ℕ) :
    ∑ p ∈ antidiagonal k, R.invCoeff p.1 * PowerSeries.coeff p.2 R.series =
      if k = 0 then 1 else 0 := by
  set S := PowerSeries.invOfUnit R.series 1 with hS
  have h1 : R.series * S = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [R.constantCoeff_series, Units.val_one])
  have h2 : S * PowerSeries.invOfUnit S 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [hS, PowerSeries.constantCoeff_invOfUnit]; simp)
  have h3 : S * R.series = 1 := by
    rwa [left_inv_eq_right_inv h1 h2]
  have h := congrArg (PowerSeries.coeff k) h3
  rwa [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h

omit [FiniteDimensional ℂ V] in
/-- `R⁻¹(z)` has leading coefficient the identity. -/
theorem invCoeff_zero (R : RMatrix η) : R.invCoeff 0 = 1 := by
  rw [RMatrix.invCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit]
  simp

omit [FiniteDimensional ℂ V] in
/-- The linear term of `R⁻¹(z)` is `-R₁`. -/
theorem invCoeff_one (R : RMatrix η) : R.invCoeff 1 = -PowerSeries.coeff 1 R.series := by
  have h := sum_coeff_mul_invCoeff R 1
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    if_neg one_ne_zero] at h
  rw [coeff_zero_series, invCoeff_zero, mul_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_left h

omit [FiniteDimensional ℂ V] in
/-- The symplectic condition in degree one: `R₁` is self-adjoint for the pairing. -/
theorem pairing_coeff_one_apply (R : RMatrix η) (u w : V) :
    η (PowerSeries.coeff 1 R.series u) w = η u (PowerSeries.coeff 1 R.series w) := by
  have h := R.symplectic 1 u w
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    if_neg one_ne_zero] at h
  simp only [zero_add, pow_one, pow_zero, one_mul, coeff_zero_series, Module.End.one_apply,
    neg_mul] at h
  linear_combination h

omit [FiniteDimensional ℂ V] in
/-- The translation vector has no term of degree below two. -/
theorem translationCoeff_of_lt_two (R : RMatrix η) (one : V) {k : ℕ} (hk : k < 2) :
    R.translationCoeff one k = 0 := by
  interval_cases k
  · rfl
  · simp [RMatrix.translationCoeff, invCoeff_zero]

omit [FiniteDimensional ℂ V] in
/-- The quadratic term of the translation vector is `R₁` applied to the unit. -/
theorem translationCoeff_two (R : RMatrix η) (one : V) :
    R.translationCoeff one 2 = PowerSeries.coeff 1 R.series one := by
  simp [RMatrix.translationCoeff, invCoeff_one]

/-- The constant term of the edge series is `(R₁ ⊗ 1)η⁻¹`. -/
theorem edgeCoeff_zero_zero (hη : η.Nondegenerate) (R : RMatrix η) :
    R.edgeCoeff hη 0 0 = TensorProduct.map (PowerSeries.coeff 1 R.series) LinearMap.id
      (η.copairing hη) := by
  have h : TensorProduct.map (R.invCoeff 1) LinearMap.id =
      -TensorProduct.map (PowerSeries.coeff 1 R.series) (LinearMap.id (R := ℂ) (M := V)) := by
    rw [invCoeff_one]
    exact TensorProduct.ext' fun x y => by simp [TensorProduct.neg_tmul]
  simp only [RMatrix.edgeCoeff, RMatrix.defectCoeff, invCoeff_zero, zero_add, add_zero,
    Finset.sum_range_one, pow_zero, one_smul, tsub_zero, one_ne_zero, false_and, if_false,
    zero_sub, Module.End.one_eq_id, h]
  simp

end StableMappingClass
