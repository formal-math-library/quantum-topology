/-
The quotient of `s - s⁻¹` by the classical parameter, for the two rings of coefficients.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The classical value of the commutator parameter

Commutators of stacking are multiples of `s - s⁻¹`.  For `s = T` over Laurent polynomials this is
`T - 1` times an element of value `2` at `T = 1`; for `s = exp (X / 8)` over power series it is
`X` times an element of value `1 / 4` at `X = 0`.

## Main statements

* `Skein.RogerYang.Poisson.exists_laurentQuotient`, `exists_powerSeriesQuotient`.
-/

noncomputable section

namespace Skein.RogerYang.Poisson

variable {M : Type*} [AddCommMonoid M]

/-- For `s = T` the quotient of `s - s⁻¹` by `T - 1` has the value `2` at `T = 1`. -/
theorem exists_laurentQuotient {s : (AddMonoidAlgebra (LaurentPolynomial ℂ) M)ˣ}
    (hs : s.val = AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1)) :
    ∃ r : LaurentPolynomial ℂ,
      s.val - (s⁻¹).val = AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1 - 1) *
        AddMonoidAlgebra.single 0 r ∧
      ∀ ε : LaurentPolynomial ℂ →ₐ[ℂ] ℂ, ε (LaurentPolynomial.T 1) = 1 → ε r = 2 := by
  have hinv : (s⁻¹).val = AddMonoidAlgebra.single 0 (LaurentPolynomial.T (-1)) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hs, AddMonoidAlgebra.single_mul_single, ← LaurentPolynomial.T_add, add_zero,
        add_neg_cancel, LaurentPolynomial.T_zero, ← AddMonoidAlgebra.one_def])
  refine ⟨1 + LaurentPolynomial.T (-1), ?_, fun ε hε => ?_⟩
  · rw [hs, hinv, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.single_sub, add_zero]
    congr 1
    rw [sub_mul, mul_add, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero]
    ring
  · have h : ε (LaurentPolynomial.T 1) * ε (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    rw [hε, one_mul] at h
    rw [map_add, map_one, h]
    norm_num

/-- For `s = exp (X / 8)` the quotient of `s - s⁻¹` by `X` has the value `1 / 4` at `X = 0`. -/
theorem exists_powerSeriesQuotient {s : (AddMonoidAlgebra (PowerSeries ℂ) M)ˣ}
    (hs : s.val =
      AddMonoidAlgebra.single 0 (PowerSeries.rescale (1 / 8 : ℂ) (PowerSeries.exp ℂ))) :
    ∃ r : PowerSeries ℂ,
      s.val - (s⁻¹).val = AddMonoidAlgebra.single 0 PowerSeries.X * AddMonoidAlgebra.single 0 r ∧
      ∀ ε : PowerSeries ℂ →ₐ[ℂ] ℂ, ε PowerSeries.X = 0 → ε r = 1 / 4 := by
  set a := PowerSeries.rescale (1 / 8 : ℂ) (PowerSeries.exp ℂ)
  set b := PowerSeries.rescale (-(1 / 8) : ℂ) (PowerSeries.exp ℂ)
  have hab : a * b = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero]
    simp
  have hinv : (s⁻¹).val = AddMonoidAlgebra.single 0 b :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hs, AddMonoidAlgebra.single_mul_single, hab, add_zero, ← AddMonoidAlgebra.one_def])
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.2
    (show PowerSeries.constantCoeff (a - b) = 0 by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_rescale,
        PowerSeries.coeff_rescale, pow_zero, pow_zero, sub_self])
  refine ⟨r, ?_, fun ε hε => ?_⟩
  · rw [hs, hinv, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.single_sub, add_zero, hr]
  · obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.2
      (show PowerSeries.constantCoeff (r - PowerSeries.C (PowerSeries.constantCoeff r)) = 0 by simp)
    have h1 : PowerSeries.constantCoeff r = 1 / 4 := by
      have h := congrArg (PowerSeries.coeff 1) hr
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
      rw [← h]
      simp [a, b, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      norm_num
    have h2 : r = algebraMap ℂ (PowerSeries ℂ) (1 / 4) + PowerSeries.X * d := by
      rw [← hd, ← h1]
      simp
    rw [h2, map_add, map_mul, hε, zero_mul, add_zero, AlgHom.commutes]
    simp

end Skein.RogerYang.Poisson

end
