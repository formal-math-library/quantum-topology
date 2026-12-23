/-
Complex conjugation of the coefficients of the formal Kauffman parameter `-exp(iħ/4)`.
-/
import Canon.Skein.FormalParameter
import Mathlib.Data.Complex.BigOperators
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Conjugation of the formal Kauffman parameter

The conjugation of the coefficients of a formal power series over `ℂ`, with the variable `ħ`
fixed, is an involutive ring homomorphism of `ℂ[[ħ]]`.  It exchanges the formal Kauffman
parameter `A = -exp(iħ/4)` and its inverse `-exp(-iħ/4)`, as the complex conjugation does for a
complex number of modulus one.  The parameter has constant term `-1`, and none of its positive
powers is `1`.

## Main statements

* `Skein.FormalConj.map_map`: the conjugation of the coefficients is an involution.
* `Skein.FormalConj.map_formalParameter`, `Skein.FormalConj.map_formalParameter_inv`: it
  exchanges the parameter and its inverse.
* `Skein.FormalConj.constantCoeff_formalParameter`: the constant term of the parameter is `-1`.
* `Skein.FormalConj.formalParameter_pow_ne_one`: the parameter is not a root of unity.
-/

open PowerSeries

noncomputable section

namespace Skein.FormalConj

/-- The conjugation of the coefficients of a formal power series is an involution. -/
theorem map_map (c : PowerSeries ℂ) :
    PowerSeries.map (starRingEnd ℂ) (PowerSeries.map (starRingEnd ℂ) c) = c := by
  ext n
  rw [coeff_map, coeff_map, starRingEnd_self_apply]

/-- The conjugation of the coefficients of the series `exp(aħ)` is the series `exp(āħ)`. -/
theorem map_rescale_exp (a : ℂ) :
    PowerSeries.map (starRingEnd ℂ) (rescale a (exp ℂ)) = rescale (starRingEnd ℂ a) (exp ℂ) := by
  ext n
  rw [coeff_map, coeff_rescale, coeff_rescale, coeff_exp, map_mul, map_pow]
  congr 1
  rw [eq_ratCast, map_ratCast]

/-- The coefficient `i/4` of `ħ` in the exponent of the parameter is purely imaginary. -/
theorem conj_I_div_four : starRingEnd ℂ (Complex.I / 4) = -(Complex.I / 4) := by
  rw [map_div₀, Complex.conj_I, map_ofNat, neg_div]

/-- The conjugation of the coefficients sends the formal Kauffman parameter to its inverse. -/
theorem map_formalParameter :
    PowerSeries.map (starRingEnd ℂ) (formalParameter : PowerSeries ℂ) =
      ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
  change PowerSeries.map (starRingEnd ℂ) (-rescale (Complex.I / 4) (exp ℂ)) =
    -rescale (-(Complex.I / 4)) (exp ℂ)
  rw [map_neg, map_rescale_exp, conj_I_div_four]

/-- The conjugation of the coefficients sends the inverse of the formal Kauffman parameter to the
parameter. -/
theorem map_formalParameter_inv :
    PowerSeries.map (starRingEnd ℂ) ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      (formalParameter : PowerSeries ℂ) := by
  rw [← map_formalParameter, map_map]

/-- The constant term of the formal Kauffman parameter is `-1`. -/
theorem constantCoeff_formalParameter :
    constantCoeff (formalParameter : PowerSeries ℂ) = -1 := by
  change constantCoeff (-rescale (Complex.I / 4) (exp ℂ)) = -1
  rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
  simp

/-- The `n`-th power of the formal Kauffman parameter is `(-1)^n exp(n iħ/4)`. -/
theorem formalParameter_pow (n : ℕ) :
    (formalParameter : PowerSeries ℂ) ^ n =
      C ((-1 : ℂ) ^ n) * rescale ((n : ℂ) * (Complex.I / 4)) (exp ℂ) := by
  have h : (formalParameter : PowerSeries ℂ) = C (-1 : ℂ) * rescale (Complex.I / 4) (exp ℂ) := by
    change -rescale (Complex.I / 4) (exp ℂ) = _
    rw [map_neg, map_one, neg_one_mul]
  rw [h, mul_pow, ← map_pow, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]

/-- The formal Kauffman parameter is not a root of unity: none of its positive powers is `1`. -/
theorem formalParameter_pow_ne_one (n : ℕ) (hn : 0 < n) :
    (formalParameter : PowerSeries ℂ) ^ n ≠ 1 := by
  intro h
  have h2 := congrArg (coeff 1) h
  rw [formalParameter_pow, coeff_C_mul, coeff_rescale, coeff_exp, coeff_one] at h2
  have h4 : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [h4, h5, Complex.I_ne_zero] at h2

end Skein.FormalConj
