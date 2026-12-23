/-
The covariant derivative of a section of the plane along a vector.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Basic

/-!
# Covariant derivatives along vectors

## Main results

* `SeibergWitten.VortexLine.along_eq`: the covariant derivative and the derivative.
* `SeibergWitten.VortexLine.norm_along_le`: its bound by the two Cauchy-Riemann operators.
-/

open Complex SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.VortexLine

/-- The covariant derivative along a vector. -/
theorem along_eq (q η : ℂ → ℂ) (v z : ℂ) :
    along q η v z = fderiv ℝ η z v - I * ((conj (q z) * v).re : ℝ) * η z := by
  rw [re_eq_add_conj, fderiv_apply_eq, along, del, dbar, map_mul, conj_conj]
  ring

theorem norm_along_le (q η : ℂ → ℂ) (v z : ℂ) :
    ‖along q η v z‖ ≤ ‖v‖ * (‖del q η z‖ + ‖dbar q η z‖) := by
  rw [along, norm_div, norm_ofNat]
  refine (half_le_self (norm_nonneg _)).trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_mul, norm_mul, norm_conj, mul_add]

end SeibergWitten.VortexLine
