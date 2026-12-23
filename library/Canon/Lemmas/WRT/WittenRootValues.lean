/-
Values of the loop and of the twist at the root of unity of the quantum `SU(2)` invariant.
-/
import Canon.WRT.WittenRoot
import Canon.Lemmas.WRT.WittenValue

/-!
# The loop value and the twist value at the root `-exp(πi/(2r))`

At `A = -exp(πi/(2r))`, the root `WRT.wittenRoot r`:

* `WRT.wittenRoot_mul_self_add_inv`: `A² + A⁻² = 2 cos(π/r)`;
* `WRT.neg_wittenRoot_pow_three_zpow_neg_one`: `(-A³)⁻¹ = exp(-3πi/(2r))`;
* `WRT.wittenRoot_three_pow_three`: for `r = 3`, `A³ = -i`.
-/

open Complex
open scoped Real

namespace WRT

/-- The root of the quantum `SU(2)` invariant of level `r` is the number `-exp(πi/(2r))`. -/
theorem coe_wittenRoot (r : ℕ) : ((wittenRoot r : ℂˣ) : ℂ) = -cexp (π * I / (2 * r)) :=
  rfl

/-- At `A = -exp(πi/(2r))` the sum `A² + A⁻²` is `2 cos(π/r)`. -/
theorem wittenRoot_mul_self_add_inv (r : ℕ) :
    ((wittenRoot r : ℂˣ) : ℂ) * (wittenRoot r : ℂˣ) +
        (((wittenRoot r)⁻¹ : ℂˣ) : ℂ) * ((wittenRoot r)⁻¹ : ℂˣ) =
      ((2 * Real.cos (π / r) : ℝ) : ℂ) := by
  have h1 : ((wittenRoot r : ℂˣ) : ℂ) * (wittenRoot r : ℂˣ) = cexp (((π / r : ℝ) : ℂ) * I) := by
    rw [coe_wittenRoot, neg_mul_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : (((wittenRoot r)⁻¹ : ℂˣ) : ℂ) * ((wittenRoot r)⁻¹ : ℂˣ) =
      cexp (-(((π / r : ℝ) : ℂ) * I)) := by
    rw [← Units.val_mul, ← mul_inv, Units.val_inv_eq_inv_val, Units.val_mul, h1, Complex.exp_neg]
  rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, neg_mul]
  push_cast
  ring

/-- At `A = -exp(πi/(2r))` the inverse of `-A³` is `exp(-3πi/(2r))`. -/
theorem neg_wittenRoot_pow_three_zpow_neg_one (r : ℕ) :
    (((-(wittenRoot r ^ 3)) ^ (-(1 : ℤ)) : ℂˣ) : ℂ) = cexp (-(3 * π * I / (2 * r))) := by
  rw [zpow_neg_one, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_pow_eq_pow_val,
    coe_wittenRoot, Odd.neg_pow (by decide), neg_neg, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- The cube of the root of level `3`, a primitive twelfth root of unity, is `-i`. -/
theorem wittenRoot_three_pow_three : ((wittenRoot 3 : ℂˣ) : ℂ) ^ 3 = -I :=
  neg_exp_pi_div_six_pow_three

end WRT
