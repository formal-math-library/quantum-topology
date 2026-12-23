/-
The state integral of the figure-eight knot for the parameters `(k, 0)` and `(k', 0)`.
-/
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightContinuation

/-!
# The state integral of the figure-eight knot on a line of parameters

The two-dimensional state integral of the figure-eight knot with the parameters `(k, 0)` and
`(k', 0)`, continued analytically from small parameters, is given by the formula of Garoufalidis, Gu
and Mariño.

## Main results

* `Supplements.FigureEight.isContinued_pair_iff_eq`
-/

noncomputable section

open Complex

open FigureEightDescendant (gOne gZero)

open Supplements.StateIntegral (IsContinued eq_of_hasStateIntegral)

open FurtherTheorems.StateIntegral.FigureEight (hasStateIntegral_one_two pair)

open scoped Real

namespace Supplements.FigureEight

variable {b : ℂ} {k k' : ℤ}

/-- The bilinear form in the values of `G⁰` and `G¹` at `q = exp (2 π i b²)` and at
`q̃ = exp (-2 π i / b²)` that Garoufalidis, Gu and Mariño give for the state integral. -/
def pairValue (b : ℂ) (k k' : ℤ) : ℂ :=
  exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) / 2 *
    (b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
      b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k')

/-- **The formula of Garoufalidis, Gu and Mariño**: the state integral is `pairValue`, up to the
factor of its poles. -/
theorem isContinued_pair_iff_eq (hb : 0 < (b ^ 2).im) {v : ℂ} :
    IsContinued (Matrix.of fun _ _ : Bool => 1) (fun t j => t * pair k 0 j - 1 / 2)
        (fun t j => t * pair k' 0 j + 1 / 2) b (exp (π * I * (b + b⁻¹) * (k * b - k' / b)) * v) ↔
      0 < b.re ∧ v = pairValue b k k' := by
  set c := exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) with hc
  set F := exp (π * I * (b + b⁻¹) * (k * b - k' / b)) with hF
  have e : I / 2 * exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12 + π * I * (b + b⁻¹) * (k * b - k' / b)) =
      c⁻¹ * F * (exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) / 2) := by
    have hI : I = exp (π / 2 * I) := by rw [exp_pi_div_two_mul_I]
    rw [hc, hF, ← exp_neg, ← exp_add, mul_div_assoc', ← exp_add, div_mul_eq_mul_div]
    nth_rw 1 [hI]
    rw [← exp_add]
    ring_nf
  have key : c⁻¹ * (F * v) = I / 2 * exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12 +
      π * I * (b + b⁻¹) * (k * b - k' / b)) *
        (b⁻¹ * gZero (exp (2 * π * I * b ^ 2)) k * gOne (exp (-(2 * π * I) / b ^ 2)) k' -
          b * gOne (exp (2 * π * I * b ^ 2)) k * gZero (exp (-(2 * π * I) / b ^ 2)) k') ↔
      v = pairValue b k k' := by
    rw [e, ← mul_assoc, mul_assoc (c⁻¹ * F)]
    exact mul_right_inj' (mul_ne_zero (inv_ne_zero (exp_ne_zero _)) (exp_ne_zero _))
  rw [← mul_inv_cancel_left₀ (exp_ne_zero _ : c ≠ 0) (F * v), isContinued_pair_iff]
  exact ⟨fun h => ⟨h.1, key.1 (eq_of_hasStateIntegral h (hasStateIntegral_one_two h.1 hb k k'))⟩,
    fun h => key.2 h.2 ▸ hasStateIntegral_one_two h.1 hb k k'⟩

end Supplements.FigureEight

end
