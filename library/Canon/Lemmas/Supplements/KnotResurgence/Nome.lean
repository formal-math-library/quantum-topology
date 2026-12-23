/-
The nome `exp (2 π i τ)` of a point of the upper half-plane.
-/
import Canon.Lemmas.Supplements.KnotResurgence.LaurentValue
import Canon.Lemmas.FurtherTheorems.StateIntegral.EulerProduct
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightSeriesValue
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The nome

Each point `q` of the punctured unit disc is `exp (2 π i τ)` for a point `τ` of the upper
half-plane, and `τ` is the square of a number `b` with positive real part.

## Main results

* `Supplements.exists_wave_eq`
* `Supplements.exists_sq_eq`
-/

noncomputable section

open Complex

open scoped Real

namespace Supplements

open FurtherTheorems.StateIntegral (norm_wave wave)

theorem wave_periodic : wave.Periodic 1 := fun τ => by
  rw [wave, wave, mul_add, mul_one, exp_periodic]

/-- Each point of the punctured unit disc is `exp (2 π i τ)` for a `τ` in the upper half-plane. -/
theorem exists_wave_eq {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) : ∃ τ, 0 < τ.im ∧ wave τ = q := by
  have h : wave (log q / (2 * π * I)) = q := by
    rw [wave, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hq]
  refine ⟨_, ?_, h⟩
  rw [← h, norm_wave, Real.exp_lt_one_iff] at hq'
  nlinarith [Real.pi_pos]

/-- Each number in the upper half-plane is the square of a number with positive real part. -/
theorem exists_sq_eq {τ : ℂ} (hτ : 0 < τ.im) : ∃ b : ℂ, 0 < b.re ∧ b ^ 2 = τ := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq τ two_pos
  have h : b.re ≠ 0 := fun h => by simp [← hb, pow_two, h] at hτ
  rcases h.lt_or_gt with h | h
  · exact ⟨-b, by simpa using h, by rw [neg_sq, hb]⟩
  · exact ⟨b, h, hb⟩

namespace FigureEight

open FurtherTheorems.StateIntegral.FigureEight (hasSum_seriesOne hasSum_seriesZero seriesOne
  seriesZero)

open FigureEightDescendant (gOne gZero)

/-- The values of `G⁰`. -/
theorem hasLaurentValue_seriesZero (k : ℤ) : HasLaurentValue (seriesZero k) (gZero · k) :=
  fun _ hq hq' => hasSum_seriesZero hq hq' k

/-- The values of `G¹`. -/
theorem hasLaurentValue_seriesOne (k : ℤ) : HasLaurentValue (seriesOne k) (gOne · k) :=
  fun _ hq hq' => hasSum_seriesOne hq hq' k

end FigureEight

end Supplements

end
