/-
The q-difference equations of the values of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightBilinear
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightValue
import Canon.Lemmas.Supplements.KnotResurgence.Nome

/-!
# Operators that kill the state integral of the figure-eight knot

The values of the state integral of the figure-eight knot satisfy the q-difference equation of
Garoufalidis, Gu and Mariño.  A linear q-difference operator that kills these values for all second
parameters kills the series `G⁰` and `G¹`.

## Main results

* `Supplements.FigureEight.recurrence_pairValue`
* `Supplements.FigureEight.descendants_eq_zero`
-/

open Complex

open FigureEightDescendant (gOne gZero recurrence recurrence_gOne)

open FurtherTheorems.StateIntegral (im_neg_inv_pos norm_wave_lt_one wave wave_ne_zero)

open scoped Real

namespace Supplements.FigureEight

/-- **The equation of Garoufalidis, Gu and Mariño** for the values of the state integral. -/
theorem recurrence_pairValue {b : ℂ} (hb : 0 < (b ^ 2).im) (k k' : ℤ) :
    pairValue b (k + 1) k' - (2 - exp (2 * π * I * b ^ 2) ^ k) * pairValue b k k' +
      pairValue b (k - 1) k' = 0 := by
  have h₀ := recurrence (wave_ne_zero (b ^ 2)) (norm_wave_lt_one hb) k
  have h₁ := recurrence_gOne (wave_ne_zero (b ^ 2)) (norm_wave_lt_one hb) k
  rw [wave] at h₀ h₁
  simp only [pairValue]
  linear_combination exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) / 2 *
    (b⁻¹ * gOne (exp (-(2 * π * I) / b ^ 2)) k' * h₀ -
      b * gZero (exp (-(2 * π * I) / b ^ 2)) k' * h₁)

/-- **An operator that kills the values of the state integral kills `G⁰` and `G¹`**. -/
theorem descendants_eq_zero {n : ℕ} {c k j s : Fin n → ℤ} {l : ℤ}
    (h : ∀ b : ℂ, 0 < b.re → 0 < (b ^ 2).im → ∀ m : ℤ,
      ∑ i, c i * exp (2 * π * I * b ^ 2) ^ (k i + j i * l) * pairValue b (l + s i) m = 0)
    {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    ∑ i, c i * q ^ (k i + j i * l) * gZero q (l + s i) = 0 ∧
      ∑ i, c i * q ^ (k i + j i * l) * gOne q (l + s i) = 0 := by
  obtain ⟨τ, hτ, rfl⟩ := exists_wave_eq hq hq'
  obtain ⟨b, hb, rfl⟩ := exists_sq_eq hτ
  have hb₀ : b ≠ 0 := fun h0 => by simp [h0] at hb
  have e : exp (-(2 * π * I) / b ^ 2) = wave (-(b ^ 2)⁻¹) := by
    rw [wave]
    ring_nf
  set κ := exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹ + 1) / 4)) / 2 with hκ
  have hκ₀ : κ ≠ 0 := div_ne_zero (exp_ne_zero _) two_ne_zero
  have key (m : ℤ) :
      -(κ * b) * (∑ i, c i * wave (b ^ 2) ^ (k i + j i * l) * gOne (wave (b ^ 2)) (l + s i)) *
          gZero (wave (-(b ^ 2)⁻¹)) m +
        κ * b⁻¹ * (∑ i, c i * wave (b ^ 2) ^ (k i + j i * l) * gZero (wave (b ^ 2)) (l + s i)) *
          gOne (wave (-(b ^ 2)⁻¹)) m = 0 := by
    rw [← h b hb hτ m]
    simp only [pairValue, e, ← hκ, show exp (2 * π * I * b ^ 2) = wave (b ^ 2) from rfl,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨h₁, h₂⟩ := eq_zero_of_neighbours (wave_ne_zero _) (norm_wave_lt_one (im_neg_inv_pos hτ))
    (key 0) (key (0 + 1))
  exact ⟨(mul_eq_zero.1 h₂).resolve_left (mul_ne_zero hκ₀ (inv_ne_zero hb₀)),
    (mul_eq_zero.1 h₁).resolve_left (neg_ne_zero.2 (mul_ne_zero hκ₀ hb₀))⟩

end Supplements.FigureEight
