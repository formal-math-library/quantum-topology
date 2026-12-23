/-
The integral over the circle of a function with support in a short arc.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integrals over a short arc of the circle

## Main result

* `Manifold.integral_comp_turn_mul_sin`
-/

open CircleLattice MeasureTheory Set Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold

/-- The integral of a function on the circle of integral one which vanishes outside a short arc, in
the coordinate `κ sin t` of this arc. -/
theorem integral_comp_turn_mul_sin {B : ℂ → ℝ} (hB : Continuous B) {κ : ℝ}
    (hB0 : ∀ s, κ ≤ |s| → |s| ≤ 1 / 2 → B (turn s) = 0) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 2)
    (hB1 : ∫ s in (0 : ℝ)..1, B (turn s) = 1) :
    ∫ t in (-π)..π, B (turn (κ * Real.sin t)) * (κ * max (Real.cos t) 0) = 1 := by
  have hbc : Continuous fun s => B (turn s) := hB.comp contDiff_turn.continuous
  have hfc : Continuous fun t => B (turn (κ * Real.sin t)) * (κ * max (Real.cos t) 0) :=
    (hbc.comp (by fun_prop)).mul (by fun_prop)
  have hp : Periodic (fun s => B (turn s)) 1 := fun s => by
    simp only
    rw [turn_add, show turn 1 = 1 by simp [turn], mul_one]
  have h0 : ∀ t, π / 2 ≤ |t| → |t| ≤ π →
      B (turn (κ * Real.sin t)) * (κ * max (Real.cos t) 0) = 0 := fun t ht ht' => by
    rw [max_eq_right, mul_zero, mul_zero]
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht (by linarith [Real.pi_pos])
  have h1 : ∫ t in (-π)..(-(π / 2)), B (turn (κ * Real.sin t)) * (κ * max (Real.cos t) 0) = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => by
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
      have h : |t| = -t := abs_of_nonpos (by linarith [ht.2, Real.pi_pos])
      exact h0 t (by linarith [ht.2]) (by linarith [ht.1]))
  have h2 : ∫ t in (π / 2)..π, B (turn (κ * Real.sin t)) * (κ * max (Real.cos t) 0) = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => by
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
      have h : |t| = t := abs_of_nonneg (by linarith [ht.1, Real.pi_pos])
      exact h0 t (by linarith [ht.1]) (by linarith [ht.2]))
  have h3 : ∫ t in (-(π / 2))..(π / 2), B (turn (κ * Real.sin t)) * (κ * max (Real.cos t) 0) =
      ∫ s in (-κ)..κ, B (turn s) := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2)
      (f := fun t => κ * Real.sin t) (f' := fun t => κ * Real.cos t) (g := fun s => B (turn s))
      (fun t _ => (Real.hasDerivAt_sin t).const_mul κ) (by fun_prop) hbc
    simp only [Real.sin_pi_div_two, Real.sin_neg, mul_neg, mul_one] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [comp_apply, max_eq_left (Real.cos_nonneg_of_mem_Icc ht)]
  have hi : ∀ a b, IntervalIntegrable (fun s => B (turn s)) volume a b := fun a b =>
    hbc.intervalIntegrable a b
  have h4 : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), B (turn s) = ∫ s in (-κ)..κ, B (turn s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ κ) (hi κ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hi _ (-κ)) (hi (-κ) _),
      intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs => ?_),
      intervalIntegral.integral_zero_ae (a := κ) (ae_of_all _ fun s hs => ?_), zero_add, add_zero]
    · rw [uIoc_of_le hκ'] at hs
      have h : |s| = s := abs_of_nonneg (by linarith [hs.1])
      exact hB0 s (by linarith [hs.1]) (by linarith [hs.2])
    · rw [uIoc_of_le (by linarith)] at hs
      have h : |s| = -s := abs_of_nonpos (by linarith [hs.2])
      exact hB0 s (by linarith [hs.2]) (by linarith [hs.1])
  have hj : ∀ a b, IntervalIntegrable
      (fun t => B (turn (κ * Real.sin t)) * (κ * max (Real.cos t) 0)) volume a b := fun a b =>
    hfc.intervalIntegrable a b
  have h5 := hp.intervalIntegral_add_eq (-(1 / 2)) 0
  rw [zero_add, show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, hB1] at h5
  rw [← intervalIntegral.integral_add_adjacent_intervals (hj _ (π / 2)) (hj (π / 2) _),
    ← intervalIntegral.integral_add_adjacent_intervals (hj _ (-(π / 2))) (hj (-(π / 2)) _), h1, h2,
    h3, zero_add, add_zero, ← h4, h5]

end Manifold
