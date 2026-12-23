/-
Clocks that move slowly from one place to another one.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Analysis.SmoothWave

/-!
# Slow clocks between two places

A clock moves between two places within a unit of time. If the places are near, then it is slow, and
its speed changes slowly.

## Main result

* `SeibergWitten.HeegaardPlug.exists_smoothTransition_clock`
-/

open Filter Set
open scoped ContDiff

namespace SeibergWitten.HeegaardPlug

/-- **The clock from the place `t₁` back to `t₀`** is as slow as these places are near. -/
theorem exists_smoothTransition_clock : ∃ C > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1,
    let c' (t : ℝ) : ℝ := t₀ + (t₁ - t₀) * Real.smoothTransition (-t)
    ContDiff ℝ ∞ c' ∧ (∀ᶠ t in atBot, c' t = t₁) ∧ (∀ᶠ t in atTop, c' t = t₀) ∧
      ∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ C * |t₁ - t₀| ∧
        |deriv (deriv c') t| ≤ C * |t₁ - t₀| := by
  have hσ : HasCompactSupport (deriv Real.smoothTransition) :=
    .intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => by
      obtain h | h := not_and_or.1 ht
      · exact Real.deriv_smoothTransition_of_nonpos (not_le.1 h).le
      · exact Real.deriv_smoothTransition_of_one_le (not_le.1 h).le
  have hσ1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) := Real.smoothTransition.contDiff.deriv'
  obtain ⟨D, hD⟩ := hσ.deriv.exists_bound_of_continuous (hσ1.continuous_deriv (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨D + 2, by positivity, fun t₀ ht₀ t₁ ht₁ => ?_⟩
  intro c'
  have h1 : deriv c' = fun u => -((t₁ - t₀) * deriv Real.smoothTransition (-u)) :=
    funext fun u => by
      rw [deriv_const_add', deriv_const_mul_field, deriv_comp_neg, mul_neg]
  have h2 (u : ℝ) : deriv (fun u => -((t₁ - t₀) * deriv Real.smoothTransition (-u))) u =
      (t₁ - t₀) * deriv (deriv Real.smoothTransition) (-u) := by
    rw [deriv.fun_neg, deriv_const_mul_field, deriv_comp_neg (deriv Real.smoothTransition),
      mul_neg, neg_neg]
  have h3 {v : ℝ} (hv : |v| ≤ D + 2) : |(t₁ - t₀) * v| ≤ (D + 2) * |t₁ - t₀| := by
    rw [abs_mul, mul_comm]
    gcongr
  refine ⟨contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    contDiff_neg)), ?_, ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    simp only [c', Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -t)]
    ring
  · filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [c', Real.smoothTransition.zero_of_nonpos (by linarith : -t ≤ 0)]
    ring
  · have h4 := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht₀ ht₁
      ⟨Real.smoothTransition.nonneg (-t), Real.smoothTransition.le_one (-t)⟩
    rwa [smul_eq_mul, mul_comm] at h4
  · rw [h1, abs_neg]
    refine h3 ?_
    rw [abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
    linarith [Real.deriv_smoothTransition_le_two (-t)]
  · rw [h1, h2]
    exact h3 ((hD _).trans (by linarith))

end SeibergWitten.HeegaardPlug
