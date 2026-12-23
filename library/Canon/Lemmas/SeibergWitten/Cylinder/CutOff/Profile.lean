/-
Cut-off profiles with slowly varying derivative and squares of sum one.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Cut-off profiles

Two smooth functions on the line whose squares sum to one pass from `(0, 1)` to `(1, 0)` on an
interval of length `L`, with derivatives bounded by a constant times `1 / L`.

## Main results

* `SeibergWitten.Cylinder.exists_partition_profile`: the profiles.
-/

open scoped ContDiff

noncomputable section

namespace SeibergWitten.Cylinder

/-- **Cut-off profiles** passing over in length `L`. -/
theorem exists_partition_profile :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a L : ℝ, 0 < L → ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      (∀ t, f t ^ 2 + g t ^ 2 = 1) ∧ (∀ t, |deriv f t| ≤ C / L ∧ |deriv g t| ≤ C / L) ∧
      (∀ t ≤ a, f t = 0 ∧ g t = 1) ∧ ∀ t, a + L ≤ t → f t = 1 ∧ g t = 0 := by
  set σ : ℝ → ℝ := fun s => Real.pi / 2 * Real.smoothTransition s
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.mul Real.smoothTransition.contDiff
  have hd : Continuous (deriv σ) := hσ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, |deriv σ s| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hd.continuousOn
    refine ⟨max C 0, fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact (hC s hs).trans (le_max_left _ _)
    · have hev : ∃ c, σ =ᶠ[nhds s] fun _ => c := by
        rcases not_and_or.1 hs with h | h
        · exact ⟨Real.pi / 2 * 0, Filter.eventually_of_mem (Iio_mem_nhds (not_le.1 h))
            fun r hr => by simp [σ, Real.smoothTransition.zero_of_nonpos (le_of_lt hr)]⟩
        · exact ⟨Real.pi / 2 * 1, Filter.eventually_of_mem (Ioi_mem_nhds (not_le.1 h))
            fun r hr => by simp [σ, Real.smoothTransition.one_of_one_le (le_of_lt hr)]⟩
      obtain ⟨c, hc⟩ := hev
      rw [hc.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
  refine ⟨C, (abs_nonneg _).trans (hC 0), fun a L hL => ?_⟩
  set θ : ℝ → ℝ := fun t => σ ((t - a) / L)
  have hθ : ContDiff ℝ ∞ θ := hσ.comp ((contDiff_id.sub contDiff_const).div_const L)
  have hθd : ∀ t, HasDerivAt θ (deriv σ ((t - a) / L) * (1 / L)) t := fun t =>
    ((hσ.differentiable (by simp)) _).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const a).div_const L)
  have hb : ∀ t, |deriv σ ((t - a) / L) * (1 / L)| ≤ C / L := fun t => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L), mul_one_div]
    exact div_le_div_of_nonneg_right (hC _) hL.le
  refine ⟨fun t => Real.sin (θ t), fun t => Real.cos (θ t), Real.contDiff_sin.comp hθ,
    Real.contDiff_cos.comp hθ, fun t => Real.sin_sq_add_cos_sq _, fun t => ⟨?_, ?_⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [(hθd t).sin.deriv, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hb t)
  · rw [(hθd t).cos.deriv, abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hb t)
  · have h : θ t = 0 := by
      simp [θ, σ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hL.le)]
    simp [h]
  · have h : θ t = Real.pi / 2 := by
      have h1 : 1 ≤ (t - a) / L := (le_div_iff₀ hL).2 (by linarith)
      simp [θ, σ, Real.smoothTransition.one_of_one_le h1]
    simp [h]

end SeibergWitten.Cylinder
