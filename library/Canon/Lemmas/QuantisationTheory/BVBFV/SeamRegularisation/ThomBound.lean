/-
Derivatives of the profile in the logarithm of the width and in the height.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Change

/-!
# The velocities of the profile

The profile at the width `exp s` moves with `s` at a speed of at most a constant times `exp s`, and
with the height at a speed of at most one.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.homogeneityDefect`: the defect of homogeneity.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_abs_homogeneityDefect_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.hasFDerivAt_expProfile`
* `QuantisationTheory.BVBFV.SeamRegularisation.abs_deriv_unitProfile_le`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- The defect of homogeneity of the unit profile. -/
def homogeneityDefect (u : ℝ) : ℝ :=
  unitProfile u - u * deriv unitProfile u

/-- It is bounded. -/
theorem exists_abs_homogeneityDefect_le : ∃ C, 0 ≤ C ∧ ∀ u, |homogeneityDefect u| ≤ C := by
  have hc : Continuous homogeneityDefect :=
    contDiff_unitProfile.continuous.sub
      (continuous_id.mul (contDiff_unitProfile.continuous_deriv (by simp)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · exact ((hC u hu).trans (le_max_left _ _))
  refine le_trans (le_of_eq ?_) (le_max_right C 0)
  rw [abs_eq_zero, homogeneityDefect]
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hu | hu
  · have heq : unitProfile =ᶠ[𝓝 u] fun x => -x := eventually_of_mem (Iio_mem_nhds hu)
      fun x (hx : x < -1) => (unitProfile_of_one_le_abs (by rw [abs_of_neg (by linarith)]; linarith)
        ).trans (abs_of_neg (by linarith))
    rw [heq.deriv_eq, heq.self_of_nhds, deriv_neg]
    ring
  · have heq : unitProfile =ᶠ[𝓝 u] fun x => x := eventually_of_mem (Ioi_mem_nhds hu)
      fun x (hx : 1 < x) => (unitProfile_of_one_le_abs (by rw [abs_of_pos (by linarith)]; linarith)
        ).trans (abs_of_pos (by linarith))
    rw [heq.deriv_eq, heq.self_of_nhds, deriv_id'', mul_one, sub_self]

/-- The derivative of the profile in the logarithm of the width and in the height. -/
theorem hasFDerivAt_expProfile (s τ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => profile (Real.exp p.1) p.2)
      ((Real.exp s * homogeneityDefect (τ / Real.exp s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv unitProfile (τ / Real.exp s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, τ) := by
  have he : HasFDerivAt (fun p : ℝ × ℝ => Real.exp p.1)
      (Real.exp s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, τ) := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp s).comp_hasFDerivAt (s, τ)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, τ) : ℝ × ℝ)))
  have hu : HasFDerivAt (fun p : ℝ × ℝ => p.2 / Real.exp p.1)
      ((Real.exp s)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (τ / Real.exp s) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, τ) := by
    have hi : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (-p.1))
        (Real.exp (-s) • -ContinuousLinearMap.fst ℝ ℝ ℝ) (s, τ) := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp_hasFDerivAt (s, τ)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, τ) : ℝ × ℝ))).neg
    have hm := (hasFDerivAt_snd (p := (s, τ))).mul hi
    simp only [Real.exp_neg] at hm
    simp only [div_eq_mul_inv]
    refine hm.congr_fderiv ?_
    ext <;> simp
  have hf := he.mul (((contDiff_unitProfile.differentiable (by simp))
    (τ / Real.exp s)).hasDerivAt.comp_hasFDerivAt (s, τ) hu)
  refine hf.congr_fderiv ?_
  ext <;> simp [homogeneityDefect] <;> field_simp
  ring

/-- The unit profile has derivative at most one. -/
theorem abs_deriv_unitProfile_le (u : ℝ) : |deriv unitProfile u| ≤ 1 := by
  have h : LipschitzWith 1 unitProfile := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [Real.dist_eq] using abs_unitProfile_sub_le a b
  simpa using norm_deriv_le_of_lipschitz h (x₀ := u)

end QuantisationTheory.BVBFV.SeamRegularisation
