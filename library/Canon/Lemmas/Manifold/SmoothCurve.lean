/-
Smooth curves with a given velocity.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Smooth curves with a given velocity

Every tangent vector of a manifold without boundary is the velocity of a smooth curve that is
defined for all times.  With a boundary this holds for the vectors along which a chart contains a
short segment.

## Main results

* `Manifold.exists_contMDiff_curve_of_segment`
* `Manifold.exists_contMDiff_curve`
-/

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

/-- There is a smooth curve with velocity `v` if the chart contains a short segment along `v`: it
moves on this segment as the sine does. -/
theorem exists_contMDiff_curve_of_segment {y : N} {v : E}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), extChartAt I y y + t • v ∈ (extChartAt I y).target) :
    ∃ c : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = y ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v : ℝ →L[ℝ] E) ∧
      ∀ u, c u ∈ (extChartAt I y).source ∧
        ∃ t : ℝ, extChartAt I y (c u) = extChartAt I y y + t • v := by
  set ψ := extChartAt I y with hψ
  obtain ⟨ε, hε, hεt⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  let l (u : ℝ) : E := ψ y + (ε * Real.sin (u / ε)) • v
  have hl : ContDiff ℝ ∞ l := by fun_prop
  have hlt (u : ℝ) : l u ∈ ψ.target := hεt (by
    rw [mem_closedBall_zero_iff, norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _))
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u => ψ.symm (l u) :=
    (contMDiffOn_extChartAt_symm y).comp_contMDiff hl.contMDiff hlt
  have h0 : ψ.symm (l 0) = y := by simp [hψ, l]
  refine ⟨fun u => ψ.symm (l u), hc, h0, ⟨hc.continuous.continuousAt, ?_⟩,
    fun u => ⟨ψ.map_target (hlt u), _, ψ.right_inv (hlt u)⟩⟩
  have hd : HasFDerivAt l ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 := by
    have h₁ : HasDerivAt (fun u => ε * Real.sin (u / ε)) 1 0 := by
      simpa [hε.ne'] using (((hasDerivAt_id (0 : ℝ)).div_const ε).sin).const_mul ε
    exact ((h₁.smul_const v).const_add (ψ y)).hasFDerivAt.congr_fderiv (by ext; simp)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, id_eq, Function.comp_def, modelWithCornersSelf_coe, range_id, h0]
  exact (hd.congr_of_eventuallyEq (.of_forall fun u => ψ.right_inv (hlt u))).hasFDerivWithinAt

/-- Through every point there is a smooth curve with a given velocity. -/
theorem exists_contMDiff_curve [I.Boundaryless] (y : N) (v : E) :
    ∃ c : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = y ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v : ℝ →L[ℝ] E) := by
  obtain ⟨c, hc, h0, hd, -⟩ := exists_contMDiff_curve_of_segment (I := I) (y := y) (v := v) <|
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _
      (by simp)).eventually_mem (extChartAt_target_mem_nhds y)
  exact ⟨c, hc, h0, hd⟩

end Manifold
