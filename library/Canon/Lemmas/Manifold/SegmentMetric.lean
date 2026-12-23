/-
The segment between two Riemannian metrics.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The segment between two metrics

The smooth Riemannian metrics of a manifold form a convex set: for `u` in `[0, 1]` the combination
`(1 - u) g + u g'` of two of them is a metric.

## Main results

* `Manifold.segmentMetric`, `Manifold.segmentMetric_zero`, `Manifold.segmentMetric_one`.
-/

noncomputable section

open scoped Manifold ContDiff
open Bundle Set

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (g g' : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))

/-- The metric `(1 - u) g + u g'` for `u` in the unit interval. -/
def segmentMetric (u : Icc (0 : ℝ) 1) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x) where
  inner b := (1 - (u : ℝ)) • g.inner b + (u : ℝ) • g'.inner b
  symm b v w := by simp [g.symm b v w, g'.symm b v w]
  pos b v hv := by
    change 0 < (1 - (u : ℝ)) * g.inner b v v + (u : ℝ) * g'.inner b v v
    rcases u.2.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (g.pos b v hv))
        (mul_nonneg u.2.1 (g'.pos b v hv).le)
    · simpa [h] using g'.pos b v hv
  isVonNBounded b := by
    refine (((g.isVonNBounded b).union (g'.isVonNBounded b)).image
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace I b))).subset fun v hv => ?_
    refine ⟨(2 : ℝ)⁻¹ • v, ?_, by simp [smul_smul]⟩
    have hv' : (1 - (u : ℝ)) * g.inner b v v + (u : ℝ) * g'.inner b v v < 1 := hv
    have hnn : ∀ h : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x),
        0 ≤ h.inner b v v := fun h => by
      rcases eq_or_ne v 0 with rfl | h0
      · simp
      · exact (h.pos b v h0).le
    simp only [mem_union, mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul]
    rcases le_total (u : ℝ) (1 / 2) with h | h
    · exact Or.inl (by nlinarith [hnn g, hnn g', mul_nonneg u.2.1 (hnn g')])
    · exact Or.inr (by
        nlinarith [hnn g, hnn g', mul_nonneg (sub_nonneg.mpr u.2.2) (hnn g)])
  contMDiff := g.contMDiff.const_smul_section.add_section g'.contMDiff.const_smul_section

/-- The values of the metric on the segment. -/
theorem segmentMetric_inner (u : Icc (0 : ℝ) 1) (b : M) (v w : TangentSpace I b) :
    (segmentMetric g g' u).inner b v w =
      (1 - (u : ℝ)) * g.inner b v w + (u : ℝ) * g'.inner b v w :=
  rfl

/-- Metrics with the same values are equal. -/
theorem metric_ext
    {g g' : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    (h : ∀ b v w, g.inner b v w = g'.inner b v w) : g = g' := by
  obtain ⟨i, _, _, _, _⟩ := g
  obtain ⟨i', _, _, _, _⟩ := g'
  congr
  funext b
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h b v w

/-- The segment starts at the first metric. -/
theorem segmentMetric_zero : segmentMetric g g' ⟨0, left_mem_Icc.mpr zero_le_one⟩ = g :=
  metric_ext fun b v w => by simp [segmentMetric_inner]

/-- The segment ends at the second metric. -/
theorem segmentMetric_one : segmentMetric g g' ⟨1, right_mem_Icc.mpr zero_le_one⟩ = g' :=
  metric_ext fun b v w => by simp [segmentMetric_inner]

end Manifold

end
