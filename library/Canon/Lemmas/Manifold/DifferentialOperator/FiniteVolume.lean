/-
The volume measure of a compact Riemannian manifold is finite.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.VolumeMeasure
import Mathlib.Topology.Instances.Matrix

/-!
# Finite volume of compact manifolds

* `Riemannian.continuousOn_chartVolumeDensity`: the density `√(det g_ij)` of a chart is continuous.
* `Riemannian.volumeMeasure_isFiniteMeasure`: on a compact Hausdorff manifold the volume
  measure is finite.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The volume density of a chart of the atlas is continuous on the target of the chart. -/
theorem continuousOn_chartVolumeDensity {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContinuousOn (chartVolumeDensity g e) e.target := by
  refine ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn ?_)
  refine ((continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).matrix_det).comp_continuousOn ?_
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  exact ((contDiffOn_chartMetric g he).continuousOn.clm_apply continuousOn_const).clm_apply
    continuousOn_const

/-- The volume measure of a compact Hausdorff manifold is finite. -/
theorem volumeMeasure_isFiniteMeasure [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [T2Space M] : IsFiniteMeasure (Riemannian.volumeMeasure g) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose L hL hLs hLc using fun x : M => local_compact_nhds
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x))
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M)).elim_nhds_subcover L fun x _ => hL x
  refine ⟨(measure_mono ht).trans_lt <| measure_biUnion_lt_top t.finite_toSet fun x _ => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  rw [volumeMeasure_apply_of_subset_source (chart_mem_atlas _ x) (hLc x).isClosed.measurableSet
    (hLs x)]
  have hc : IsCompact (e '' L x) := (hLc x).image_of_continuousOn (e.continuousOn.mono (hLs x))
  have hsub : e '' L x ⊆ e.target := image_subset_iff.2 fun y hy => e.map_source (hLs x hy)
  rcases (e '' L x).eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    simp
  obtain ⟨y₀, -, hy₀⟩ := hc.exists_isMaxOn hne
    ((continuousOn_chartVolumeDensity g (chart_mem_atlas _ x)).mono hsub)
  calc ∫⁻ y in e '' L x, chartVolumeDensity g e y
      ≤ ∫⁻ _ in e '' L x, chartVolumeDensity g e y₀ := setLIntegral_mono measurable_const hy₀
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

end Riemannian
