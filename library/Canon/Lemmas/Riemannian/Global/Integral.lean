/-
Integrals against the Riemannian volume, computed in charts.
-/
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The integral against the volume of a metric

* `Riemannian.Global.integral_eq_setIntegral_chart`: a function supported in the domain of a
  chart integrates to `∫ f √(det g_ij) dy` in the chart.
* `Riemannian.Global.exists_chartCutoffs`: finitely many smooth functions, each supported in the
  domain of a chart, with sum one.
* `Riemannian.Global.integrable_of_continuous`.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Continuous functions on a compact manifold are integrable for the volume. -/
theorem integrable_of_continuous [T2Space M] [CompactSpace M] {f : M → ℝ} (hf : Continuous f) :
    Integrable f (Riemannian.volumeMeasure g) :=
  haveI := isFiniteMeasure_volumeMeasure g
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **The integral in a chart.** A continuous function supported in the domain of a chart of the
atlas integrates to the integral of `√(det g_ij) f` over the target of the chart. -/
theorem integral_eq_setIntegral_chart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {f : M → ℝ} (hf : Continuous f)
    (hfe : Function.support f ⊆ e.source) :
    ∫ x, f x ∂(Riemannian.volumeMeasure g) =
      ∫ y in e.target, Coord.volDensity (chartMetric g.inner e) y * f (e.symm y) := by
  have hS := e.open_source.measurableSet
  have hT := e.open_target.measurableSet
  set ν := chartVolumeMeasure g e with hν
  have hrest : (Riemannian.volumeMeasure g).restrict e.source = ν.restrict e.source := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    exact volumeMeasure_eq_chartVolumeMeasure he (hB.inter hS) inter_subset_right
  have hnull : ν e.sourceᶜ = 0 :=
    chartVolumeMeasure_eq_zero_of_disjoint e hS.compl disjoint_compl_left
  have hsrc : ν.restrict e.source = ν := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    exact hnull)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source)
    (fun x hx => Function.notMem_support.1 fun h => hx (hfe h)), hrest, hsrc, hν,
    chartVolumeMeasure,
    integral_map (e.continuousOn_symm.aemeasurable hT) hf.aestronglyMeasurable]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ ?_ ?_ _ hT]
  · refine setIntegral_congr_fun hT fun y hy => ?_
    rw [chartVolumeDensity_eq_volDensity, ENNReal.toReal_ofReal, smul_eq_mul]
    exact (Coord.volDensity_pos (isMetricOn_chartMetric g he) hy).le
  · exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((Coord.contDiffOn_volDensity
        (isMetricOn_chartMetric g he)).continuousOn.aemeasurable hT)
  · exact ae_of_all _ fun y => ENNReal.ofReal_lt_top

omit [MeasurableSpace M] [BorelSpace M] in
/-- Finitely many smooth functions, each supported in the domain of a preferred chart, with sum
one. -/
theorem exists_chartCutoffs [T2Space M] [CompactSpace M] :
    ∃ (t : Finset M) (χ : M → M → ℝ),
      (∀ c ∈ t, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ c) ∧ (∀ x, 0 ≤ χ c x) ∧
        tsupport (χ c) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) c).source) ∧
      ∀ x, ∑ c ∈ t, χ c x = 1 := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : M => (chartAt (EuclideanSpace ℝ (Fin n)) c).source)
    (fun c => (chartAt _ c).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 n) isClosed_univ
    (fun c : t => (chartAt (EuclideanSpace ℝ (Fin n)) (c : M)).source)
    (fun c => (chartAt _ (c : M)).open_source) fun x hx => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hxc⟩
  refine ⟨t, fun c x => if h : c ∈ t then f ⟨c, h⟩ x else 0, fun c hc => ?_, fun x => ?_⟩
  · have e : (fun x => if h : c ∈ t then f ⟨c, h⟩ x else 0) = f ⟨c, hc⟩ :=
      funext fun x => dif_pos hc
    beta_reduce
    refine ⟨?_, fun x => ?_, ?_⟩
    · rw [e]
      exact (f ⟨c, hc⟩).contMDiff
    · rw [dif_pos hc]
      exact f.nonneg ⟨c, hc⟩ x
    · rw [e]
      exact hf ⟨c, hc⟩
  · rw [← f.sum_eq_one (mem_univ x), finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => dif_pos c.2

end Global

end Riemannian
