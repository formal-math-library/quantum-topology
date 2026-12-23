/-
Compactly supported functions of a chart and their integrals against the volume.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Canon.Lemmas.Riemannian.Global.Integral

/-!
# Compactly supported functions of a chart

A function on a manifold vanishing outside a compact set in the domain of a chart, read in the
chart and extended by zero, is as smooth as the function, has compact support, and multiplied by
the density of a metric has the same integral as the function.

## Main results

* `Manifold.contDiff_chartExtend`, `Manifold.tsupport_chartExtend`.
* `Manifold.integral_density_mul_chartExtend`: the integral.
-/

open Bundle MeasureTheory Set Function Filter
open Manifold.SobolevEmbedding (chartExtend chartExtend_apply chartExtend_eq_zero)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {F : Type*} [NormedAddCommGroup F]

/-- The reading at a point of the image of the chart. -/
theorem chartExtend_chartAt (x₀ : M) (q : M → F) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target) :
    chartExtend (𝓡 n) x₀ q y = q ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y) :=
  chartExtend_apply x₀ q (by simpa [extChartAt_target] using hy)

/-- The image in the chart of a compact set of its domain is compact. -/
theorem isCompact_chart_image (x₀ : M) {S : Set M} (hS : IsCompact S)
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    IsCompact (chartAt (EuclideanSpace ℝ (Fin n)) x₀ '' S) :=
  hS.image_of_continuousOn ((chartAt _ x₀).continuousOn.mono hsub)

/-- The reading of a function vanishing outside a compact set of the chart is supported in its
image. -/
theorem tsupport_chartExtend (x₀ : M) {S : Set M} (hS : IsCompact S)
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) {q : M → F}
    (h0 : ∀ x ∉ S, q x = 0) :
    tsupport (chartExtend (𝓡 n) x₀ q) ⊆ chartAt (EuclideanSpace ℝ (Fin n)) x₀ '' S :=
  closure_minimal (fun _ hy => by_contra fun h => hy (chartExtend_eq_zero x₀ h0 h))
    (isCompact_chart_image x₀ hS hsub).isClosed

/-- The reading has compact support. -/
theorem hasCompactSupport_chartExtend (x₀ : M) {S : Set M} (hS : IsCompact S)
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) {q : M → F}
    (h0 : ∀ x ∉ S, q x = 0) : HasCompactSupport (chartExtend (𝓡 n) x₀ q) :=
  (isCompact_chart_image x₀ hS hsub).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_chartExtend x₀ hS hsub h0)

/-- The image in the chart of a set of its domain lies in the image of the chart. -/
theorem chart_image_subset (x₀ : M) {S : Set M}
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    chartAt (EuclideanSpace ℝ (Fin n)) x₀ '' S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target :=
  image_subset_iff.2 fun _ hx => (chartAt _ x₀).map_source (hsub hx)

/-- **The reading of a smooth function supported in a chart is smooth.** -/
theorem contDiff_chartExtend [NormedSpace ℝ F] [IsManifold (𝓡 n) ∞ M] (x₀ : M) {S : Set M}
    (hS : IsCompact S) (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) {q : M → F}
    (h0 : ∀ x ∉ S, q x = 0) (hq : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ q) :
    ContDiff ℝ ∞ (chartExtend (𝓡 n) x₀ q) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ φ.target
  · have hd : ContDiffOn ℝ ∞ (q ∘ φ.symm) φ.target :=
      contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)))
    refine (hd.contDiffAt (φ.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_target.mem_nhds hy] with z hz
    exact chartExtend_chartAt x₀ q hz
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    exact (notMem_tsupport_iff_eventuallyEq.1 fun h =>
      hy (chart_image_subset x₀ hsub (tsupport_chartExtend x₀ hS hsub h0 h)))

variable [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The density of the metric times the reading of a continuous function supported in the chart is
continuous with compact support. -/
theorem continuous_density_mul_chartExtend (x₀ : M) {S : Set M} (hS : IsCompact S)
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) {f : M → ℝ}
    (h0 : ∀ x ∉ S, f x = 0) (hf : Continuous f) :
    Continuous (fun y => Riemannian.Coord.volDensity
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x₀)) y *
          chartExtend (𝓡 n) x₀ f y) ∧
      HasCompactSupport (fun y => Riemannian.Coord.volDensity
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x₀)) y *
          chartExtend (𝓡 n) x₀ f y) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  refine ⟨continuous_of_tsupport fun y hy => ?_,
    (hasCompactSupport_chartExtend x₀ hS hsub h0).mul_left⟩
  have hy' : y ∈ φ.target :=
    chart_image_subset x₀ hsub (tsupport_chartExtend x₀ hS hsub h0
      (tsupport_mul_subset_right hy))
  have hρ := (Riemannian.Coord.contDiffOn_volDensity
    (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x₀))).continuousOn
  refine (hρ.continuousAt (φ.open_target.mem_nhds hy')).mul ?_
  refine ((hf.comp_continuousOn φ.continuousOn_symm).continuousAt
    (φ.open_target.mem_nhds hy')).congr ?_
  filter_upwards [φ.open_target.mem_nhds hy'] with z hz
  exact (chartExtend_chartAt x₀ f hz).symm

/-- **The integral of a function supported in a chart.** -/
theorem integral_density_mul_chartExtend [T2Space M] [MeasurableSpace M] [BorelSpace M] (x₀ : M)
    {S : Set M}
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) {f : M → ℝ}
    (h0 : ∀ x ∉ S, f x = 0) (hf : Continuous f) :
    ∫ y, Riemannian.Coord.volDensity
        (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x₀)) y *
          chartExtend (𝓡 n) x₀ f y = ∫ x, f x ∂(Riemannian.volumeMeasure g) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  rw [Riemannian.Global.integral_eq_setIntegral_chart g (chart_mem_atlas _ x₀) hf
    fun x hx => hsub (by_contra fun h => hx (h0 x h)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.target) fun y hy => ?_]
  · refine setIntegral_congr_fun φ.open_target.measurableSet fun y hy => ?_
    rw [chartExtend_chartAt x₀ f hy]
  · rw [show chartExtend (𝓡 n) x₀ f y = 0 from
      chartExtend_eq_zero x₀ h0 fun h => hy (chart_image_subset x₀ hsub h), mul_zero]

end Manifold
