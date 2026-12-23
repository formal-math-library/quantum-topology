/-
The volume measure of a Riemannian metric is positive on open sets.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Mathlib.Analysis.Matrix.PosDef

/-!
# Positivity of the volume measure

* `Riemannian.volumeMeasure_isOpenPosMeasure`: non-empty open sets have positive volume.
-/

open scoped Manifold ContDiff ENNReal Topology
open Bundle Set MeasureTheory

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The Gram matrix of a positive bilinear form is positive definite. -/
theorem posDef_gram_of_pos (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hsymm : ∀ u v, G u v = G v u) (hpos : ∀ u, u ≠ 0 → 0 < G u u) :
    (Matrix.of fun i j : Fin n =>
      G (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext i j
    exact hsymm _ _
  · have hv : WithLp.toLp 2 x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have h := hpos (WithLp.toLp 2 x) fun h => hx (congrArg WithLp.ofLp h)
    rw [hv] at h
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, star_trivial, Finset.mul_sum]
    refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [hsymm]
    ring

/-- Non-empty open sets have positive volume. -/
theorem volumeMeasure_isOpenPosMeasure [MeasurableSpace M] [BorelSpace M] : (Riemannian.volumeMeasure g).IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨x, hx⟩ h0 => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have h1 := measure_mono_null (inter_subset_left : W ∩ e.source ⊆ W) h0
  rw [volumeMeasure_apply_of_subset_source (chart_mem_atlas _ x)
    (hW.inter e.open_source).measurableSet inter_subset_right] at h1
  have ho : IsOpen (e '' (W ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right
  have hsub : e '' (W ∩ e.source) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source hz.2
  have hc := continuousOn_chartVolumeDensity g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hp : ∀ y ∈ e.target, chartVolumeDensity g e y ≠ 0 := fun y hy => by
    have hm := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
    have h := (posDef_gram_of_pos (chartMetric g.inner e y) (hm.symm y) (hm.pos y hy)).det_pos
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 h)).ne'
  have h2 := (lintegral_eq_zero_iff' ((hc.mono hsub).aemeasurable ho.measurableSet)).1 h1
  rw [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet] at h2
  refine (ho.measure_pos volume ⟨e x, x, ⟨hx, mem_chart_source _ x⟩, rfl⟩).ne' ?_
  exact measure_mono_null (fun y hy (h : _ → _) => hp y (hsub hy) (h hy)) (ae_iff.1 h2)

end Riemannian
