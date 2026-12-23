/-
The Riemannian measure of the flat torus.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Riemannian.VolumeMeasure

/-!
# The Riemannian measure of the flat torus

* `Manifold.FlatTorus.volumeMeasure_metric`: the volume measure of the flat metric is the Haar
  measure of mass one.
* `Manifold.FlatTorus.integral_volumeMeasure_metric`: so an integral for it is an integral over the
  unit box.
-/

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The density of the flat metric in a chart of the torus is one. -/
theorem chartVolumeDensity_metric
    (q : FlatTorus d) (y : EuclideanSpace ℝ (Fin d)) :
    Riemannian.chartVolumeDensity (metric d) (chartAt (EuclideanSpace ℝ (Fin d)) q) y = 1 := by
  have hsymm : ((chartAt (EuclideanSpace ℝ (Fin d)) q).symm :
      EuclideanSpace ℝ (Fin d) → FlatTorus d) = proj := by
    funext z
    simpa only [extChartAt, mfld_simps] using extChartAt_symm_apply q z
  have hm : ∀ v w : EuclideanSpace ℝ (Fin d),
      Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric (metric d).inner
        (chartAt (EuclideanSpace ℝ (Fin d)) q) y v w = inner ℝ v w := by
    intro v w
    unfold Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric
    rw [hsymm]
    simp only [mfderiv_proj]
    rfl
  have h1 : (Matrix.of fun i j : Fin d =>
      Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric (metric d).inner
        (chartAt (EuclideanSpace ℝ (Fin d)) q) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
    ext i j
    rw [Matrix.of_apply, hm, Matrix.one_apply]
    simp [EuclideanSpace.inner_single_left]
  rw [Riemannian.chartVolumeDensity, h1, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]

/-- The measure of a chart of the torus is Haar measure on the domain of the chart. -/
theorem chartVolumeMeasure_metric (q : FlatTorus d) :
    Riemannian.chartVolumeMeasure (metric d) (chartAt (EuclideanSpace ℝ (Fin d)) q) =
      (haar d).restrict (extChartAt (𝓡 d) q).source := by
  have hsymm : ((extChartAt (𝓡 d) q).symm : EuclideanSpace ℝ (Fin d) → FlatTorus d) = proj :=
    funext (extChartAt_symm_apply q)
  have hinj : InjOn (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d)
      (extChartAt (𝓡 d) q).target := by
    rw [← hsymm]
    exact (extChartAt (𝓡 d) q).symm.injOn
  have himg : (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) '' (extChartAt (𝓡 d) q).target =
      (extChartAt (𝓡 d) q).source := by
    rw [← hsymm]
    exact (extChartAt (𝓡 d) q).symm_image_target_eq_source
  have htgt : (chartAt (EuclideanSpace ℝ (Fin d)) q).target = (extChartAt (𝓡 d) q).target := by
    simp only [extChartAt, mfld_simps]
  have hfun : ((chartAt (EuclideanSpace ℝ (Fin d)) q).symm :
      EuclideanSpace ℝ (Fin d) → FlatTorus d) = proj := by
    funext z
    simpa only [extChartAt, mfld_simps] using extChartAt_symm_apply q z
  rw [Riemannian.chartVolumeMeasure, funext (chartVolumeDensity_metric q),
    show (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
    hfun, htgt, map_proj_restrict_of_injOn (isOpen_extChartAt_target q) hinj, himg,
    map_proj_restrict_unitBox]

/-- The volume measure of the flat metric of the torus is the Haar measure of mass one. -/
theorem volumeMeasure_metric : Riemannian.volumeMeasure (metric d) = haar d := by
  have hatlas : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin d)) (FlatTorus d),
      ∃ q : FlatTorus d, chartAt (EuclideanSpace ℝ (Fin d)) q = e := fun e ⟨q, hq⟩ => ⟨q, hq⟩
  refine le_antisymm (iSup₂_le fun e he => ?_) ?_
  · obtain ⟨q, rfl⟩ := hatlas e he
    rw [chartVolumeMeasure_metric]
    exact Measure.restrict_le_self
  · conv_lhs => rw [← iSup_restrict_eq_of_iUnion_eq_univ (haar d)
      (fun q => isOpen_extChartAt_source (I := 𝓡 d) q)
      (eq_univ_of_forall fun q => mem_iUnion.2 ⟨q, mem_extChartAt_source q⟩)]
    refine iSup_le fun q => le_iSup₂_of_le (chartAt (EuclideanSpace ℝ (Fin d)) q)
      (chart_mem_atlas _ q) ?_
    rw [chartVolumeMeasure_metric]

/-- An integral for the volume measure of the flat metric is the integral of the pull-back over
the unit box. -/
theorem integral_volumeMeasure_metric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : FlatTorus d → V} (hf : Continuous f) :
    ∫ q, f q ∂(Riemannian.volumeMeasure (metric d)) = ∫ x in unitBox d, f (proj x) := by
  rw [volumeMeasure_metric]
  exact integral_haar_eq_integral_unitBox hf.aestronglyMeasurable

end FlatTorus

end Manifold
