/-
The volume measure of Euclidean space.
-/
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Lemmas.Riemannian.VolumeMeasure

/-!
# The volume measure of Euclidean space

* `Published3.Riemannian.volumeMeasure_flatMetric`: the volume measure of the flat metric of `ℝⁿ` is
  Lebesgue measure.
* `Published3.Riemannian.integral_point`: the integral over a point is the value at the point.
-/

open MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.Riemannian

open _root_.Riemannian

/-- The volume measure of the flat metric of `ℝⁿ` is Lebesgue measure. -/
theorem volumeMeasure_flatMetric (n : ℕ) :
    _root_.Riemannian.volumeMeasure (flatMetric (EuclideanSpace ℝ (Fin n))) = volume := by
  have hc : chartMetric (M := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin n))).inner (OpenPartialHomeomorph.refl _) =
      fun _ => innerSL ℝ :=
    IdentityChart.chartMetric_chartAt (fun _ => innerSL ℝ) (0 : EuclideanSpace ℝ (Fin n))
  have hd : ∀ y, chartVolumeDensity (flatMetric (EuclideanSpace ℝ (Fin n)))
      (OpenPartialHomeomorph.refl _) y = 1 := fun y => by
    have h : (Matrix.of fun i j : Fin n =>
        chartMetric (flatMetric (EuclideanSpace ℝ (Fin n))).inner (OpenPartialHomeomorph.refl _) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
      ext i j
      rw [hc, Matrix.of_apply, Matrix.one_apply, innerSL_apply_apply]
      simp [EuclideanSpace.inner_single_left]
    rw [chartVolumeDensity, h, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
  ext S hS
  rw [volumeMeasure_apply_of_subset_source (chartedSpaceSelf_atlas.2 rfl) hS (Set.subset_univ _)]
  simp [hd]

/-- The integral over the space `ℝ⁰`, which is a point, is the value at the point. -/
theorem integral_point (F : EuclideanSpace ℝ (Fin 0) → ℝ) :
    ∫ x, F x ∂_root_.Riemannian.volumeMeasure (flatMetric (EuclideanSpace ℝ (Fin 0))) = F 0 := by
  have h : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    refine le_antisymm ?_ ?_ <;> rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
    · exact measure_mono fun x _ => by
        rw [mem_parallelepiped_iff]
        exact ⟨0, by simp, Subsingleton.elim _ _⟩
    · exact measure_mono (Set.subset_univ _)
  have hF : F = fun _ => F 0 := funext fun x => congrArg F (Subsingleton.elim x 0)
  rw [volumeMeasure_flatMetric, hF, integral_const, measureReal_def, h, ENNReal.toReal_one,
    one_smul]

end Published3.Riemannian
