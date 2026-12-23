/-
The volume measure of a Riemannian manifold of positive dimension has no atoms.
-/
import Canon.Lemmas.Riemannian.VolumeMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Points are null for the volume measure

## Main results

* `Riemannian.volumeMeasure_singleton`: in positive dimension a point has volume zero.
-/

open scoped Manifold ContDiff
open Bundle MeasureTheory

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T1Space M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M => TangentSpace (𝓡 (n + 1)) x)}

/-- In positive dimension a point has volume zero. -/
theorem volumeMeasure_singleton (x : M) : Riemannian.volumeMeasure g {x} = 0 := by
  rw [volumeMeasure_apply_of_subset_source
    (chart_mem_atlas (EuclideanSpace ℝ (Fin (n + 1))) x) (measurableSet_singleton x)
    (Set.singleton_subset_iff.2 (mem_chart_source _ x)), Set.image_singleton]
  exact setLIntegral_measure_zero _ _ (measure_singleton _)

end Riemannian
