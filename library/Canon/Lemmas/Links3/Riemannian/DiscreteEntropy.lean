/-
Perelman's entropy on three points.
-/
import Canon.Lemmas.Riemannian.VolumeMeasure
import Canon.Published3.Riemannian.PerelmanEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Perelman's entropy in dimension zero

On a discrete space of three points, a manifold of dimension zero, Perelman's entropy of a density
is the Shannon entropy `-∑ u log u`.
-/

open MeasureTheory
open scoped Manifold ContDiff

attribute [local instance] ChartedSpace.ofDiscreteTopology

namespace Published3.Riemannian

variable [IsManifold (𝓡 0) ∞ (Fin 3)] [MeasurableSpace (Fin 3)] [BorelSpace (Fin 3)]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
    (fun x : Fin 3 => TangentSpace (𝓡 0) x))

/-- Each of three points has the volume one. -/
private theorem volumeMeasure_singleton (i : Fin 3) :
    _root_.Riemannian.volumeMeasure g {i} = 1 := by
  have h0 : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
    exact congrArg _ (Set.eq_univ_of_forall fun x =>
      (mem_parallelepiped_iff _ _).2 ⟨0, by simp, Subsingleton.elim _ _⟩).symm
  rw [_root_.Riemannian.volumeMeasure_apply_of_subset_source (chart_mem_atlas _ i)
    (measurableSet_singleton i) (Set.singleton_subset_iff.2 (mem_chart_source _ i)),
    show (chartAt (EuclideanSpace ℝ (Fin 0)) i) '' {i} = Set.univ from
      Set.eq_univ_of_forall fun y => ⟨i, rfl, Subsingleton.elim _ _⟩]
  simp [_root_.Riemannian.chartVolumeDensity, h0]

/-- The integral over three points is the sum. -/
theorem integral_three_points (f : Fin 3 → ℝ) :
    ∫ i, f i ∂_root_.Riemannian.volumeMeasure g = ∑ i, f i := by
  have : IsFiniteMeasure (_root_.Riemannian.volumeMeasure g) := ⟨by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp [volumeMeasure_singleton]⟩
  rw [integral_fintype (Integrable.of_finite)]
  simp [Measure.real, volumeMeasure_singleton]

/-- The entropy of a density on three points is the Shannon entropy. -/
theorem entropy_three_points (u : Fin 3 → ℝ) (τ : ℝ) :
    entropy g u τ = ∑ i, Real.negMulLog (u i) := by
  refine (integral_three_points g _).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h : ∀ (L : EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ) v, L v = 0 := fun L v => by
    rw [Subsingleton.elim v 0, map_zero]
  simp [entropyDensity, gradientNormSqAt, h, scalarCurvatureAt, scalarCurvature, densityPotential,
    Real.negMulLog, mul_comm]

end Published3.Riemannian
