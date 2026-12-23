/-
A Riemannian metric is close to itself.
-/
import Canon.Published3.Riemannian.MetricCloseness

/-!
# Closeness of a metric to itself

* `Published3.Riemannian.isMetricWithin_self`: a Riemannian metric is within every `ε > 0` of itself.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

set_option maxSynthPendingDepth 3

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The iterated covariant derivatives of the zero tensor vanish. -/
theorem iteratedCovariantDerivative_zero {m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (k : ℕ) :
    iteratedCovariantDerivative g (fun _ _ => 0 : CovariantTensor n m) k = fun _ _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext I y
    rw [iteratedCovariantDerivative, ih]
    simp [covariantDerivative]

/-- A metric is close to itself. -/
theorem isMetricWithin_self (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (s : Set M) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsMetricWithin g g s k ε := by
  refine ⟨0, ⟨le_rfl, hε⟩, fun x _ => ?_⟩
  have h (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
      metricDifference g g e = fun _ _ => 0 := by
    funext I y
    rw [metricDifference, sub_self]
    rfl
  simp [metricDifferenceSqAt, h, iteratedCovariantDerivative_zero, tensorNormSq, tensorInner]

end Published3.Riemannian
