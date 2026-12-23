/-
Ricci tensor and scalar curvature of the unit sphere in central coordinates.
-/
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# The unit sphere

The metric `Riemannian.centralMetric 1` on `ℝⁿ` is that of the unit sphere in central coordinates.
Here are its Ricci tensor `(n - 1) g` and its scalar curvature `n (n - 1)`.
-/

namespace Published3.Riemannian.RoundSphere

open _root_.Riemannian (centralMetric IsMetricOn)

variable {n : ℕ}

/-- The central metric of curvature one is a smooth metric on `ℝⁿ`. -/
theorem isMetricOn :
    IsMetricOn (centralMetric (E := EuclideanSpace ℝ (Fin n)) 1) Set.univ :=
  ⟨isOpen_univ, fun _ _ =>
    (_root_.Riemannian.contDiffAt_centralMetric (by positivity)).contDiffWithinAt,
    _root_.Riemannian.centralMetric_symm 1,
    fun _ _ _ hu => _root_.Riemannian.centralMetric_pos (by positivity) hu⟩

/-- The Ricci tensor of the unit sphere is `(n - 1) g`. -/
theorem ricci_eq (y v w : EuclideanSpace ℝ (Fin n)) :
    _root_.Riemannian.ricci (centralMetric 1) y v w = (n - 1) * centralMetric 1 y v w := by
  rw [isMetricOn.ricci_eq (Set.mem_univ y)
    (fun a b hab => _root_.Riemannian.sectionalCurvature_centralMetric (by positivity) hab), mul_one]

/-- The scalar curvature of the unit sphere is `n (n - 1)`. -/
theorem scalarCurvature_eq (y : EuclideanSpace ℝ (Fin n)) :
    scalarCurvature (centralMetric 1) y = n * (n - 1) := by
  have h : ∀ v : EuclideanSpace ℝ (Fin n),
      ricciEndomorphism (centralMetric 1) y v = ((n : ℝ) - 1) • v := fun v => by
    rw [ricciEndomorphism,
      ← (isMetricOn.isInvertible (Set.mem_univ y)).inverse_apply_self (((n : ℝ) - 1) • v)]
    refine congrArg _ (ContinuousLinearMap.ext fun w => ?_)
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [ricci_eq, mul_assoc, mul_comm (w _)]
  simp [scalarCurvature, h, mul_sub]

end Published3.Riemannian.RoundSphere
