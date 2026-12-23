/-
The rough Laplacian of the square of the distance for a constant metric.
-/
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.RoughLaplacian

/-!
# The rough Laplacian of `|x|²`

For a metric with constant coefficients the rough Laplacian of the function `|x|²` is twice the
trace of the matrix with which it contracts.
-/

namespace Published3.Riemannian.FlatMetric

variable {n : ℕ}

/-- The inverse of the metric `c |dx|²` is `1 / c` times the identity matrix. -/
theorem inverseMetric_smul {c : ℝ} (hc : c ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    inverseMetric (fun _ => c • innerSL ℝ) y = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h : ∀ u v : EuclideanSpace ℝ (Fin n),
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _ →L[ℝ] ℝ) u v = inner ℝ u v := fun _ _ => rfl
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  simp [h, EuclideanSpace.inner_single_left, Matrix.one_apply, hc]

/-- For a constant metric the rough Laplacian of `|x|² + c` is `2 tr H`. -/
theorem roughLaplacian_normSq (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (I : Fin 0 → Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    roughLaplacian (_root_.Riemannian.christoffel fun _ => B) H (fun _ x => ‖x‖ ^ 2 + c) I y =
      2 * (H y).trace := by
  have h1 : connectionDerivative (_root_.Riemannian.christoffel fun _ => B)
      (fun (_ : Fin 0 → Fin n) x => ‖x‖ ^ 2 + c) = fun J z => 2 * z (J 0) := by
    funext J z
    simp [connectionDerivative, EuclideanSpace.inner_single_right]
  have h2 : ∀ a b : Fin n, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => 2 * z b) y
      (EuclideanSpace.single a 1) = if a = b then 2 else 0 := fun a b => by
    have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => 2 * z b) _ y :=
      ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt).const_mul 2
    rw [h.fderiv]
    simp [eq_comm]
  simp [roughLaplacian, h1, connectionDerivative, christoffel_eq_zero, h2, Matrix.trace,
    Finset.mul_sum, mul_comm]

end Published3.Riemannian.FlatMetric
