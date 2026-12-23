import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.CurvatureComponents
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Published3.Riemannian.VolumeDensity

/-!
# Index notation for a metric in coordinates

The components used in the proofs about Ricci flow are the official ones.

## Main results

* `Published3.Links.Coordinates.cov1_eq`: the covariant derivative of a covector field.
* `Published3.Links.Coordinates.hess_eq`, `lap_eq`: Hessian and Laplacian of a function.
* `Published3.Links.Coordinates.volDensity_eq`: the density of the volume.
* `Published3.Links.Coordinates.riem_eq`, `scal_eq`: curvature tensor and scalar curvature.
-/

open Riemannian Riemannian.Coord

namespace Published3.Links.Coordinates

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The covariant derivative of a covector field is the official one of the covariant tensor with
one index. -/
theorem cov1_eq (a : Fin n → Space n → ℝ) (i j : Fin n) (y : Space n) :
    cov1 g a i j y =
      Published3.Riemannian.covariantDerivative (m := 1) g (fun I => a (I 0)) ![i, j] y := by
  simp [cov1, Published3.Riemannian.covariantDerivative, pd, gamma, Fin.tail]

/-- The Hessian of a function with a differentiable derivative is the official one on the vectors
of the standard basis. -/
theorem hess_eq {f : Space n → ℝ} {y : Space n} (hf : DifferentiableAt ℝ (fderiv ℝ f) y)
    (i j : Fin n) :
    hess g f i j y = Published3.Riemannian.hessian g f y (vec i) (vec j) := by
  have h : pd i (pd j f) y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) := by
    have := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (vec j) y)).fderiv
    show fderiv ℝ (fun z => fderiv ℝ f z (vec j)) y (vec i) = _
    rw [this]
    simp
  rw [hess, cov1, h, Published3.Riemannian.hessian, fderiv_apply_eq_sum f y]
  rfl

/-- The Laplacian of a function with a differentiable derivative is the official one. -/
theorem lap_eq {f : Space n → ℝ} {y : Space n} (hf : DifferentiableAt ℝ (fderiv ℝ f) y) :
    lap g f y = Published3.Riemannian.laplacian g f y :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (ginv g i j y * ·) (hess_eq g hf i j)

/-- The two densities of the volume are equal. -/
theorem volDensity_eq : volDensity g = Published3.Riemannian.volumeDensity g := rfl

/-- The two tensors of curvature components are equal. -/
theorem riem_eq : riem g = Published3.Riemannian.curvatureComponent g := rfl

variable {g}

/-- The two scalar curvatures of a metric are equal. -/
theorem scal_eq {U : Set (Space n)} (hg : IsMetricOn g U) {y : Space n} (hy : y ∈ U) :
    scal g y = Published3.Riemannian.scalarCurvature g y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  set α : Space n →L[ℝ] ℝ := ∑ j : Fin n, Riemannian.ricci g y (vec i) (vec j) •
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hX : g y (Published3.Riemannian.ricciEndomorphism g y (vec i)) = α :=
    (hg.isInvertible hy).self_apply_inverse α
  have hα : ∀ l, α (vec l) = ric g i l y := fun l => by
    simp [α, ric, Riemannian.ricci, riem]
  set X := Published3.Riemannian.ricciEndomorphism g y (vec i)
  calc ∑ j, ginv g i j y * ric g i j y = ∑ j, ginv g i j y * ∑ k, X k * gram g y k j :=
        Finset.sum_congr rfl fun j _ => by rw [← hα, ← hX, bilin_eq_sum (g y) X]; rfl
    _ = ∑ k, X k * ∑ j, gram g y k j * ginv g j i y := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          rw [ginv_symm hg y i j]; ring
    _ = X i := by simp [sum_gram_mul_ginv hg hy]

end Published3.Links.Coordinates
