import Canon.Lemmas.Riemannian.Coordinate.RicciVariation
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.RoughLaplacian

/-!
# The rough Laplacian of a two-tensor in coordinates

The proofs compute with two-tensors `S` as functions `S j k` of two indices and a point.  Their
covariant derivatives and their Laplacian are the official ones of the tensor with the components
`S (I 0) (I 1)`.

## Main results

* `Published3.Links.RoughLaplacian.connectionDerivative_two`, `connectionDerivative_three`: the
  covariant derivatives of tensors with two and with three indices.
* `Published3.Links.RoughLaplacian.lap2_eq`: the rough Laplacian of a tensor with two indices.
-/

open Riemannian Riemannian.Coord

namespace Published3.Links.RoughLaplacian

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The covariant derivative of a tensor with two indices. -/
theorem connectionDerivative_two (S : Fin n → Fin n → Space n → ℝ) :
    Published3.Riemannian.connectionDerivative (christoffel g)
        (fun J : Fin 2 → Fin n => S (J 0) (J 1)) =
      fun I => cov2 g S (I 0) (I 1) (I 2) := by
  funext I y
  simp only [Published3.Riemannian.connectionDerivative, Fin.sum_univ_two, ← sub_sub]
  rfl

/-- The covariant derivative of a tensor with three indices. -/
theorem connectionDerivative_three (S : Fin n → Fin n → Fin n → Space n → ℝ) :
    Published3.Riemannian.connectionDerivative (christoffel g)
        (fun J : Fin 3 → Fin n => S (J 0) (J 1) (J 2)) =
      fun I => cov3 g S (I 0) (I 1) (I 2) (I 3) := by
  funext I y
  simp only [Published3.Riemannian.connectionDerivative, Fin.sum_univ_three, ← sub_sub]
  rfl

/-- **The rough Laplacian of a two-tensor.**  The Laplacian `g^il ∇_i ∇_l S_jk` of the proofs is the
official rough Laplacian of the tensor with the components `S_jk`. -/
theorem lap2_eq (S : Fin n → Fin n → Space n → ℝ) (j k : Fin n) (y : Space n) :
    lap2 g S j k y =
      Published3.Riemannian.roughLaplacian (christoffel g) (Published3.Riemannian.inverseMetric g)
        (fun J => S (J 0) (J 1)) ![j, k] y := by
  rw [Published3.Riemannian.roughLaplacian, connectionDerivative_two, connectionDerivative_three]
  rfl

end Published3.Links.RoughLaplacian
