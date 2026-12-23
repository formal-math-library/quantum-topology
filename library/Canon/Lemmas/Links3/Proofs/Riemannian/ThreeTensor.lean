import Canon.Lemmas.Riemannian.Coordinate.CovariantThree
import Canon.Published3.Riemannian.CovariantTensor

/-!
# The covariant derivative of a three-tensor

The components `∇_i F_abc` of the covariant derivative of a covariant tensor with three indices, as
the proofs about Ricci flow write them, are the official ones.
-/

open Riemannian Riemannian.Coord

namespace Published3.Links.Coordinates

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- **The covariant derivative of a three-tensor** is the official one of the covariant tensor with
the components `F (I 0) (I 1) (I 2)`. -/
theorem cov3_eq (F : Fin n → Fin n → Fin n → Space n → ℝ) (i a b c : Fin n) (y : Space n) :
    cov3 g F i a b c y = Published3.Riemannian.covariantDerivative (m := 3) g
      (fun I => F (I 0) (I 1) (I 2)) ![i, a, b, c] y := by
  simp only [Published3.Riemannian.covariantDerivative, Fin.sum_univ_three, ← sub_sub]
  rfl

end Published3.Links.Coordinates
