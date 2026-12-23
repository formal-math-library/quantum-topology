import Canon.Lemmas.Riemannian.Coordinate.RicciVariation
import Canon.Published3.Riemannian.TwoTensor

/-!
# The terms of the evolution equation of the Ricci tensor

Under the Ricci flow the Ricci tensor satisfies a heat equation with two terms of order zero. Some
proofs write their components as `Riemannian.Coord.riemRic` and `Riemannian.Coord.ricSq`. These are
the components of the official tensors: the action of the curvature tensor on the Ricci tensor, and
the composite of the Ricci tensor with itself.

## Main results

* `Published3.Links.riemRic_eq_curvatureAction`: the action of the curvature tensor.
* `Published3.Links.ricSq_eq_composeTwoTensors`: the square of the Ricci tensor.
-/

namespace Published3.Links

open _root_.Riemannian.Coord

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (j k : Fin n) (y : Space n)

/-- The two versions of the components of the Ricci tensor are equal. -/
theorem ric_eq_ricciComponents :
    ric g j k y = Published3.Riemannian.ricciComponents g ![j, k] y := by
  simp [ric, riem, Published3.Riemannian.ricciComponents, _root_.Riemannian.ricci]

/-- **The action of the curvature tensor on the Ricci tensor.** Its components are
`Riemannian.Coord.riemRic`. -/
theorem riemRic_eq_curvatureAction :
    riemRic g j k y = Published3.Riemannian.curvatureAction g
      (Published3.Riemannian.ricciComponents g) ![j, k] y := by
  simp only [riemRic, ric_eq_ricciComponents]
  rfl

/-- **The square of the Ricci tensor.** Its components are `Riemannian.Coord.ricSq`. -/
theorem ricSq_eq_composeTwoTensors :
    ricSq g j k y = Published3.Riemannian.composeTwoTensors g
      (Published3.Riemannian.ricciComponents g) (Published3.Riemannian.ricciComponents g)
        ![j, k] y := by
  simp only [ricSq, ric_eq_ricciComponents]
  rfl

end Published3.Links
