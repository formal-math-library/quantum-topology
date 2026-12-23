import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity
import Canon.Published3.Riemannian.ShrinkingSoliton

/-!
# The tensor of the shrinking solitons

The components `Ric_ij + ∇_i∇_j f − g_ij/(2τ)` in Perelman's entropy identity are the values of the
official tensor on the standard basis.

## Main result

* `Published3.Links.SolitonTensor.solitonTensor_eq`
-/

open Riemannian.Coord Riemannian.Entropy

namespace Published3.Links.SolitonTensor

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- For a potential with a differentiable derivative, the components of the tensor of the shrinking
solitons are the values of the official one on the vectors of the standard basis. -/
theorem solitonTensor_eq {f : Space n → ℝ} {y : Space n} (hf : DifferentiableAt ℝ (fderiv ℝ f) y)
    (τ : ℝ) (i j : Fin n) :
    solitonTensor g τ f i j y =
      Published3.Riemannian.shrinkingSolitonTensor g f τ y (vec i) (vec j) := by
  rw [solitonTensor, Coordinates.hess_eq g hf]
  rfl

end Published3.Links.SolitonTensor
