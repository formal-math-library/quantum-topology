/-
The tensor of planes and the Einstein tensor.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Sectional
import Canon.Published3.Riemannian.EinsteinTensor

/-!
# The tensor of planes

The proofs of the strong maximum principle for the sectional curvature use the tensor
`(R / 2) g - Ric` of a metric in coordinates.  It is the Einstein tensor with the opposite sign.

## Main results

* `Published3.Links.planeTensor_eq`
-/

open Riemannian Riemannian.Coord

namespace Published3.Links

/-- The components of the tensor of planes are those of the Einstein tensor with the opposite
sign. -/
theorem planeTensor_eq {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    (hg : IsMetricOn g U) {y : Space n} (hy : y ∈ U) (i j : Fin n) :
    planeTensor g i j y = -Riemannian.einsteinTensor g y (vec i) (vec j) := by
  have h : ric g i j y = _root_.Riemannian.ricci g y (vec i) (vec j) := by
    simp [ric, _root_.Riemannian.ricci, riem]
  rw [planeTensor, Riemannian.einsteinTensor, Coordinates.scal_eq hg hy, h, neg_sub]
  rfl

end Published3.Links
