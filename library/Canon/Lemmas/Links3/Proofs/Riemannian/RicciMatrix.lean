import Canon.Lemmas.Links3.Proofs.Riemannian.RicciEvolution
import Canon.Lemmas.Riemannian.ThreeDim.Components

/-!
# The matrix of the Ricci tensor

## Main results

* `Published3.Links.ricMatrix_eq`: the entries of the matrix of the Ricci tensor in the proofs are
  the official components of the Ricci tensor.
-/

namespace Published3.Links

open _root_.Riemannian.Coord

/-- **The matrix of the Ricci tensor** has the official components of the Ricci tensor as its
entries. -/
theorem ricMatrix_eq {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    ricMatrix g y = Matrix.of fun j k => Published3.Riemannian.ricciComponents g ![j, k] y :=
  Matrix.ext fun j k => ric_eq_ricciComponents g j k y

end Published3.Links
