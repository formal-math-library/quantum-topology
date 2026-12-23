import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Links3.Proofs.Riemannian.RicciEvolution
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Published3.Riemannian.TracelessRicci

/-!
# The traceless Ricci tensor in index notation

For a Riemannian metric in coordinates, the components of the traceless Ricci tensor and its squared
norm in the proofs about Ricci flow are the official ones.

## Main results

* `Published3.Links.TracelessRicci.tfRic_eq`: the tensor.
* `Published3.Links.TracelessRicci.tfSq_eq`: its squared norm.
-/

open Riemannian Riemannian.Coord

namespace Published3.Links.TracelessRicci

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- **The traceless Ricci tensor** of a metric on `U`, at a point of `U`. -/
theorem tfRic_eq (hg : IsMetricOn g U) (hy : y ∈ U) (a : Fin 2 → Fin n) :
    tfRic g a y = Published3.Riemannian.tracelessRicci g a y := by
  rw [tfRic, ric_eq_ricciComponents, Coordinates.scal_eq hg hy]
  rfl

/-- **The squared norm of the traceless Ricci tensor** of a metric on `U`, at a point of `U`. -/
theorem tfSq_eq (hg : IsMetricOn g U) (hy : y ∈ U) :
    tfSq g y = Published3.Riemannian.tracelessRicciNormSq g y :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [tfRic_eq hg hy, tfRic_eq hg hy]
    rfl

end Published3.Links.TracelessRicci
