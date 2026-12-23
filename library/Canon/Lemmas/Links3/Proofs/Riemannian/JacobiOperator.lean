import Canon.Lemmas.Riemannian.Geodesic.Transport
import Canon.Published3.Riemannian.JacobiOperator

/-!
# The index form and the Jacobi operators

The index form of a geodesic contains the curvature form of its velocity in a transported frame.
This form is the one of the Jacobi operator, with the opposite sign.
-/

open Riemannian
open Riemannian.Coord (Space)

namespace Published3.Links.JacobiOperator

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {z : Space n}

/-- **The curvature form of the proofs** in the frame `P` is minus the form of the official Jacobi
operator, wherever `g` is a metric. -/
theorem curvatureForm_eq (hg : IsMetricOn g U) (hz : z ∈ U) (T : Space n)
    (P : Space n →L[ℝ] Space n) (x y : Space n) :
    curvatureForm g z T P x y =
      -g z (Published3.Riemannian.jacobiOperator g z T (P x)) (P y) :=
  (curvatureForm_apply hg hz T P x y).trans (hg.apply_curvature_swap hz _ _ _ _)

end Published3.Links.JacobiOperator
