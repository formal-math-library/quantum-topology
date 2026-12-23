/-
The components at a point of the covariant derivatives of the curvature.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantCurvature
import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantDerivative
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Radial

/-!
# The derivatives of the curvature at a point

## Main results

* `Published3.Links.CurvatureJet.rmJet_eq`: the tuple `∇^m Rm` at a point consists of the components
  of the official iterated covariant derivative of the official curvature tensor.
-/

namespace Published3.Links.CurvatureJet

open _root_.Riemannian

/-- The tuple of the components of `∇^m Rm` at a point consists of the values there of the
components of the `m`-th covariant derivative of the Riemann curvature tensor. -/
theorem rmJet_eq {n : ℕ} (g : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ) (m : ℕ)
    (y : Coord.Space n) : Coord.rmJet g m y = fun a =>
      Published3.Riemannian.iteratedCovariantDerivative g (Published3.Riemannian.riemannTensor g) m
        a y := by
  rw [← Riemannian.rmComp_eq, ← CovariantDerivative.covIter_eq]
  rfl

end Published3.Links.CurvatureJet
