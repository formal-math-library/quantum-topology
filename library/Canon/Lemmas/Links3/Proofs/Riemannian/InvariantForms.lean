import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Geometrisation.TransitionBounds

/-!
# The Ricci tensor as a bilinear map, Christoffel symbols of a jet

Two notions without coordinates, for metrics on a Euclidean space.

## Main results

* `ricciLM_agreement`: the trace of the curvature operator is the official Ricci tensor.
* `christoffelOfJet_agreement`: the symbols of a one-jet are the official Christoffel symbols.
-/

open Riemannian

set_option maxSynthPendingDepth 3

namespace Published3.Links.InvariantForms

/-- **The Ricci tensor as a bilinear map.** Its values are those of the official Ricci tensor, at
every point of every metric in coordinates. -/
theorem ricciLM_agreement {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hm : IsMetricOn m U) (hy : y ∈ U)
    (v w : EuclideanSpace ℝ (Fin n)) : Plane.ricciLM hm hy v w = ricci m y v w :=
  Plane.ricciLM_apply hm hy v w

/-- **Christoffel symbols of a one-jet.** On the value and the derivative at `y` of any family `m`
of bilinear forms they are the official symbols of `m` at `y`. -/
theorem christoffelOfJet_agreement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    SmoothLimit.christoffelOfJet (m y, fderiv ℝ m y) u v = christoffel m y u v := by
  rw [SmoothLimit.christoffelOfJet_eq, christoffelCLM_apply]

end Published3.Links.InvariantForms
