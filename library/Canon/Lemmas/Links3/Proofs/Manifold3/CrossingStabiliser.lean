/-
The stabiliser of a crossing in the fundamental group of a double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Peripheral
import Canon.Published3.GroupTheory.TwistedCentralizer

/-!
# The stabiliser of a crossing

The flip of a double along a seam acts on the fundamental group.  The proof of the topological
rigidity of Haken manifolds uses the elements that fix a crossing under the conjugation twisted by
this action.

## Main results

* `Published3.Links.CrossingStabiliser.crossingStabiliser_eq`
-/

namespace Published3.Links.CrossingStabiliser

/-- **The stabiliser of a crossing** is its twisted centraliser for the flip. -/
theorem crossingStabiliser_eq {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (D : LowDimensionalTopology.Doubling X M) (a₀ : D.seam) (c : FundamentalGroup M (D.base a₀)) :
    D.crossingStabiliser a₀ c = twistedCentralizer (D.flipHom a₀) c := by
  ext g
  change g * c = c * D.flipHom a₀ g ↔ g⁻¹ * c * D.flipHom a₀ g = c
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

end Published3.Links.CrossingStabiliser
