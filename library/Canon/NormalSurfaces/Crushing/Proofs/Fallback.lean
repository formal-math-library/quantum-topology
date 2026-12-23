/-
The fallback gluing is a closed manifold.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Fallback
import Canon.NormalSurfaces.Manifold.Proofs.SphericalGluing

/-!
# The fallback gluing as a manifold

Its one vertex is spherical and no edge is reversed, so its space is a closed 3-manifold.

## Main results

* `NormalSurfaces.isClosedManifold_fallbackGluing`.
-/

namespace NormalSurfaces

/-- The space of the fallback gluing is a closed 3-manifold. -/
theorem isClosedManifold_fallbackGluing :
    TopManifold.IsClosedManifold 3 fallbackGluing.space :=
  isClosedManifold_of_isSphericalVertex fallbackGluing hasNoReversedEdge_fallbackGluing
    fun _ => isSphericalVertex_fallbackGluing

end NormalSurfaces
