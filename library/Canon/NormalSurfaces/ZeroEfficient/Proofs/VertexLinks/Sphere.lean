/-
Vertex links in a glued closed 3-manifold.
-/
import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.Spherical

/-!
# Vertex links of a glued closed manifold are spheres

In a gluing of finitely many tetrahedra with a closed 3-manifold as space every vertex has a
linking surface, and it is a 2-sphere.  Its coordinates are connected of Euler characteristic two.

## Main results

* `NormalSurfaces.hasEulerCharacteristic_linkCoordinates_of_isClosedManifold`
* `NormalSurfaces.nonempty_homeomorph_linkSet_of_isClosedManifold`
-/

open Metric TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} [Fintype τ] (g : TetrahedralGluing τ)

/-- The coordinates of every link in a closed manifold have Euler characteristic two. -/
theorem hasEulerCharacteristic_linkCoordinates_of_isClosedManifold
    (hM : TopManifold.IsClosedManifold 3 g.space) (t : τ) (a : Fin 4) :
    g.HasEulerCharacteristic (g.linkCoordinates (g.vertex t a)) 2 :=
  hasEulerCharacteristic_linkCoordinates g
    (isSphericalVertex_of_isClosedManifold g hM (g.tail_cornerClass (t, a)))

/-- Every vertex of a glued closed manifold has a sphere as linking surface. -/
theorem nonempty_homeomorph_linkSet_of_isClosedManifold
    (hM : TopManifold.IsClosedManifold 3 g.space) (t : τ) (a : Fin 4) :
    Nonempty (linkSet g (g.vertex t a) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_linkSet g (g.hasNoReversedEdge_of_isClosedManifold hM)
    (isSphericalVertex_of_isClosedManifold g hM (g.tail_cornerClass (t, a)))

end NormalSurfaces
