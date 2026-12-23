/-
The solid torus as the exterior of a second knot.
-/
import Canon.Lemmas.Published5.SolidTorusLevels.UnknotTube
import Canon.Lemmas.Published5.TorusSurgery

/-!
# The solid torus as the exterior of a second knot

The surgery on the unknot that exchanges the two coordinates of the boundary torus yields a closed
3-manifold, and the core of the new solid torus in it is a knot with the same exterior.

## Main definitions and results

* `Published5.SolidTorusLevels.dualTube`: a tubular neighbourhood of this knot.
* `Published5.SolidTorusLevels.dualHomeomorph`: the homeomorphism of the solid torus with the
  exterior.
-/

noncomputable section

namespace Published5.SolidTorusLevels

/-- A tubular neighbourhood of the knot that surgery on the unknot yields, when the two coordinates
of the boundary torus are exchanged. -/
abbrev dualTube := Surgery.tube isOpenEmbedding_unknotTube (.prodComm _ _)

/-- The solid torus is the exterior of this knot, too. -/
def dualHomeomorph : SolidTorus ≃ₜ Knot.neighbourhoodExterior dualTube :=
  solidTorusHomeomorph.trans (Surgery.exterior isOpenEmbedding_unknotTube (.prodComm _ _))

theorem dualHomeomorph_exchangedTorus (p : Circle × Circle) :
    (dualHomeomorph (exchangedTorus p) : Surgery isOpenEmbedding_unknotTube (.prodComm _ _)) =
      dualTube (p.1, p.2) :=
  Surgery.coe_exterior_eq_tube _ _ (solidTorusHomeomorph_boundaryTorus p.swap)

theorem isClosedManifold_surgery :
    TopManifold.IsClosedManifold 3 (Surgery isOpenEmbedding_unknotTube (.prodComm _ _)) :=
  Surgery.isClosedManifold _ _ (TopManifold.isClosedManifold_sphere 3)

end Published5.SolidTorusLevels
