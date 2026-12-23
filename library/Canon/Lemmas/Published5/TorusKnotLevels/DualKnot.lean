/-
The exterior of a torus knot as the exterior of a second knot.
-/
import Canon.Lemmas.Published5.TorusKnotLevels.Heights
import Canon.Lemmas.Published5.TorusSurgery
import Canon.Lemmas.Published5.TubeExtension

/-!
# The exterior of a torus knot as the exterior of a second knot

The surgery on the torus knot `(z, z²) / √2` of the 3-sphere that exchanges the two coordinates of
the boundary torus yields a closed 3-manifold, and the core of the new solid torus in it is a knot
with the same exterior.

## Main definitions and results

* `Published5.TorusKnotLevels.knotTube`, `Published5.TorusKnotLevels.dualTube`: tubular
  neighbourhoods of the two knots.
* `Published5.TorusKnotLevels.knotHomeomorph`, `Published5.TorusKnotLevels.dualHomeomorph`: the
  homeomorphisms with their exteriors.
-/

open TopManifold

noncomputable section

namespace Published5.TorusKnotLevels

/-- A tubular neighbourhood of the torus knot. -/
def knotTube : Circle × ℂ → Sphere := IsTube.extension tube (3 / 2)

theorem isOpenEmbedding_knotTube : Topology.IsOpenEmbedding knotTube :=
  isTube_tube.isOpenEmbedding_extension

/-- The exterior of the knot. -/
def knotHomeomorph : Exterior ≃ₜ Knot.neighbourhoodExterior knotTube :=
  isTube_tube.exteriorHomeomorph

theorem knotHomeomorph_boundaryTorus (p : Circle × Circle) :
    (knotHomeomorph (boundaryTorus p) : Sphere) = knotTube (p.1, p.2) :=
  isTube_tube.coe_exteriorHomeomorph_torus p

/-- A tubular neighbourhood of the knot that surgery on the torus knot yields, when the two
coordinates of the boundary torus are exchanged. -/
abbrev dualTube := Surgery.tube isOpenEmbedding_knotTube (.prodComm _ _)

/-- The exterior of this knot is the same. -/
def dualHomeomorph : Exterior ≃ₜ Knot.neighbourhoodExterior dualTube :=
  knotHomeomorph.trans (Surgery.exterior isOpenEmbedding_knotTube (.prodComm _ _))

theorem dualHomeomorph_exchangedTorus (p : Circle × Circle) :
    (dualHomeomorph (exchangedTorus p) : Surgery isOpenEmbedding_knotTube (.prodComm _ _)) =
      dualTube (p.1, p.2) := by
  have h : exchangedTorus p = boundaryTorus p.swap := rfl
  rw [h, dualHomeomorph, Homeomorph.trans_apply]
  exact Surgery.coe_exterior_eq_tube _ _ (knotHomeomorph_boundaryTorus p.swap)

theorem isClosedManifold_surgery :
    IsClosedManifold 3 (Surgery isOpenEmbedding_knotTube (.prodComm _ _)) :=
  Surgery.isClosedManifold _ _ (isClosedManifold_sphere 3)

end Published5.TorusKnotLevels
