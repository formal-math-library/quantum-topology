/-
Three meridional surfaces in the solid torus.
-/
import Canon.Lemmas.Published5.SolidTorusLevels.Arcs
import Canon.Lemmas.Published5.SolidTorusLevels.DualKnot
import Canon.Lemmas.Published5.SolidTorusLevels.MeridianDisc
import Canon.Models.Published5.MeridionalSurface

/-!
# Three meridional surfaces in the solid torus

The solid torus is the exterior of the unknot in the 3-sphere, and the annulus where the first
coordinate is imaginary is a sphere with two punctures.  The surgery that exchanges the two
coordinates of the boundary torus makes the solid torus the exterior of another knot.  A second
annulus, near the boundary torus, is a sphere with two punctures on this knot, and a meridian disc
is one with a single puncture.

## Main definitions

* `Published5.SolidTorusLevels.diameterSurface`: the first annulus.
* `Published5.SolidTorusLevels.collarSurface`: the second annulus.
* `Published5.SolidTorusLevels.discSurface`, `Published5.SolidTorusLevels.discSide`: the meridian
  disc and a side of it.
-/

noncomputable section

namespace Published5.SolidTorusLevels

open MeridionalSurface

/-- The annulus `re d = 0`, a sphere with two punctures on the unknot. -/
def diameterSurface : MeridionalSurface unknotTube SolidTorus :=
  ofZeros (TopManifold.isClosedManifold_sphere 3) isOpenEmbedding_unknotTube solidTorusHomeomorph
    solidTorusHomeomorph_boundaryTorus isProperSubmanifold_diameterHeight isPlanar_diameterHeight.2
    exists_diameterHeight_eq_zero crosses_diameterHeight

/-- The annulus `|d| = exp (-re u)`, a sphere with two punctures on the other knot. -/
def collarSurface : MeridionalSurface dualTube SolidTorus :=
  ofZeros isClosedManifold_surgery (Surgery.isOpenEmbedding_tube _ _) dualHomeomorph
    dualHomeomorph_exchangedTorus isProperSubmanifold_collarHeight isPlanar_collarHeight.2
    exists_collarHeight_eq_zero crosses_collarHeight

/-- The meridian disc `u = 1`, a sphere with one puncture on the other knot. -/
def discSurface : MeridionalSurface dualTube SolidTorus :=
  ofZeros isClosedManifold_surgery (Surgery.isOpenEmbedding_tube _ _) dualHomeomorph
    dualHomeomorph_exchangedTorus isProperSubmanifold_argHeight isPlanar_argHeight.2
    ⟨(1, 1), argHeight_eq_zero_iff.2 rfl⟩ crosses_argHeight

/-- The disc with the points of positive argument on its positive side. -/
def discSide : discSurface.Coorientation :=
  .ofCrosses rfl continuousAt_argHeight ⟨(1, 1), argHeight_eq_zero_iff.2 rfl⟩ crosses_argHeight

theorem torus_discSurface (p : Circle × Circle) : discSurface.torus p = exchangedTorus p :=
  discSurface.torus_eq_of_coe_exterior (dualHomeomorph_exchangedTorus p)

end Published5.SolidTorusLevels
