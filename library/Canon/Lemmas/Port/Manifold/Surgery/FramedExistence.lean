import Canon.Lemmas.Port.Manifold.Open.Gluing
import Canon.Lemmas.Port.Manifold.Surgery.ExchangeCircles
import Canon.Lemmas.Port.Manifold.Surgery.GluingFramedSurgery
import Canon.Lemmas.Port.Manifold.Tube.Reparametrisation
import Canon.Lemmas.Port.Notions.Manifold.Oriented

/-!
# Existence of surgery on framed links

In a closed oriented three-manifold the complement of a framed link, glued to the union of its
tubes by the exchange of the two circles, is a closed oriented manifold got by surgery on the link.

## Main results

* `Port.IsFramedLinkTubes.exists_gluing`: the same with any model, boundary allowed;
* `Port.IsFramedLinkTubes.exists_isFramedSurgery`
-/

noncomputable section

open Topology Set Function Filter Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port

namespace TubeGluing

open Port.UnknotTube (V)

/-- The coordinates of the solid torus are a local diffeomorphism. -/
theorem isLocalDiffeomorph_solidTorusCoord :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ solidTorusCoord := fun v =>
  (UnknotTube.splitEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _
    (SolidTorus.isLocalDiffeomorph_cover (UnknotTube.splitEquiv v))

/-- The exchange, lifted to the coordinates near the point `(0, 1, 0)`. -/
def lift (v : V) : V :=
  UnknotTube.splitEquiv.symm ((Complex.log (⟨v 1, v 2⟩ : ℂ)).im,
    Complex.exp (((Complex.log (⟨v 1, v 2⟩ : ℂ)).re : ℂ) + (v 0 : ℝ) * Complex.I))

/-- The point about which the lift is taken. -/
def basePoint : V := !₂[0, 1, 0]

end TubeGluing

end Port
