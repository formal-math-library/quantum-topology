import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The middle surface of a flow with one source and one sink

Off the lower and upper graphs the flow of a `HeegaardFlow` is free and proper, so that part of the
manifold is a closed surface times the line, with the flow as translation.

## Main definitions

* `HeegaardFlow.MiddleSurface H`: the surface with its collar;
* `HeegaardFlow.lowRegion H`: the complement of the upper graph.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow

variable {M : ClosedOrientedManifold 3} (H : HeegaardFlow M)

/-- A closed connected oriented surface with an orientation-preserving identification of its
product with the line with the complement of both graphs, the flow translating the line. -/
structure MiddleSurface where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The identification. -/
  collar : surface.carrier × ℝ → M.carrier
  connectedSpace : ConnectedSpace surface.carrier
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar
  injective : Function.Injective collar
  range_eq : range collar = (H.lowGraph ∪ H.highGraph)ᶜ
  flow_collar : ∀ p s t, H.flow t (collar (p, s)) = collar (p, t + s)
  preservesOrientation : ∀ z, PreservesOrientation
    (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) collar z).toLinearMap
    (prodOrientation (surface.orientation.orient z.1) realOrientation)
    (M.orientation.orient (collar z))

/-- The part below: the complement of the upper graph, swept out by the basins of the source and
of the saddles of index one. -/
def lowRegion : Set M.carrier := H.highGraphᶜ

end Canon.HeegaardFlow
