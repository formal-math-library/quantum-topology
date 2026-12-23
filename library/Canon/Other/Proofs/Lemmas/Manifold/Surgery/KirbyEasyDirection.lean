import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# Kirby moves keep the surgery manifold

Exchanges of arcs in tubes about every knot are trivial, so Kirby equivalent framed links are
Fenn–Rourke equivalent and present orientation-preservingly diffeomorphic manifolds.

## Main results

* `Canon.SpatialFramedLink.IsKirbyEquivalent.exists_diffeomorph`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- Kirby equivalent framed links present orientation-preservingly diffeomorphic closed
manifolds. -/
theorem SpatialFramedLink.IsKirbyEquivalent.exists_diffeomorph {L L' : SpatialFramedLink}
    (h : L.IsKirbyEquivalent L') {X Y : ClosedOrientedManifold 3}
    (hX : L.IsSurgeryPresentation X.orientation) (hY : L'.IsSurgeryPresentation Y.orientation) :
    ∃ f : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      IsOrientationPreserving X.orientation Y.orientation f :=
  h.isFennRourkeEquivalent.exists_diffeomorph hX hY

end Canon

end
