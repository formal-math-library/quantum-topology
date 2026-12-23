import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.EveryKnot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.NormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Hard
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgeryMove

/-!
# Kirby equivalence and homeomorphy of surgeries

A blow-up is surgery on an unknot and a band slide is an exchange of arcs in a tube, and exchanges
are trivial, so Kirby equivalent links are Fenn–Rourke equivalent and present homeomorphic
manifolds. Conversely homeomorphic surgeries are diffeomorphic and diffeomorphic ones come from
Kirby equivalent links.

## Main results

* `Canon.SpatialFramedLink.IsKirbyEquivalent.isFennRourkeEquivalent`
* `Canon.SpatialFramedLink.IsKirbyEquivalent.areOrientedHomeomorphic`
* `Canon.AreOrientedHomeomorphic.exists_diffeomorph`
* `Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`
* `Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isFennRourkeEquivalent`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- A Kirby move keeps the Fenn–Rourke class. -/
theorem IsKirbyMove.isFennRourkeEquivalent (h : L.IsKirbyMove L')
    : L.IsFennRourkeEquivalent L' := by
  rcases h with h | h | ⟨A, B, hA, hAB, hB⟩
  · exact .rel _ _ (.inr (.inr h.isUnknotSurgery))
  · exact .rel _ _ (.inr (.inl h.isUnknotSurgery))
  · obtain ⟨G, P, Q, hPQ, hAP, hBQ⟩ := hAB.exists_isTubeExchange
    have hfr : IsFrameMap G := let ⟨_, _, _, _, h⟩ := hPQ; h.isFrameMap
    have h1 : scaledTube G 1 = G := by funext x w; simp [scaledTube]
    exact .trans _ _ _ (.rel _ _ (.inl (hA.trans hAP)))
      (.trans _ _ _ (hfr.hasTrivialExchanges 1 one_pos P Q (by rwa [h1]))
        (.rel _ _ (.inl (hBQ.symm.trans hB))))

/-- Kirby equivalent links are Fenn–Rourke equivalent. -/
theorem IsKirbyEquivalent.isFennRourkeEquivalent (h : L.IsKirbyEquivalent L') :
    L.IsFennRourkeEquivalent L' := by
  induction h with
  | rel a b h => exact h.elim (fun h => .rel _ _ (.inl h)) fun h => h.isFennRourkeEquivalent
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Kirby equivalent links present orientation-preservingly homeomorphic manifolds. -/
theorem IsKirbyEquivalent.areOrientedHomeomorphic {M M' : ClosedOrientedManifold 3}
    (h : L.IsKirbyEquivalent L') (hM : L.IsSurgeryPresentation M.orientation)
    (hM' : L'.IsSurgeryPresentation M'.orientation) :
    AreOrientedHomeomorphic M.orientation M'.orientation :=
  h.isFennRourkeEquivalent.areOrientedHomeomorphic hM hM'

end SpatialFramedLink

open SpatialFramedLink

/-- Orientation-preservingly homeomorphic closed connected three-manifolds are
orientation-preservingly diffeomorphic. -/
theorem AreOrientedHomeomorphic.exists_diffeomorph {M N : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (h : AreOrientedHomeomorphic N.orientation M.orientation) :
    ∃ f : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving N.orientation M.orientation f := by
  obtain ⟨e, he⟩ := h
  have : ConnectedSpace N.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  exact exists_diffeomorph_of_homeomorph N.orientation M.orientation e he

namespace SpatialFramedLink.IsSurgeryPresentation

variable {L L' : SpatialFramedLink} {M M' : ClosedOrientedManifold 3}

/-- Presented manifolds are orientation-preservingly homeomorphic exactly for Kirby equivalent
links. -/
theorem areOrientedHomeomorphic_iff_isKirbyEquivalent
    (hM : L.IsSurgeryPresentation M.orientation) (hM' : L'.IsSurgeryPresentation M'.orientation) :
    AreOrientedHomeomorphic M.orientation M'.orientation ↔ L.IsKirbyEquivalent L' := by
  refine ⟨fun h => ?_, fun h => h.areOrientedHomeomorphic hM hM'⟩
  have := hM.connectedSpace
  obtain ⟨f, hf⟩ := h.symm.exists_diffeomorph
  exact hM.isKirbyEquivalent hM' f hf

/-- Presented manifolds are orientation-preservingly homeomorphic exactly for Fenn–Rourke
equivalent links. -/
theorem areOrientedHomeomorphic_iff_isFennRourkeEquivalent
    (hM : L.IsSurgeryPresentation M.orientation) (hM' : L'.IsSurgeryPresentation M'.orientation) :
    AreOrientedHomeomorphic M.orientation M'.orientation ↔ L.IsFennRourkeEquivalent L' :=
  ⟨fun h => ((hM.areOrientedHomeomorphic_iff_isKirbyEquivalent hM').1 h).isFennRourkeEquivalent,
    fun h => h.areOrientedHomeomorphic hM hM'⟩

end SpatialFramedLink.IsSurgeryPresentation

end Canon
