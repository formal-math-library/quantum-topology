import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Birth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Compare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Converse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Layer
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MeaningNode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SettingExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise

/-!
# Links with diffeomorphic surgeries are Kirby equivalent

The layered links, the chain of splittings, their presenting words and the stabilisations are put
into the assembly, with the comparison of two presentations of one middle surface.

## Main results

* `SpatialFramedLink.IsSurgeryPresentation.isKirbyEquivalent`: the only-if direction of Kirby's
  theorem for diffeomorphic surgeries.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Links presenting manifolds related by an orientation-preserving diffeomorphism are Kirby
equivalent. -/
theorem SpatialFramedLink.IsSurgeryPresentation.isKirbyEquivalent {L L' : SpatialFramedLink}
    {M M' : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (hM : L.IsSurgeryPresentation M.orientation) (hM' : L'.IsSurgeryPresentation M'.orientation)
    (f : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hf : IsOrientationPreserving M'.orientation M.orientation f) : L.IsKirbyEquivalent L' :=
  isKirbyEquivalent_of_diffeomorph exists_isGoodWord_isIsotopicUnoriented
    LayeredSetting.exists_splittingNode_isPresentedBy
    (fun _ _ N => N.exists_isPresentedBy) (fun _ _ N N' => SplittingNode.eqvGen_isEdge N N')
    (fun _ _ _ _ _ _ _ hN hN' =>
      LayeredSetting.isKirbyEquivalent_of_presents
        (fun _ _ N x y hg => N.isNeutralChain_of_boundDisjointDiscsIn hg x y)
        (fun _ s => s.exists_dualWord)
        (fun _ s _ _ _ hl hl' hv h =>
          have := s.connectedSpace
          s.equivalent_append_of_reflTransGen
            (s.collar.hasTwistMoves _) s.isLowerSystem_low hl hl' hv h)
        (fun _ s s' φ hφ hl hh w _ => s.isKirbyEquivalent_map_of_neutralChain s' φ hφ hl hh w)
        hN hN')
    SplittingNode.exists_isPresentedBy_of_stabilisation hM hM' f hf

end Canon
