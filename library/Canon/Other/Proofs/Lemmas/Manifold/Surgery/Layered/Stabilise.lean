import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Core

/-!
# Stabilised nodes

A word presenting a node of the graph of splittings gives, for every node to which a stabilisation
of it is moved, a word one genus up presenting that node, with the same layered link up to Kirby
equivalence.

## Main results

* `SplittingNode.exists_isPresentedBy_of_stabilisation`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A node to which a stabilisation of a presented node is moved is presented one genus up, with
the same layered link up to Kirby equivalence. -/
theorem SplittingNode.exists_isPresentedBy_of_stabilisation (M : ClosedOrientedManifold 3) (g : ℕ)
    (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier)) (N N' : SplittingNode M)
    (V : Set M.carrier) (hw : N.IsPresentedBy s w) (hgenus : N'.genus = g + 1)
    (hV : IsStabilisationSet N.middle.lowSide V) (hmove : IsFlowMovable 3 V N'.middle.lowSide) :
    ∃ (s' : LayeredSetting (g + 1)) (w' : List (SignedBand s'.surface.carrier)),
      N'.IsPresentedBy s' w' ∧
        (s.collar.layeredLink w).IsKirbyEquivalent (s'.collar.layeredLink w') := by
  obtain ⟨-, hgood, hp⟩ := hw
  obtain ⟨e, he, heV⟩ := hmove.exists_diffeomorph
  have := N'.middle.connectedSpace
  obtain ⟨Bd⟩ := N'.middle.nonempty_saddleBands
  obtain ⟨s', w', hgood', hp', hlink⟩ := s.exists_stabilised hgood (hp.map_diffeomorph e he)
    (heV ▸ hV.image e) N'.middle.surface N'.middle.isSideCollar
    N'.middle.preservesOrientation
    (Bd.cutVertex (Finset.equivFinOfCardEq hgenus).symm)
  exact ⟨s', w', ⟨hgenus, hgood', hp'⟩, hlink⟩

end Canon
