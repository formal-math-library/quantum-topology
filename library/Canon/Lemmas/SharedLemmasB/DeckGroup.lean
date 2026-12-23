import Canon.Lemmas.Manifold3.ColourCover.Lifted
import Canon.Topology.Covering.Deck

/-!
# The two definitions of the group of deck transformations agree

One asks that a point and its translate have one image in the base, for every point, the other
that the two maps to the base are equal.  So what is proved of the one group holds of the other:
that of a simply connected covering is transitive on the fibres.
-/

namespace SharedLemmasB

variable {E X : Type*} [TopologicalSpace E]

/-- The two groups of deck transformations of a map are one subgroup of the homeomorphisms of the
total space. -/
theorem deckTransformations_eq (p : E → X) :
    Port.deckTransformations p = deckTransformations p :=
  SetLike.ext fun _ => ⟨funext, congrFun⟩

/-- A simply connected, locally path connected covering is normal. -/
theorem isNormalCovering [TopologicalSpace X] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p) : IsNormalCovering p where
  isCoveringMap := hp
  exists_deck e e' h := by
    obtain ⟨g, hg⟩ := Port.exists_deckTransformation_apply_eq hp h.symm
    exact ⟨g.1, deckTransformations_eq p ▸ g.2, hg⟩

end SharedLemmasB
