import Canon.Lemmas.Port.Topology.DeckGroup
import Canon.Topology.Covering.Deck

/-!
# Deck transformations: the two descriptions

The homeomorphisms of the total space of a map that keep every point over its image in the base
(`Port.deckTransformations`) are the official deck transformations.
-/

namespace Published3.Links.DeckTransformations

/-- The group of deck transformations of a map is the official one. -/
theorem deckTransformations_agreement {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Port.deckTransformations p = deckTransformations p :=
  SetLike.ext fun _ => funext_iff.symm

end Published3.Links.DeckTransformations
