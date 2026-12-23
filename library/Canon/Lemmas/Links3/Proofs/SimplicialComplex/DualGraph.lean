/-
Facets with a common ridge and the dual graph.
-/
import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Lemmas.Links2.PureComplex
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces

/-!
# Facets with a common ridge

The proofs about Pachner moves call two members of a family of sets adjacent when they have `d`
elements and `d - 1` of them in common.  These are the neighbours in the official dual graph of the
complex that the members with `d` elements generate.
-/

open Published2.Pseudomanifold Published2.PureComplex Published2.SimplicialComplex

namespace Published3.Links.DualGraph

variable {V : Type*} [DecidableEq V] {L : Set (Finset V)} {f g : Finset V}

/-- **Adjacent facets.**  Two members with `n + 1` elements are adjacent exactly when they are
joined by an edge of the dual graph of the complex of dimension `n` that such members generate. -/
theorem ridgeAdj_iff (n : ℕ) : Pachner.RidgeAdj L (n + 1) f g ↔
    ∃ (hf : f ∈ facets (generatedBy {s ∈ L | s.card = n + 1}) n)
      (hg : g ∈ facets (generatedBy {s ∈ L | s.card = n + 1}) n),
      (dualGraph (generatedBy {s ∈ L | s.card = n + 1}) n).Adj ⟨f, hf⟩ ⟨g, hg⟩ := by
  simp only [dualGraph_adj_iff, exists_prop,
    facets_generatedBy (T := {s ∈ L | s.card = n + 1}) fun _ hs => hs.2]
  exact ⟨fun h => ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2.1⟩, Nat.succ_injective h.2.2.2.2⟩,
    fun ⟨hf, hg, h⟩ => ⟨hf.1, hg.1, hf.2, hg.2, congrArg (· + 1) h⟩⟩

/-- The empty set has no ridge. -/
theorem not_ridgeAdj_zero : ¬ Pachner.RidgeAdj L 0 f g :=
  fun h => Nat.succ_ne_zero _ h.2.2.2.2

end Published3.Links.DualGraph
