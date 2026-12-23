import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CupPairing
import Canon.Lemmas.FurtherNotions.SimplicialCocycle

/-!
# Labels of the edges of a simplicial complex

The proofs about pseudo-isotopies list the triangles of a simplicial complex, each with its vertices
in increasing order, and label the increasing pairs of vertices by elements of a group that multiply
on the triangles. These are the official 1-cocycles, read on the edges in their increasing
direction.

## Main results

* `Published3.Links.OneCocycle.isLabelling_iff`: the agreement.
-/

namespace Published3.Links.OneCocycle

open LowDimensionalTopology.BoundarySign (IsLabelling)
open Published2 (SimplicialCocycle)

/-- **Labellings agree.** If `U` lists the triangles of the simplicial complex `K` with increasing
vertices, the labels `l` of the increasing pairs multiply on the triangles exactly when they are, on
the edges of `K`, the values of an official 1-cocycle, and then of only one. -/
theorem isLabelling_iff {G : Type*} [Group G] (K : AbstractSimplicialComplex ℕ)
    {U : List (List ℕ)}
    (hU : ∀ u, u ∈ U ↔ ∃ a b c, a < b ∧ b < c ∧ u = [a, b, c] ∧ {a, b, c} ∈ K) (l : ℕ → ℕ → G) :
    IsLabelling U l ↔
      ∃! c : SimplicialCocycle K G, ∀ a b, a < b → {a, b} ∈ K → c a b = l a b := by
  rw [SimplicialCocycle.existsUnique_iff_of_lt]
  constructor
  · exact fun h a b c hab hbc hs => h [a, b, c] ((hU _).2 ⟨a, b, c, hab, hbc, rfl, hs⟩)
  · intro h u hu
    obtain ⟨a, b, c, hab, hbc, rfl, hs⟩ := (hU u).1 hu
    exact h a b c hab hbc hs

end Published3.Links.OneCocycle
