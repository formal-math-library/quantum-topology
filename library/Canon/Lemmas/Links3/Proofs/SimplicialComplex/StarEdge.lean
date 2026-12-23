import Canon.Other.Proofs.Lemmas.Manifold.Stellar.EdgeMove
import Canon.SimplicialComplex.Stellar

/-!
# Starring an edge is a stellar subdivision

The proofs about stellar moves work with finite complexes that contain the empty set, and star them
at edges, `Canon.Stellar.starEdge`.  Such a complex is an abstract simplicial complex together with
the empty set, and starring an edge is the official stellar subdivision on this edge.

## Main results

* `Published3.Links.StarEdge.isComplex_iff_exists`: the complexes of the proofs are the finite
  abstract simplicial complexes.
* `Published3.Links.StarEdge.starEdge_insert_empty`: the two subdivisions agree.
-/

namespace Published3.Links.StarEdge

variable {V : Type*}

/-- The complexes of the proofs are the abstract simplicial complexes with finitely many faces, with
the empty set added. -/
theorem isComplex_iff_exists (A : Set (Finset V)) :
    Canon.Stellar.IsComplex A ↔
      ∃ K : PreAbstractSimplicialComplex V, K.faces.Finite ∧ A = insert ∅ K.faces := by
  constructor
  · intro h
    refine ⟨⟨A \ {∅}, fun s hs => ⟨Finset.nonempty_iff_ne_empty.2 hs.2, fun t hts ht =>
      ⟨h.mono hs.1 hts, Finset.nonempty_iff_ne_empty.1 ht⟩⟩⟩, h.finite.sdiff, ?_⟩
    simp [Set.insert_eq_of_mem h.empty_mem]
  · rintro ⟨K, hK, rfl⟩
    refine ⟨hK.insert _, Set.mem_insert _ _, fun {s t} hs hts => ?_⟩
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact Set.mem_insert _ _
    · rcases hs with rfl | hs
      · exact absurd (Finset.subset_empty.1 hts) ht.ne_empty
      · exact Or.inr ((K.isRelLowerSet_faces hs).2 hts ht)

/-- **Starring an edge.**  Let `w` be a new vertex, which is neither a vertex of the complex `K` nor
one of `u` and `v`.  Starring `K`, with the empty set added, at the edge `uv` gives the stellar
subdivision of `K` on this edge with new vertex `w`, with the empty set added. -/
theorem starEdge_insert_empty [DecidableEq V] (K : PreAbstractSimplicialComplex V) {u v w : V}
    (hw : w ∉ K.vertices) (hu : w ≠ u) (hv : w ≠ v) :
    Canon.Stellar.starEdge u v w (insert ∅ K.faces) =
      insert ∅ (K.stellarSubdivisionB {u, v} w).faces := by
  have hnew : ∀ s ∈ K.faces, w ∉ s := fun s hs hws => hw <|
    (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hws) (Finset.singleton_nonempty w)
  ext s
  by_cases hws : w ∈ s
  · have hsub : {u, v} ⊆ s.erase w ↔ {u, v} ⊆ s := by
      simp [Finset.insert_subset_iff, hu.symm, hv.symm]
    have hK : s ∉ K.faces := fun h => hnew s h hws
    simp [Canon.Stellar.starEdge, PreAbstractSimplicialComplex.stellarSubdivisionB, hws, hsub, hK,
      Finset.ne_empty_of_mem hws]
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [Canon.Stellar.starEdge]
    · simp [Canon.Stellar.starEdge, PreAbstractSimplicialComplex.stellarSubdivisionB, hws,
        hs.ne_empty, and_comm]

end Published3.Links.StarEdge
