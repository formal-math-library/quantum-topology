/-
The simplices of a join of simplicial complexes.
-/
import Canon.Published3.SimplicialComplex.Join

/-!
# Facts about joins
-/

namespace Published3

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- The simplices of the join are the nonempty unions of two sets, the first of which is empty or a
simplex of `K` and the second of which is empty or a simplex of `L`. -/
theorem mem_join_iff {L : PreAbstractSimplicialComplex V} {t : Finset V} :
    t ∈ (join K L).faces ↔ t.Nonempty ∧ ∃ a b : Finset V, (a = ∅ ∨ a ∈ K.faces) ∧
      (b = ∅ ∨ b ∈ L.faces) ∧ t = a ∪ b := by
  constructor
  · intro h
    refine ⟨((join K L).isRelLowerSet_faces h).1, ?_⟩
    rcases h with (h | h) | ⟨a, ha, b, hb, rfl⟩
    · exact ⟨t, ∅, Or.inr h, Or.inl rfl, (Finset.union_empty t).symm⟩
    · exact ⟨∅, t, Or.inl rfl, Or.inr h, (Finset.empty_union t).symm⟩
    · exact ⟨a, b, Or.inr ha, Or.inr hb, rfl⟩
  · rintro ⟨hn, a, b, rfl | ha, rfl | hb, rfl⟩
    · simp at hn
    · rw [Finset.empty_union]
      exact Or.inl (Or.inr hb)
    · rw [Finset.union_empty]
      exact Or.inl (Or.inl ha)
    · exact Or.inr ⟨a, ha, b, hb, rfl⟩

end Published3
