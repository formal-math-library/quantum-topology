import Canon.Lemmas.Links3.Proofs.SimplicialComplex.ListedRelators
import Canon.Lemmas.Links3.SimplicialComplex.OneSkeleton

/-!
# The one-skeleton of a listed complex
-/

open LowDimensionalTopology.ListedGroup

namespace Published3.Links.ListedRelators

/-- **The edges of a listed complex**: two labels up to the bound lie in one member exactly when
they are adjacent in the one-skeleton of the complex of the list, or are one and the same vertex. -/
theorem sameMember_iff_adj_oneSkeleton (c : ℕ × List (List ℕ)) (a b : ℕ) :
    SameMember c a b ↔
      (∃ ha hb, (SimplicialComplex.oneSkeleton (listComplex c)).Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
        a = b ∧ {a} ∈ (listComplex c).faces := by
  rw [← exists_mem_listComplex_iff]
  constructor
  · rintro ⟨s, hs, ha, hb⟩
    have ha' := SimplicialComplex.mem_vertices hs ha
    rcases eq_or_ne a b with rfl | h
    · exact .inr ⟨rfl, ha'⟩
    · exact .inl ⟨ha', SimplicialComplex.mem_vertices hs hb, fun e => h (congrArg Subtype.val e),
        s, hs, ha, hb⟩
  · rintro (⟨_, _, h⟩ | ⟨rfl, h⟩)
    · exact h.2
    · exact ⟨{a}, h, Finset.mem_singleton_self a, Finset.mem_singleton_self a⟩

end Published3.Links.ListedRelators
