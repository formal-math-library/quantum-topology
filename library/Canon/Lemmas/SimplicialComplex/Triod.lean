/-
Three edges with a common end.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# The triod

`Geometry.SimplicialComplex.triod` is the abstract complex on `Fin 4` with the three edges
`{0, 1}`, `{0, 2}` and `{0, 3}`: three edges with the common end `0`. The faces that miss `0` and
together with `0` form a face are the three other vertices. The file depends on Mathlib alone.
-/

namespace Geometry.SimplicialComplex

/-- The abstract complex on `Fin 4` whose faces are the four vertices and the three edges that
join `0` to the other vertices. -/
def triod : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s.card ≤ 1 ∨ (0 ∈ s ∧ s.card ≤ 2))}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    rcases hs.2 with h | ⟨h0, h2⟩
    · exact Or.inl ((Finset.card_le_card hts).trans h)
    · by_cases h1 : t.card ≤ 1
      · exact Or.inl h1
      · have hcard : s.card ≤ t.card := by omega
        rw [Finset.eq_of_subset_of_card_le hts hcard]
        exact Or.inr ⟨h0, h2⟩

/-- In the triod, the faces that miss the vertex `0` and together with it form a face are the
three other vertices. -/
theorem setOf_mem_faces_triod_disjoint :
    {u | u ∈ triod.faces ∧ Disjoint {0} u ∧ {0} ∪ u ∈ triod.faces} =
      ({{1}, {2}, {3}} : Set (Finset (Fin 4))) := by
  ext u
  simp only [triod, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert u
  decide

end Geometry.SimplicialComplex
