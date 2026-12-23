/-
A simplex as a simplicial complex, and the bistellar move that puts a vertex on a segment.
-/
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Simplices as complexes

Small complexes for the examples on stellar exchanges.
-/

namespace Published3

open PreAbstractSimplicialComplex

/-- The simplex with the vertices `A` as a complex: all its faces. -/
def closedSimplex {V : Type*} (A : Finset V) : PreAbstractSimplicialComplex V where
  faces := {t | t.Nonempty ∧ t ⊆ A}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩

/-- The path with the edges from `0` to `2` and from `2` to `1`. -/
def path : PreAbstractSimplicialComplex ℕ :=
  closedSimplex {0, 2} ⊔ closedSimplex {1, 2}

/-- The complex of a segment is finite. -/
theorem finite_faces_closedSimplex {V : Type*} (A : Finset V) : (closedSimplex A).faces.Finite :=
  A.powerset.finite_toSet.subset fun _ ht => Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2)

/-- A bistellar move puts a vertex on a segment. -/
theorem isBistellarMoveOfDim_path : IsBistellarMoveOfDim 1 (closedSimplex {0, 1}) path := by
  refine ⟨{0, 1}, {2}, ⟨by decide, le_rfl⟩, by decide, by decide, fun h => absurd h.2 (by decide),
    Set.ext fun t => iff_of_false (fun h => ?_) fun h => ?_, by decide,
    PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)⟩
  · obtain ⟨x, hx⟩ := h.1
    exact Finset.disjoint_left.1 h.2.1 hx (h.2.2.2 (Finset.mem_union_left _ hx))
  · have := Finset.card_lt_card h.2
    rw [Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at this
    exact h.1.ne_empty this
  · have h1 : t ∈ path.faces ↔ t.Nonempty ∧ (t ⊆ {0, 2} ∨ t ⊆ {1, 2}) := and_or_left.symm
    have h2 : t ∈ (bistellarFlip (closedSimplex {0, 1} : PreAbstractSimplicialComplex ℕ)
        {0, 1} {2}).faces ↔ t.Nonempty ∧ t ⊆ {0, 1, 2} ∧ ¬ {0, 1} ⊆ t := by
      refine ⟨?_, fun h => Or.inr h⟩
      rintro (h | h)
      · exact ⟨h.1.1, h.1.2.trans (by decide), h.2⟩
      · exact h
    have h3 : ∀ t ∈ Finset.powerset ({0, 1, 2} : Finset ℕ),
        (t ⊆ {0, 2} ∨ t ⊆ {1, 2} ↔ ¬ {0, 1} ⊆ t) := by decide
    rw [h1, h2]
    refine and_congr_right fun _ =>
      ⟨fun h => ?_, fun h => (h3 t (Finset.mem_powerset.2 h.1)).2 h.2⟩
    have : t ⊆ {0, 1, 2} := h.elim (fun h => h.trans (by decide)) fun h => h.trans (by decide)
    exact ⟨this, (h3 t (Finset.mem_powerset.2 this)).1 h⟩

end Published3
