import Canon.Other.Proofs.FiniteType.JacobiSpace

/-!
# The degree of Jacobi diagrams in the relations

Isomorphisms and the moves AS, IHX and STU keep the degree, so all terms of a relation have one
degree.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {X : Skeleton} {C : Type*}

namespace JacobiDiagram

/-- Isomorphic diagrams have the same degree. -/
theorem Iso.degree_eq {D D' : JacobiDiagram X C} (e : D.Iso D') : D.degree = D'.degree := by
  simp only [degree, Fin.equiv_iff_eq.1 ⟨e.vertexEquiv⟩, Fin.equiv_iff_eq.1 ⟨e.legEquiv⟩,
    e.numPoints_eq]

/-- Merging two points keeps the degree. -/
theorem degree_mergePoints (T : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < T.numPoints x) : (T.mergePoints x p hp).degree = T.degree := by
  have h : ∑ y, (T.mergePoints x p hp).numPoints y + 1 = ∑ y, T.numPoints y := by
    show (∑ y, if y = x then T.numPoints y - 1 else T.numPoints y) + 1 = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun y => T.numPoints y) (Finset.mem_univ x), if_pos rfl,
      Finset.sum_congr (g := fun y => T.numPoints y) rfl fun y hy =>
        if_neg (Finset.ne_of_mem_erase hy)]
    omega
  simp only [degree, ← h]
  congr 1
  show T.numVertices + 1 + _ + T.numLegs = _
  omega

end JacobiDiagram

/-- All terms of a relation have one degree. -/
theorem exists_degree_eq_of_mem_jacobiRelations {R : Type*} [CommRing R]
    {r : JacobiDiagram X C →₀ R} (hr : r ∈ jacobiRelations R) :
    ∃ n, ∀ D ∈ r.support, D.degree = n := by
  classical
  rcases hr with ((⟨D, D', ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, -, -, rfl⟩) |
    ⟨T, x, p, hp, rfl⟩
  · refine ⟨D.degree, fun E hE => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hE) with h | h <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exact e.degree_eq.symm
  · refine ⟨D.degree, fun E hE => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hE) with h | h <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    rfl
  · refine ⟨D.degree, fun E hE => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hE) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h <;>
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      rfl
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      rfl
  · refine ⟨T.degree, fun E hE => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hE) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_sub h) with h | h <;>
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      exact T.degree_mergePoints x p hp
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      rfl

end Canon.FiniteType
