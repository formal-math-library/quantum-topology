/-
Moves on clockwise edges of a polygonal link and the variants of the link.
-/
import Canon.Lemmas.PLAlexander.Move

/-!
# Moves on clockwise edges carried to variants of a polygonal link

A variant of a polygonal link is obtained by moving its vertices (`PolyLink.mapVertices`). A
move on a clockwise edge that avoids a set `Q` (`PolyLink.NegMove`) is a move of every embedded
variant of the link whose vertex map fixes the end points of the clockwise edges and keeps the
link inside the union of the link and `Q`.

## Main results

* `PolyLink.NegMove.mapVertices`: one move carried to a variant.
* `PolyLink.mapVertices_of_negMoves`: a chain of moves carried to a variant.
-/

namespace PolyLink

variable {n : ℕ}

/-- The polygonal link `P'` arises from `P` by one move on a clockwise edge `A B` that avoids the
set `Q`: a new vertex `C` is put in between the end points of an edge `A B` running clockwise
about the axis, where either `C` is an interior point of the edge, or `C` is off the line through
`A` and `B`, the triangle `A B C` meets `P` only in points of the edge `A B`, and the triangle
does not meet `Q`. -/
def NegMove (Q : Set R3) (P P' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A B C : R3) (l : List R3), (P i).IsRotated (A :: B :: l) ∧
    P' = Function.update P i (A :: C :: B :: l) ∧ cross2 A B < 0 ∧
    (C ∈ openSegment ℝ A B ∨
      ((∀ t : ℝ, C ≠ A + t • (B - A)) ∧
        (∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) ∧
        ∀ x ∈ triangle A B C, x ∉ Q))

/-- A move on a clockwise edge that avoids a set is a move. -/
theorem NegMove.move {Q : Set R3} {P P' : PolyLink n} (h : NegMove Q P P') : Move P P' := by
  obtain ⟨i, A, B, C, l, hrot, rfl, -, hC | ⟨hC, hT, -⟩⟩ := h
  · exact ⟨i, A, B, C, l, hrot, rfl, Or.inl hC⟩
  · exact ⟨i, A, B, C, l, hrot, rfl, Or.inr ⟨hC, hT⟩⟩

/-- The polygonal link whose vertices are the images of the vertices of `P` under `S`. -/
def mapVertices (S : R3 → R3) (P : PolyLink n) : PolyLink n := fun i => (P i).map S

/-- The vertex list of a component of a variant of a polygonal link. -/
theorem mapVertices_apply (S : R3 → R3) (P : PolyLink n) (i : Fin n) :
    P.mapVertices S i = (P i).map S := rfl

/-- The variant of a link with a new vertex: the images of the vertices, when the three vertices
at the new one are not moved. -/
theorem mapVertices_update {S : R3 → R3} (P : PolyLink n) (i : Fin n) {A B C : R3} (l : List R3)
    (hA : S A = A) (hB : S B = B) (hC : S C = C) :
    mapVertices S (Function.update P i (A :: C :: B :: l)) =
      Function.update (P.mapVertices S) i (A :: C :: B :: l.map S) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [mapVertices, hA, hB, hC]
  · simp [mapVertices, Function.update_of_ne hji]

/-- The apex of a move is not a vertex of the link. -/
theorem NegMove.apex_notMem {Q : Set R3} {P : PolyLink n} (hP : P.Embedded) {i : Fin n}
    {A B C : R3} {l : List R3} (hrot : (P i).IsRotated (A :: B :: l))
    (hC : C ∈ openSegment ℝ A B ∨
      ((∀ t : ℝ, C ≠ A + t • (B - A)) ∧
        (∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) ∧
        ∀ x ∈ triangle A B C, x ∉ Q)) (j : Fin n) : C ∉ P j := by
  intro hCj
  have hABe : (A, B) ∈ P.edges := mem_edges_of_isRotated hrot
  have hAB : A ≠ B := hP.fst_ne_snd (e := (A, B)) hABe
  have hCseg : C ∈ segment ℝ A B := by
    rcases hC with hC | ⟨-, hT, -⟩
    · exact openSegment_subset_segment ℝ A B hC
    · obtain ⟨w, hw⟩ := exists_mem_edges_of_mem hCj
      refine hT C ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, by norm_num, by simp⟩
        (left_mem_carrier (e := (C, w)) hw)
  rcases hC with hC | ⟨hC, -, -⟩
  · rcases hP.eq_of_mem_segment hCj hABe hCseg with h | h
    · simp only at h
      rw [h] at hC
      exact hAB (left_mem_openSegment_iff.1 hC)
    · simp only at h
      rw [h] at hC
      exact hAB (right_mem_openSegment_iff.1 hC)
  · obtain ⟨s, -, -, hs⟩ := mem_segment_iff.1 hCseg
    exact hC s hs

/-- **A move on a clockwise edge that avoids `Q` is a move of every variant of the link inside
`Q`.** Let `S` move only vertices of `P`, none of them an end point of a clockwise edge, such that
the link `P.mapVertices S` is embedded and lies in the union of `P` and `Q`. Then a move of `P`
on a clockwise edge that avoids `Q` is a move of `P.mapVertices S`, and the new links have the
same properties. -/
theorem NegMove.mapVertices {Q : Set R3} {P P' : PolyLink n} (h : NegMove Q P P')
    (hP : P.Embedded) {S : R3 → R3} (hS : ∀ p, S p ≠ p → ∃ i, p ∈ P i)
    (hfix : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → S e.1 = e.1 ∧ S e.2 = e.2)
    (hemb : (P.mapVertices S).Embedded) (hcar : (P.mapVertices S).carrier ⊆ P.carrier ∪ Q) :
    Move (P.mapVertices S) (P'.mapVertices S) ∧ (∀ p, S p ≠ p → ∃ i, p ∈ P' i) ∧
      (∀ e ∈ P'.edges, cross2 e.1 e.2 < 0 → S e.1 = e.1 ∧ S e.2 = e.2) ∧
      (P'.mapVertices S).Embedded ∧ (P'.mapVertices S).carrier ⊆ P'.carrier ∪ Q := by
  obtain ⟨i, A, B, C, l, hrot, rfl, hneg, hC⟩ := h
  have hABe : (A, B) ∈ P.edges := mem_edges_of_isRotated hrot
  obtain ⟨hSA, hSB⟩ := hfix (A, B) hABe hneg
  simp only at hSA hSB
  -- the apex is not moved
  have hSC : S C = C := by
    by_contra hne
    obtain ⟨j, hj⟩ := hS C hne
    exact NegMove.apex_notMem hP hrot hC j hj
  have hrot' : (P.mapVertices S i).IsRotated (A :: B :: l.map S) := by
    have := hrot.map S
    rwa [List.map_cons, List.map_cons, hSA, hSB] at this
  have hupd := PolyLink.mapVertices_update (S := S) P i l hSA hSB hSC
  have hABe' : (A, B) ∈ (P.mapVertices S).edges := mem_edges_of_isRotated hrot'
  -- the move of the variant
  have hmove : Move (P.mapVertices S)
      (PolyLink.mapVertices S (Function.update P i (A :: C :: B :: l))) := by
    refine ⟨i, A, B, C, l.map S, hrot', hupd, ?_⟩
    rcases hC with hC | ⟨hC, hT, hQ⟩
    · exact Or.inl hC
    · refine Or.inr ⟨hC, fun x hx hxS => ?_⟩
      rcases hcar hxS with hxP | hxQ
      · exact hT x hx hxP
      · exact absurd hxQ (hQ x hx)
  refine ⟨hmove, ?_, ?_, hmove.embedded hemb, ?_⟩
  · -- only vertices are moved
    intro p hp
    obtain ⟨j, hj⟩ := hS p hp
    refine ⟨j, ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have : p ∈ A :: B :: l := hrot.mem_iff.1 hj
      rcases List.mem_cons.1 this with rfl | this
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)
    · rwa [Function.update_of_ne hji]
  · -- the end points of clockwise edges are not moved
    intro e he hecw
    rcases (mem_edges_insert hP hrot C).1 he with rfl | rfl | ⟨he', -⟩
    · exact ⟨hSA, hSC⟩
    · exact ⟨hSC, hSB⟩
    · exact hfix e he' hecw
  · -- the variant stays inside the link and `Q`
    rw [hupd]
    rintro x ⟨e, he, hx⟩
    have hAC : segment ℝ A C ⊆ carrier (Function.update P i (A :: C :: B :: l)) :=
      segment_left_subset_carrier_insert hP hrot C
    have hCB : segment ℝ C B ⊆ carrier (Function.update P i (A :: C :: B :: l)) :=
      segment_right_subset_carrier_insert hP hrot C
    rcases (mem_edges_insert hemb hrot' C).1 he with rfl | rfl | ⟨he', hne⟩
    · exact Or.inl (hAC hx)
    · exact Or.inl (hCB hx)
    · rcases hcar ⟨e, he', hx⟩ with hxP | hxQ
      · rcases carrier_subset_insert hP hrot C hxP with hx' | hxAB
        · exact Or.inl hx'
        · have := (hemb.inter e he' (A, B) hABe' hne x hx hxAB).2
          rcases this with rfl | rfl
          · exact Or.inl (hAC (left_mem_segment ℝ _ _))
          · exact Or.inl (hCB (right_mem_segment ℝ _ _))
      · exact Or.inr hxQ

/-- A chain of moves on clockwise edges that avoid `Q` is a chain of moves of every variant of
the link inside `Q`. -/
theorem mapVertices_of_negMoves {Q : Set R3} {P P' : PolyLink n}
    (h : Relation.ReflTransGen (NegMove Q) P P') (hP : P.Embedded) {S : R3 → R3}
    (hS : ∀ p, S p ≠ p → ∃ i, p ∈ P i)
    (hfix : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → S e.1 = e.1 ∧ S e.2 = e.2)
    (hemb : (P.mapVertices S).Embedded) (hcar : (P.mapVertices S).carrier ⊆ P.carrier ∪ Q) :
    Relation.ReflTransGen Move (P.mapVertices S) (P'.mapVertices S) ∧
      (P'.mapVertices S).Embedded ∧ (P'.mapVertices S).carrier ⊆ P'.carrier ∪ Q := by
  have key : Relation.ReflTransGen Move (P.mapVertices S) (P'.mapVertices S) ∧ P'.Embedded ∧
      (∀ p, S p ≠ p → ∃ i, p ∈ P' i) ∧
      (∀ e ∈ P'.edges, cross2 e.1 e.2 < 0 → S e.1 = e.1 ∧ S e.2 = e.2) ∧
      (P'.mapVertices S).Embedded ∧ (P'.mapVertices S).carrier ⊆ P'.carrier ∪ Q := by
    induction h with
    | refl => exact ⟨Relation.ReflTransGen.refl, hP, hS, hfix, hemb, hcar⟩
    | tail _ hstep ih =>
      obtain ⟨hch, hP1, hS1, hfix1, hemb1, hcar1⟩ := ih
      obtain ⟨hm, hS2, hfix2, hemb2, hcar2⟩ := hstep.mapVertices hP1 hS1 hfix1 hemb1 hcar1
      exact ⟨hch.tail hm, hstep.move.embedded hP1, hS2, hfix2, hemb2, hcar2⟩
  exact ⟨key.1, key.2.2.2.2.1, key.2.2.2.2.2⟩

end PolyLink
