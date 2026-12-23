import Canon.Lemmas.WFoam.ArrowSplit

/-!
# Arrow ends are pushed off the stem of a vertex

The vertex invariance relation VI says that the signed sum of the three diagrams with a given
arrow end next to a vertex, on each of its three edges, is zero. So an arrow end on the stem,
next to the vertex, can be moved to the two other edges. This file applies the relation
repeatedly to the arrow diagrams on the skeleton of a generating vertex, of either type and
with any directions of its three edges (`VertexArrows.diagram`): the class of every such
diagram whose stem carries no wen is a combination of the classes of the diagrams on the
same skeleton with no mark on the stem (`VertexArrows.of_diagram_mem_span`). This is the
argument that Bar-Natan and Dancso give for Lemma 4.6 of *Finite type invariants of
w-knotted objects II*: the arrow diagrams on a vertex are spanned by those with all arrow
ends on its two other edges, that is by the arrow diagrams on two strands. That there are no
further relations between these is not shown here.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace VertexArrows

variable {K : Type*} [Field K]

/-- The edge with the word `w` between the leg `l` of the vertex `0` and the tangle end `i`,
directed away from the vertex when `away` holds and towards it otherwise. -/
def edge (i : ℕ) (l : Leg) (away : Bool) (w : List Mark) : Strand :=
  if away then (End.leg 0 l, w, End.tangle i) else (End.tangle i, w, End.leg 0 l)

/-- The arrow diagram with `n` arrows on the skeleton of the generating vertex of type `t`
whose stem, inner edge and outer edge point away from the vertex exactly when `a`, `b` and
`c` hold, with the tangle ends as in `WFoamB.vertexOf`: the stem carries the word `ws`, the
inner edge the word `wi` and the outer edge the word `wo`, each read along its edge. -/
def diagram (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 3 [t] 0
    (if t then [edge 0 2 c wo, edge 1 1 b wi, edge 2 0 a ws]
      else [edge 0 0 a ws, edge 1 1 b wi, edge 2 2 c wo]) [] (List.replicate n ())

/-- The word `w` with the mark `m` added at the end that is next to the vertex: at the
beginning when the edge is directed away from the vertex, at the end otherwise. -/
def near (away : Bool) (m : Mark) (w : List Mark) : List Mark :=
  if away then m :: w else w ++ [m]

/-- A word that is not empty has a mark next to the vertex. -/
theorem exists_near (away : Bool) {w : List Mark} (h : w ≠ []) : ∃ m w', w = near away m w' := by
  cases away
  · obtain ⟨w', m, rfl⟩ := (List.eq_nil_or_concat w).resolve_left h
    exact ⟨m, w', List.concat_eq_append⟩
  · obtain ⟨m, w', rfl⟩ := List.exists_cons_of_ne_nil h
    exact ⟨m, w', rfl⟩

/-- The marks of a word with a mark added next to the vertex. -/
theorem mem_near {away : Bool} {m x : Mark} {w : List Mark} :
    x ∈ near away m w ↔ x = m ∨ x ∈ w := by
  cases away
  · change x ∈ w ++ [m] ↔ _
    rw [List.mem_append, List.mem_singleton, or_comm]
  · exact List.mem_cons

/-- The length of a word with a mark added next to the vertex. -/
theorem length_near (away : Bool) (m : Mark) (w : List Mark) :
    (near away m w).length = w.length + 1 := by
  cases away
  · exact List.length_append
  · exact List.length_cons

/-- The number of occurrences of the added mark in a word with a mark added next to the
vertex. -/
theorem count_near (away : Bool) (m : Mark) (w : List Mark) :
    (near away m w).count m = w.count m + 1 := by
  cases away
  · change (w ++ [m]).count m = _
    rw [List.count_append, List.count_singleton_self]
  · exact List.count_cons_self

/-- Removing a mark from a word that does not contain it leaves the word unchanged. -/
theorem flatMap_rmF_of_notMem {m : Mark} {w : List Mark} (h : m ∉ w) :
    w.flatMap (rmF m) = w := by
  rw [flatMap_rmF, List.filter_eq_self]
  intro e he
  exact decide_eq_true fun h' : e = m => h (h' ▸ he)

/-- Removing the mark added next to the vertex gives the word back. -/
theorem flatMap_rmF_near (away : Bool) {m : Mark} {w : List Mark} (h : m ∉ w) :
    (near away m w).flatMap (rmF m) = w := by
  have hm : rmF m m = [] := if_pos rfl
  cases away
  · change (w ++ [m]).flatMap (rmF m) = w
    rw [List.flatMap_append, flatMap_rmF_of_notMem h, List.flatMap_singleton, hm,
      List.append_nil]
  · change (m :: w).flatMap (rmF m) = w
    rw [List.flatMap_cons, flatMap_rmF_of_notMem h, hm, List.nil_append]

/-- A mark placed next to the vertex on the stem. -/
theorem insertAt_stem (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ) (m : Mark) :
    insertAt (End.leg 0 0) m (diagram t a b c ws wi wo n) =
      diagram t a b c (near a m ws) wi wo n := by
  cases t <;> cases a <;> cases b <;> cases c <;> rfl

/-- A mark placed next to the vertex on the inner edge. -/
theorem insertAt_inner (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ) (m : Mark) :
    insertAt (End.leg 0 1) m (diagram t a b c ws wi wo n) =
      diagram t a b c ws (near b m wi) wo n := by
  cases t <;> cases a <;> cases b <;> cases c <;> rfl

/-- A mark placed next to the vertex on the outer edge. -/
theorem insertAt_outer (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ) (m : Mark) :
    insertAt (End.leg 0 2) m (diagram t a b c ws wi wo n) =
      diagram t a b c ws wi (near c m wo) n := by
  cases t <;> cases a <;> cases b <;> cases c <;> rfl

/-- Replacing every mark of a vertex diagram by a word replaces it in the three words. -/
theorem bindMarks_diagram (f : Mark → List Mark) (t a b c : Bool) (ws wi wo : List Mark)
    (n : ℕ) :
    (diagram t a b c ws wi wo n).bindMarks f =
      diagram t a b c (ws.flatMap f) (wi.flatMap f) (wo.flatMap f) n := by
  cases t <;> cases a <;> cases b <;> cases c <;> rfl

/-- The three diagrams of the VI relation at the vertex of a vertex diagram, with their
signs: `-1` on the edges that are directed away from the vertex. -/
theorem viTerms_diagram (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ) (m : Mark) :
    ArrowRel.viTerms (diagram t a b c ws wi wo n) 0 m =
      [(if a then -1 else 1,
          insertAt (End.leg 0 0) m ((diagram t a b c ws wi wo n).bindMarks (rmF m))),
        (if b then -1 else 1,
          insertAt (End.leg 0 1) m ((diagram t a b c ws wi wo n).bindMarks (rmF m))),
        (if c then -1 else 1,
          insertAt (End.leg 0 2) m ((diagram t a b c ws wi wo n).bindMarks (rmF m)))] := by
  cases t <;> cases a <;> cases b <;> cases c <;> rfl

/-- The number of occurrences of a mark in a vertex diagram. -/
theorem count_marks_diagram (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ) (x : Mark) :
    (diagram t a b c ws wi wo n).marks.count x = ws.count x + wi.count x + wo.count x := by
  have h : (diagram t a b c ws wi wo n).marks =
      if t then wo ++ (wi ++ (ws ++ [])) else ws ++ (wi ++ (wo ++ [])) := by
    cases t <;> cases a <;> cases b <;> cases c <;> rfl
  rw [h]
  cases t
  · rw [if_neg Bool.false_ne_true, List.count_append, List.count_append, List.count_append,
      List.count_nil]
    omega
  · rw [if_pos rfl, List.count_append, List.count_append, List.count_append, List.count_nil]
    omega

/-- The edge at a leg of the vertex starts or stops at this leg. -/
theorem edge_at (i : ℕ) (l : Leg) (away : Bool) (w : List Mark) :
    (edge i l away w).1 = End.leg 0 l ∨ (edge i l away w).2.2 = End.leg 0 l := by
  cases away
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every leg of the vertex of a vertex diagram is an end of one of its edges. -/
theorem exists_strand_diagram (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ) (l : Leg) :
    ∃ s ∈ (diagram t a b c ws wi wo n).strands, s.1 = End.leg 0 l ∨ s.2.2 = End.leg 0 l := by
  fin_cases l <;> cases t
  · exact ⟨edge 0 0 a ws, List.mem_cons_self, edge_at _ _ _ _⟩
  · exact ⟨edge 2 0 a ws, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      edge_at _ _ _ _⟩
  · exact ⟨edge 1 1 b wi, List.mem_cons_of_mem _ List.mem_cons_self, edge_at _ _ _ _⟩
  · exact ⟨edge 1 1 b wi, List.mem_cons_of_mem _ List.mem_cons_self, edge_at _ _ _ _⟩
  · exact ⟨edge 2 2 c wo, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      edge_at _ _ _ _⟩
  · exact ⟨edge 0 2 c wo, List.mem_cons_self, edge_at _ _ _ _⟩

/-- The relation VI at the vertex of a vertex diagram, for a mark `m` next to the vertex on
the stem: the two diagrams with `m` next to the vertex on the inner and on the outer edge
are valid, and the signed sum of the classes of the three diagrams is zero, with the sign
`-1` on the edges that are directed away from the vertex. -/
theorem vi_stem (o : Bool) (t a b c : Bool) (n : ℕ) (m : Mark) (ws wi wo : List Mark)
    (hm : m ≠ Mark.wen) (hd : (diagram t a b c (near a m ws) wi wo n).Valid) :
    (diagram t a b c ws (near b m wi) wo n).Valid ∧
      (diagram t a b c ws wi (near c m wo) n).Valid ∧
      (((if a then -1 else 1 : ℤ) : ℤ) : K) •
          ArrowSpace.of K o (diagram t a b c (near a m ws) wi wo n) +
        ((((if b then -1 else 1 : ℤ) : ℤ) : K) •
            ArrowSpace.of K o (diagram t a b c ws (near b m wi) wo n) +
          (((if c then -1 else 1 : ℤ) : ℤ) : K) •
            ArrowSpace.of K o (diagram t a b c ws wi (near c m wo) n)) = 0 := by
  have hc0 := count_marks_diagram t a b c (near a m ws) wi wo n m
  have hmem : m ∈ (diagram t a b c (near a m ws) wi wo n).marks := by
    refine List.count_pos_iff.1 ?_
    rw [hc0, count_near]
    omega
  have hc := count_marks_of_valid hd hm hmem
  rw [hc0, count_near] at hc
  have hs : m ∉ ws := fun h => by
    have := List.count_pos_iff.2 h
    omega
  have hi : m ∉ wi := fun h => by
    have := List.count_pos_iff.2 h
    omega
  have ho : m ∉ wo := fun h => by
    have := List.count_pos_iff.2 h
    omega
  have hb : (diagram t a b c (near a m ws) wi wo n).bindMarks (rmF m) =
      diagram t a b c ws wi wo n := by
    rw [bindMarks_diagram, flatMap_rmF_near a hs, flatMap_rmF_of_notMem hi,
      flatMap_rmF_of_notMem ho]
  refine ⟨?_, ?_, ?_⟩
  · have h := valid_insertAt_rmF hd hm hmem (exists_strand_diagram t a b c _ wi wo n 1)
    rwa [hb, insertAt_inner] at h
  · have h := valid_insertAt_rmF hd hm hmem (exists_strand_diagram t a b c _ wi wo n 2)
    rwa [hb, insertAt_outer] at h
  · have h0 : ArrowSpace.mk K o (ArrowRel.formalSum K
        (ArrowRel.viTerms (diagram t a b c (near a m ws) wi wo n) 0 m)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (ArrowSpace.subset_ideal K o
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, 0, m, hd, Finset.mem_range.2 Nat.zero_lt_one, hmem,
          hm, rfl⟩)))))
    rw [viTerms_diagram, hb, insertAt_stem, insertAt_inner, insertAt_outer] at h0
    unfold ArrowRel.formalSum at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_add,
      ← Finsupp.smul_single_one _ (Int.cast _ : K), map_smul] at h0
    exact h0

/-- **Arrow ends are pushed off the stem of a vertex** by the relation VI: the class of an
arrow diagram on the skeleton of a generating vertex, of either type and with any directions
of its edges, whose stem carries no wen, is a combination of the classes of the arrow
diagrams on the same skeleton whose stem carries no mark. -/
theorem of_diagram_mem_span (o : Bool) (t a b c : Bool) (n : ℕ) (ws wi wo : List Mark)
    (hw : Mark.wen ∉ ws) (hd : (diagram t a b c ws wi wo n).Valid) :
    ArrowSpace.of K o (diagram t a b c ws wi wo n) ∈ Submodule.span K
      {x | ∃ wi' wo' : List Mark, (diagram t a b c [] wi' wo' n).Valid ∧
        x = ArrowSpace.of K o (diagram t a b c [] wi' wo' n)} := by
  induction hk : ws.length generalizing ws wi wo with
  | zero =>
    rw [List.length_eq_zero_iff.1 hk] at hd ⊢
    exact Submodule.subset_span ⟨wi, wo, hd, rfl⟩
  | succ k ih =>
    obtain ⟨m, ws', rfl⟩ := exists_near a (w := ws) fun h => by
      rw [h, List.length_nil] at hk
      exact Nat.succ_ne_zero k hk.symm
    rw [length_near, Nat.add_right_cancel_iff] at hk
    have hm : m ≠ Mark.wen := fun h => hw (mem_near.2 (Or.inl h.symm))
    have hw' : Mark.wen ∉ ws' := fun h => hw (mem_near.2 (Or.inr h))
    obtain ⟨hv1, hv2, h0⟩ := vi_stem (K := K) o t a b c n m ws' wi wo hm hd
    have hA := Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ (((if b then -1 else 1 : ℤ) : ℤ) : K)
        (ih ws' (near b m wi) wo hw' hv1 hk))
      (Submodule.smul_mem _ (((if c then -1 else 1 : ℤ) : ℤ) : K)
        (ih ws' wi (near c m wo) hw' hv2 hk)))
    rw [← eq_neg_of_add_eq_zero_left h0] at hA
    cases a
    · rwa [if_neg Bool.false_ne_true, Int.cast_one, one_smul] at hA
    · rwa [if_pos rfl, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        Submodule.neg_mem_iff] at hA

end VertexArrows

end WFoamB
