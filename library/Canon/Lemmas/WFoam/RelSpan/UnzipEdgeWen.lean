import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# The unzip of an edge between two vertices and the relation TV

The unzip of an edge between two vertices, on formal combinations of arrow diagrams, sends the
relation TV (three wens around a vertex removed, the type of the vertex changed) into the span
of the relations (`WFoamB.ArrowSpace.opLin_edgeTerms_dropAt_legs_mem_span`). At a vertex other
than the two vertices of the edge every unzipped diagram carries the three wens around the
renumbered vertex. At one of the two vertices of the edge the wen on the edge goes to its two
copies and the two other wens are next to the legs at which the copies are joined: each copy
then carries two neighbouring wens, which cancel.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- Removing the mark that has just been put next to an end gives the diagram back. -/
private theorem dropAt_insertAt (ε : End) (x : Mark) (d : Diagram σ) :
    dropAt ε (insertAt ε x d) = d := by
  rw [insertAt_eq_edit, dropAt_eq_edit]
  refine (edit_edit_of (g'' := id) (G := id) (G' := id) (G'' := id) (fun s _ => ?_)
    fun _ _ => rfl).trans (edit_id d)
  obtain ⟨a, w, b⟩ := s
  unfold insertStrand dropStrand
  by_cases h1 : a = ε
  · simp only [h1, if_true, List.tail_cons, id]
  · by_cases h2 : b = ε
    · simp only [h1, h2, if_true, if_false, List.dropLast_concat, id]
    · simp only [h1, h2, if_false, id]

/-- In a diagram with its skeleton, putting back the mark that was next to an end, after its
removal, gives the diagram back. -/
private theorem insertAt_dropAt {d : Diagram σ} (hd : d.HasSkeleton) {x : Mark} {ε : End}
    (h : NextTo x ε d) : insertAt ε x (dropAt ε d) = d := by
  obtain ⟨s₀, hs₀, h⟩ := h
  rw [insertAt_eq_edit, dropAt_eq_edit]
  refine (edit_edit_of (g'' := id) (G := id) (G' := id) (G'' := id) (fun s hs => ?_)
    fun _ _ => rfl).trans (edit_id d)
  by_cases h1 : s.1 = ε
  · rcases h with ⟨e, hx⟩ | ⟨e, -⟩
    · have e' : s = s₀ := hd.eq_of_start hs hs₀ (h1.trans e.symm)
      subst e'
      obtain ⟨a, w, b⟩ := s
      dsimp only at h1 hx
      have hw : x :: w.tail = w := (List.eq_cons_of_mem_head? hx).symm
      unfold insertStrand dropStrand
      simp only [h1, if_true, hw, id]
    · exact absurd (List.mem_map.2 ⟨s₀, hs₀, e⟩)
        (hd.not_mem_stops (List.mem_map.2 ⟨s, hs, h1⟩))
  · by_cases h2 : s.2.2 = ε
    · rcases h with ⟨e, -⟩ | ⟨e, hx⟩
      · exact absurd (List.mem_map.2 ⟨s, hs, h2⟩)
          (hd.not_mem_stops (List.mem_map.2 ⟨s₀, hs₀, e⟩))
      · have e' : s = s₀ :=
          List.inj_on_of_nodup_map hd.nodup_stops hs hs₀ (h2.trans e.symm)
        subst e'
        obtain ⟨a, w, b⟩ := s
        dsimp only at h1 h2 hx
        have hw : w.dropLast ++ [x] = w := List.dropLast_append_getLast? x hx
        unfold insertStrand dropStrand
        simp only [h1, h2, if_true, if_false, hw, id]
    · obtain ⟨a, w, b⟩ := s
      dsimp only at h1 h2
      unfold insertStrand dropStrand
      simp only [h1, h2, if_false, id]

/-- A mark put next to an end of an edge is the mark next to this end. -/
private theorem nextTo_insertAt {d : Diagram σ} {ε : End} (h : ε ∈ d.strandEnds) (x : Mark) :
    NextTo x ε (insertAt ε x d) := by
  obtain ⟨s, hs, h⟩ := ArrowFlow.mem_strandEnds.1 h
  refine ⟨insertStrand ε x s, ?_, ?_⟩
  · rw [insertAt_eq_edit]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  · unfold insertStrand
    by_cases h1 : s.1 = ε
    · rw [if_pos h1]
      exact Or.inl ⟨h1, rfl⟩
    · have h2 : s.2.2 = ε := h.resolve_left h1
      rw [if_neg h1, if_pos h2]
      exact Or.inr ⟨h2, List.getLast?_concat⟩

/-- The ends of the edges of a diagram with a mark put next to an end. -/
private theorem strandEnds_insertAt (ε : End) (x : Mark) (d : Diagram σ) :
    (insertAt ε x d).strandEnds = d.strandEnds := by
  rw [insertAt_eq_edit]
  exact strandEnds_edit id (insertStrand_ends ε x) d

/-- The edge from the stem of a vertex to the stem of another, after a mark is put next to an
end other than the two stems. -/
private theorem strandFrom_insertAt_of_ne {d : Diagram σ} {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) {ε : End}
    (h0 : ε ≠ End.leg v 0) (h0' : ε ≠ End.leg v' 0) (m : Mark) :
    (insertAt ε m d).strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) := by
  rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends ε m), hs]
  unfold insertStrand
  simp [Ne.symm h0, Ne.symm h0']

/-- A diagram with a mark put next to an end is ready for the gluing when the diagram is. -/
private theorem EdgeCut.insertAt {Z : Diagram σ} {v v' : ℕ} (h : EdgeCut v v' Z) (ε : End)
    (m : Mark) : EdgeCut v v' (insertAt ε m Z) := by
  rw [insertAt_eq_edit]
  exact h.edit (insertStrand_ends ε m) id

/-- The rest of a diagram whose types of vertices are changed. -/
private theorem edgeRest_setVertices (v : ℕ) (d : Diagram σ) (vs : List Bool) :
    edgeRest v (d.setVertices vs) = (edgeRest v d).setVertices vs := by
  unfold edgeRest
  change (match d.strandFrom (End.leg v 0) with
    | some s => (d.setVertices vs).setStrands ((d.setVertices vs).strands.erase s)
    | none => d.setVertices vs) = _
  cases d.strandFrom (End.leg v 0) <;> rfl

/-- The word of the edge of a diagram whose types of vertices are changed. -/
private theorem edgeWord_setVertices (v : ℕ) (d : Diagram σ) (vs : List Bool) :
    edgeWord v (d.setVertices vs) = edgeWord v d :=
  rfl

/-- The types of the vertices that are left when two vertices are removed, one of the others
having changed its type. -/
private theorem eraseIdx_eraseIdx_modify {v v' u : ℕ} (hvv : v ≠ v') (huv : u ≠ v)
    (huv' : u ≠ v') (f : Bool → Bool) (vs : List Bool) :
    ((vs.modify u f).eraseIdx (max v v')).eraseIdx (min v v') =
      ((vs.eraseIdx (max v v')).eraseIdx (min v v')).modify (shiftDown [v, v'] u) f := by
  have hm : min v v' < max v v' := by
    rcases Nat.lt_or_gt_of_ne hvv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact h
  have hM : u ≠ max v v' := by
    rcases max_choice v v' with e | e <;> rw [e] <;> assumption
  have hm' : u ≠ min v v' := by
    rcases min_choice v v' with e | e <;> rw [e] <;> assumption
  have hsh : shiftDown [v, v'] u =
      u - ((if max v v' < u then 1 else 0) + (if min v v' < u then 1 else 0)) := by
    rw [shiftDown_pair]
    rcases Nat.lt_or_gt_of_ne hvv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, Nat.add_comm]
    · rw [min_eq_right h.le, max_eq_left h.le]
  rw [hsh]
  generalize max v v' = M at hm hM ⊢
  generalize min v v' = m at hm hm' ⊢
  by_cases h1 : M < u
  · rw [List.eraseIdx_modify_of_lt f u M vs h1, List.eraseIdx_modify_of_lt f (u - 1) m _ (by omega),
      if_pos h1, if_pos (by omega)]
    rfl
  · have h1' : u < M := by omega
    rw [List.eraseIdx_modify_of_gt f u M vs h1', if_neg h1]
    by_cases h2 : m < u
    · rw [List.eraseIdx_modify_of_lt f u m _ h2, if_pos h2]
    · rw [List.eraseIdx_modify_of_gt f u m _ (by omega), if_neg h2]
      rfl

/-- The types of the vertices that are left when two vertices are removed, one of the two
having changed its type. -/
private theorem eraseIdx_eraseIdx_modify_self {v v' u : ℕ} (hvv : v ≠ v') (hu : u = v ∨ u = v')
    (f : Bool → Bool) (vs : List Bool) :
    ((vs.modify u f).eraseIdx (max v v')).eraseIdx (min v v') =
      (vs.eraseIdx (max v v')).eraseIdx (min v v') := by
  have hm : min v v' < max v v' := by
    rcases Nat.lt_or_gt_of_ne hvv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact h
  have hu' : u = max v v' ∨ u = min v v' := by
    rcases Nat.lt_or_gt_of_ne hvv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact hu.symm
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact hu
  rcases hu' with e | e
  · rw [e, List.eraseIdx_modify_of_eq]
  · rw [e, List.eraseIdx_modify_of_gt f _ _ vs hm, List.eraseIdx_modify_of_eq]

/-- A diagram has its skeleton when it has it with a mark put next to an end. -/
private theorem HasSkeleton.of_insertAt {ε : End} {x : Mark} {d : Diagram σ}
    (h : (insertAt ε x d).HasSkeleton) : d.HasSkeleton := by
  unfold HasSkeleton at h ⊢
  rw [strandEnds_insertAt] at h
  exact h

/-- The starts of the edges of a diagram with a mark put next to an end. -/
private theorem starts_insertAt (ε : End) (x : Mark) (d : Diagram σ) :
    (insertAt ε x d).starts = d.starts := by
  rw [insertAt_eq_edit]
  exact starts_edit id (insertStrand_ends ε x) d

/-- The stops of the edges of a diagram with a mark put next to an end. -/
private theorem stops_insertAt (ε : End) (x : Mark) (d : Diagram σ) :
    (insertAt ε x d).stops = d.stops := by
  rw [insertAt_eq_edit]
  exact stops_edit id (insertStrand_ends ε x) d

/-- The rest of a diagram, when the edge that starts at the stem is known. -/
private theorem edgeRest_of_strandFrom {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) :
    edgeRest v d = d.setStrands (d.strands.erase s) := by
  unfold edgeRest
  rw [hs]

/-- The word of the edge, when the edge that starts at the stem is known. -/
private theorem edgeWord_of_strandFrom {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) : edgeWord v d = s.2.1 := by
  unfold edgeWord
  rw [hs]

/-- An end of an edge other than the two stems of the unzipped edge is an end of an edge of
the rest of the diagram. -/
private theorem mem_starts_or_stops_edgeRest {d : Diagram σ} {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) {ε : End}
    (hε : ε ∈ d.strandEnds) (h0 : ε ≠ End.leg v 0) (h0' : ε ≠ End.leg v' 0) :
    ε ∈ (edgeRest v d).starts ∨ ε ∈ (edgeRest v d).stops := by
  obtain ⟨s, hsm, h⟩ := ArrowFlow.mem_strandEnds.1 hε
  have hne : s ≠ (End.leg v 0, w, End.leg v' 0) := by
    rintro rfl
    rcases h with h | h
    · exact h0 h.symm
    · exact h0' h.symm
  have hmem : s ∈ (edgeRest v d).strands := by
    rw [edgeRest_of_strandFrom hs]
    exact (List.mem_erase_of_ne hne).2 hsm
  rcases h with h | h
  · exact Or.inl (List.mem_map.2 ⟨s, hmem, h⟩)
  · exact Or.inr (List.mem_map.2 ⟨s, hmem, h⟩)

/-- The gluing commutes with putting a wen next to each of the three legs of a vertex other
than the two vertices of the unzipped edge. -/
private theorem edgeGlue_insertAt_legs {Z : Diagram σ} {v v' u : ℕ} (hZ : EdgeCut v v' Z)
    (huv : u ≠ v) (huv' : u ≠ v')
    (hm : ∀ l : Leg, End.leg u l ∈ Z.starts ∨ End.leg u l ∈ Z.stops) (a b : List Mark) :
    edgeGlue v v' a b (insertAt (End.leg u 0) Mark.wen (insertAt (End.leg u 1) Mark.wen
        (insertAt (End.leg u 2) Mark.wen Z))) =
      insertAt (End.leg (shiftDown [v, v'] u) 0) Mark.wen
        (insertAt (End.leg (shiftDown [v, v'] u) 1) Mark.wen
          (insertAt (End.leg (shiftDown [v, v'] u) 2) Mark.wen (edgeGlue v v' a b Z))) := by
  have hε : ∀ l l' : Leg, End.leg u l ≠ End.leg v l' ∧ End.leg u l ≠ End.leg v' l' :=
    fun l l' => ⟨fun h => huv (leg_inj.1 h).1, fun h => huv' (leg_inj.1 h).1⟩
  have hρ : ∀ l : Leg, End.map id (shiftDown [v, v']) id (End.leg u l) =
      End.leg (shiftDown [v, v'] u) l := fun _ => rfl
  rw [edgeGlue_insertAt ((hZ.insertAt _ _).insertAt _ _) (hε 0)
      (by rw [starts_insertAt, starts_insertAt, stops_insertAt, stops_insertAt]; exact hm 0),
    edgeGlue_insertAt (hZ.insertAt _ _) (hε 1)
      (by rw [starts_insertAt, stops_insertAt]; exact hm 1),
    edgeGlue_insertAt hZ (hε 2) (hm 2), hρ, hρ, hρ]

/-- The types of the vertices of the rest of a diagram. -/
private theorem vertices_edgeRest (v : ℕ) (d : Diagram σ) :
    (edgeRest v d).vertices = d.vertices := by
  unfold edgeRest
  cases d.strandFrom (End.leg v 0) <;> rfl

/-- The gluing does not see the type of one of the two vertices of the unzipped edge. -/
private theorem edgeGlue_setVertices_modify {v v' u : ℕ} (hvv : v ≠ v') (hu : u = v ∨ u = v')
    (wi wo : List Mark) {Z : Diagram σ} {vs : List Bool} (hvs : vs = Z.vertices) :
    edgeGlue v v' wi wo (Z.setVertices (vs.modify u not)) = edgeGlue v v' wi wo Z := by
  subst hvs
  rw [edgeGlue_setVertices, eraseIdx_eraseIdx_modify_self hvv hu,
    ← vertices_edgeGlue v v' wi wo Z]
  generalize edgeGlue v v' wi wo Z = G
  rfl

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- TV, with the three wens put around the vertex: a valid diagram with a wen next to each of
the three legs of a vertex and the diagram without these wens and with the other type of
vertex differ by an element of the span of the relations. -/
private theorem single_sub_single_insertAt_legs_mem_span {Y : Diagram Unit} {u : ℕ}
    (hm : ∀ l : Leg, End.leg u l ∈ Y.strandEnds)
    (hD : (insertAt (End.leg u 0) Mark.wen (insertAt (End.leg u 1) Mark.wen
      (insertAt (End.leg u 2) Mark.wen Y))).Valid)
    (hD' : (Y.setVertices (Y.vertices.modify u not)).Valid) :
    Finsupp.single (insertAt (End.leg u 0) Mark.wen (insertAt (End.leg u 1) Mark.wen
        (insertAt (End.leg u 2) Mark.wen Y))) (1 : K) -
      Finsupp.single (Y.setVertices (Y.vertices.modify u not)) 1 ∈
        Submodule.span K (ArrowRel K false) := by
  have hu : u < Y.vertices.length :=
    lt_of_leg_mem_skeletonEnds (d := insertAt (End.leg u 0) Mark.wen
      (insertAt (End.leg u 1) Mark.wen (insertAt (End.leg u 2) Mark.wen Y))) (l := 0)
      (hD.1.mem_iff.1 (by
        rw [strandEnds_insertAt, strandEnds_insertAt, strandEnds_insertAt]
        exact hm 0))
  have e0 : dropAt (End.leg u 0) (insertAt (End.leg u 0) Mark.wen
      (insertAt (End.leg u 1) Mark.wen (insertAt (End.leg u 2) Mark.wen Y))) =
      insertAt (End.leg u 1) Mark.wen (insertAt (End.leg u 2) Mark.wen Y) :=
    dropAt_insertAt _ _ _
  have e1 : dropAt (End.leg u 1) (insertAt (End.leg u 1) Mark.wen
      (insertAt (End.leg u 2) Mark.wen Y)) = insertAt (End.leg u 2) Mark.wen Y :=
    dropAt_insertAt _ _ _
  have e2 : dropAt (End.leg u 2) (insertAt (End.leg u 2) Mark.wen Y) = Y :=
    dropAt_insertAt _ _ _
  have key := single_sub_single_dropAt_legs_mem_span K hD (v := u) hu
    (nextTo_insertAt (by rw [strandEnds_insertAt, strandEnds_insertAt]; exact hm 0) _)
    (by rw [e0]; exact nextTo_insertAt (by rw [strandEnds_insertAt]; exact hm 1) _)
    (by rw [e0, e1]; exact nextTo_insertAt (hm 2) _)
    (by rw [e0, e1, e2]; exact hD')
  rw [e0, e1, e2] at key
  exact key

/-- The unzip of an edge between two vertices sends the relation TV into the span of the
relations, when the three wens are given as put around the vertex. -/
private theorem opLin_edgeTerms_tv_insert (v v' : ℕ) {d3 : Diagram Unit} {u : ℕ}
    (hd : (insertAt (End.leg u 0) Mark.wen (insertAt (End.leg u 1) Mark.wen
      (insertAt (End.leg u 2) Mark.wen d3))).Valid)
    (hu : u < d3.vertices.length)
    (hd' : (d3.setVertices (d3.vertices.modify u not)).Valid)
    (hU : EdgeUnzippable v v' (insertAt (End.leg u 0) Mark.wen (insertAt (End.leg u 1) Mark.wen
      (insertAt (End.leg u 2) Mark.wen d3))))
    (hU' : EdgeUnzippable v v' (d3.setVertices (d3.vertices.modify u not))) :
    opLin K (ArrowOp.edgeTerms v v')
        (Finsupp.single (insertAt (End.leg u 0) Mark.wen (insertAt (End.leg u 1) Mark.wen
          (insertAt (End.leg u 2) Mark.wen d3))) 1 -
          Finsupp.single (d3.setVertices (d3.vertices.modify u not)) 1) ∈
      Submodule.span K (ArrowRel K false) := by
  obtain ⟨hvv, -, -, -, -, w3, hs3, -⟩ := id hU'
  replace hs3 : d3.strandFrom (End.leg v 0) = some (End.leg v 0, w3, End.leg v' 0) := hs3
  have hw3 : edgeWord v d3 = w3 := edgeWord_of_strandFrom hs3
  have hk1 := HasSkeleton.of_insertAt hd.1
  have hk2 := HasSkeleton.of_insertAt hk1
  have hk3 := HasSkeleton.of_insertAt hk2
  have n0 : ∀ (l : Leg) (x : ℕ), l ≠ 0 → End.leg u l ≠ End.leg x 0 :=
    fun l x hl h => hl (leg_inj.1 h).2
  have hs2 := strandFrom_insertAt_of_ne hs3 (n0 2 v (by decide)) (n0 2 v' (by decide)) Mark.wen
  have hs1 := strandFrom_insertAt_of_ne hs2 (n0 1 v (by decide)) (n0 1 v' (by decide)) Mark.wen
  have r2 := edgeRest_insertAt_of_ne hs3 (n0 2 v (by decide)) (n0 2 v' (by decide)) Mark.wen
  have r1 := edgeRest_insertAt_of_ne hs2 (n0 1 v (by decide)) (n0 1 v' (by decide)) Mark.wen
  have hZ3 : EdgeCut v v' (edgeRest v d3) := by
    have h := EdgeCut.of_edgeUnzippable hd'.1 hU'
    rw [edgeRest_setVertices] at h
    exact h.congr rfl rfl
  have hR' := edgeRest_setVertices v d3 (d3.vertices.modify u not)
  have hW' : edgeWord v (d3.setVertices (d3.vertices.modify u not)) = w3 := hw3
  have hV := fun {wi wo : List Mark} hp => valid_edgeGlue (wi := wi) (wo := wo) hd hU hp
  have hV' := fun {wi wo : List Mark} hp => valid_edgeGlue (wi := wi) (wo := wo) hd' hU' hp
  have hvs : d3.vertices = (edgeRest v d3).vertices := (vertices_edgeRest v d3).symm
  have hfw : ∀ t : List Mark, (Mark.wen :: t).filter (fun x => x ≠ Mark.wen) =
      t.filter (fun x => x ≠ Mark.wen) := fun t => List.filter_cons_of_neg (by simp)
  rw [map_sub, opLin_edgeTerms_single K hd hU, opLin_edgeTerms_single K hd' hU']
  rw [hR', hW'] at hV' ⊢
  by_cases huv : u = v
  · subst huv
    have r0 := edgeRest_insertAt_stem hk1 hs1 Mark.wen
    rw [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, hw3] at hV ⊢
    rw [ArrowOp.splitSum_cons_wen, ← ArrowOp.splitSum_sub]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hp1 : (Mark.wen :: p.1, Mark.wen :: p.2) ∈ ArrowOp.splitWord (Mark.wen :: w3) :=
      ArrowOp.mem_splitWord_cons_wen.2 ⟨p, hp, rfl⟩
    have hp2 : (Mark.wen :: Mark.wen :: p.1, Mark.wen :: Mark.wen :: p.2) ∈
        ArrowOp.splitWord (Mark.wen :: Mark.wen :: w3) :=
      ArrowOp.mem_splitWord_cons_wen.2 ⟨_, hp1, rfl⟩
    have hX1 := hV (ArrowOp.splitWord_filter_perm hp1)
    have hX3 := hV' (wi := Mark.wen :: Mark.wen :: p.1) (wo := Mark.wen :: Mark.wen :: p.2) (by
      have h := ArrowOp.splitWord_filter_perm hp2
      rwa [hfw, hfw] at h)
    have hX4 := hV' (ArrowOp.splitWord_filter_perm hp)
    rw [edgeGlue_setVertices_modify hvv (Or.inl rfl) _ _ hvs] at hX3 hX4 ⊢
    have hS := (same_edgeGlue_insertAt_inner (hZ3.insertAt (End.leg u 2) Mark.wen) Mark.wen
      (Mark.wen :: p.1) (Mark.wen :: p.2)).trans
      (same_edgeGlue_insertAt_outer hZ3 Mark.wen (Mark.wen :: Mark.wen :: p.1) (Mark.wen :: p.2))
    have h1 := single_sub_single_mem_span_of_same K false hX1 hX3 hS
    have h2 := single_sub_single_mem_span_of_cancelWens_eq K hX3 hX4 (by
      have e : ∀ t : List Mark, Mark.cancelWens (Mark.wen :: Mark.wen :: t) = Mark.cancelWens t :=
        fun t => Mark.cancelWensAux_append_wen_wen [] false t
      rw [mapWords_cancelWens_edgeGlue, mapWords_cancelWens_edgeGlue (wi := p.1), e, e])
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at h3
  · by_cases huv' : u = v'
    · subst huv'
      have r0 := edgeRest_insertAt_stem' hk1 hs1 Mark.wen
      have hfa : ∀ t : List Mark, (t ++ [Mark.wen]).filter (fun x => x ≠ Mark.wen) =
          t.filter (fun x => x ≠ Mark.wen) := fun t => by
        rw [List.filter_append, hfw, List.filter_nil, List.append_nil]
      have hsa : ∀ {t : List Mark} {q : List Mark × List Mark}, q ∈ ArrowOp.splitWord t →
          (q.1 ++ [Mark.wen], q.2 ++ [Mark.wen]) ∈ ArrowOp.splitWord (t ++ [Mark.wen]) :=
        fun {t q} hq => by
          rw [ArrowOp.splitWord_append_wen]
          exact List.mem_map.2 ⟨q, hq, rfl⟩
      rw [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, hw3] at hV ⊢
      rw [ArrowOp.splitSum_append]
      simp only [ArrowOp.splitSum_cons_wen, ArrowOp.splitSum_nil]
      rw [← ArrowOp.splitSum_sub]
      refine ArrowOp.splitSum_mem fun p hp => ?_
      have hp1 := hsa hp
      have hp2 := hsa hp1
      have hX1 := hV (ArrowOp.splitWord_filter_perm hp1)
      have hX3 := hV' (wi := p.1 ++ [Mark.wen] ++ [Mark.wen])
        (wo := p.2 ++ [Mark.wen] ++ [Mark.wen]) (by
          have h := ArrowOp.splitWord_filter_perm hp2
          rwa [hfa, hfa] at h)
      have hX4 := hV' (ArrowOp.splitWord_filter_perm hp)
      rw [edgeGlue_setVertices_modify hvv (Or.inr rfl) _ _ hvs] at hX3 hX4 ⊢
      have hS := (same_edgeGlue_insertAt_inner' (hZ3.insertAt (End.leg u 2) Mark.wen) Mark.wen
        (p.1 ++ [Mark.wen]) (p.2 ++ [Mark.wen])).symm.trans
        (same_edgeGlue_insertAt_outer' hZ3 Mark.wen (p.1 ++ [Mark.wen] ++ [Mark.wen])
          (p.2 ++ [Mark.wen])).symm
      have h1 := single_sub_single_mem_span_of_same K false hX1 hX3 hS
      have h2 := single_sub_single_mem_span_of_cancelWens_eq K hX3 hX4 (by
        have e : ∀ t : List Mark,
            Mark.cancelWens (t ++ [Mark.wen] ++ [Mark.wen]) = Mark.cancelWens t := fun t => by
          have h := Mark.cancelWensAux_append_wen_wen t false []
          rw [List.append_nil] at h
          rw [List.append_assoc]
          exact h
        rw [mapWords_cancelWens_edgeGlue, mapWords_cancelWens_edgeGlue (wi := p.1), e, e])
      have h3 := Submodule.add_mem _ h1 h2
      rwa [sub_add_sub_cancel] at h3
    · have r0 := edgeRest_insertAt_of_ne hs1 (ε := End.leg u 0) (fun h => huv (leg_inj.1 h).1)
        (fun h => huv' (leg_inj.1 h).1) Mark.wen
      rw [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, hw3] at hV ⊢
      rw [← ArrowOp.splitSum_sub]
      refine ArrowOp.splitSum_mem fun p hp => ?_
      have hX1 := hV (ArrowOp.splitWord_filter_perm hp)
      have hX4 := hV' (ArrowOp.splitWord_filter_perm hp)
      have hm : ∀ l : Leg, End.leg u l ∈ (edgeRest v d3).starts ∨
          End.leg u l ∈ (edgeRest v d3).stops := fun l =>
        mem_starts_or_stops_edgeRest hs3 (hk3.mem_iff.2 (mem_skeletonEnds_leg hu l))
          (fun h => huv (leg_inj.1 h).1) (fun h => huv' (leg_inj.1 h).1)
      have hY : (edgeGlue v v' p.1 p.2 (edgeRest v d3)).vertices =
          (d3.vertices.eraseIdx (max v v')).eraseIdx (min v v') := by
        rw [vertices_edgeGlue, vertices_edgeRest]
      rw [edgeGlue_insertAt_legs hZ3 huv huv' hm] at hX1 ⊢
      rw [edgeGlue_setVertices, eraseIdx_eraseIdx_modify hvv huv huv', ← hY] at hX4 ⊢
      exact single_sub_single_insertAt_legs_mem_span K
        (fun l => mem_strandEnds_edgeGlue hZ3
          (fun l' => ⟨fun h => huv (leg_inj.1 h).1, fun h => huv' (leg_inj.1 h).1⟩) (hm l)
          p.1 p.2) hX1 hX4

/-- The unzip of an edge between two vertices sends the relation TV (three wens around a
vertex removed and the type of the vertex changed) into the span of the relations. -/
theorem opLin_edgeTerms_dropAt_legs_mem_span (v v' : ℕ) {d : Diagram Unit} {u : ℕ}
    (hd : d.Valid) (hu : u < d.vertices.length) (h0 : NextTo Mark.wen (End.leg u 0) d)
    (h1 : NextTo Mark.wen (End.leg u 1) (dropAt (End.leg u 0) d))
    (h2 : NextTo Mark.wen (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d)))
    (hd' : ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
      (d.vertices.modify u not)).Valid) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1 - Finsupp.single
      ((dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))).setVertices
        (d.vertices.modify u not)) 1) ∈ Submodule.span K (ArrowRel K false) := by
  have hiff := ParityEq.edgeUnzippable_iff hd.1 hd'.1 ⟨rfl, (List.length_modify _ _ _).symm, rfl,
    List.Perm.of_eq
      (edgeParities_dropAt_legs (HasSkeleton.nodup_strandEnds hd.1) hu h0 h1 h2).symm⟩ v v'
  by_cases hU : EdgeUnzippable v v' d
  · have hk1 := HasSkeleton.dropAt hd.1 (End.leg u 0)
    have hk2 := hk1.dropAt (End.leg u 1)
    have e : insertAt (End.leg u 0) Mark.wen (insertAt (End.leg u 1) Mark.wen
        (insertAt (End.leg u 2) Mark.wen
          (dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))))) = d := by
      rw [insertAt_dropAt hk2 h2, insertAt_dropAt hk1 h1, insertAt_dropAt hd.1 h0]
    have key := opLin_edgeTerms_tv_insert K v v'
      (d3 := dropAt (End.leg u 2) (dropAt (End.leg u 1) (dropAt (End.leg u 0) d))) (u := u)
      (by rw [e]; exact hd) hu hd' (by rw [e]; exact hU) (hiff.1 hU)
    rw [e] at key
    exact key
  · rw [map_sub, opLin_edgeTerms_single_of_not K hd hU,
      opLin_edgeTerms_single_of_not K hd' fun h => hU (hiff.2 h)]
    exact single_sub_single_dropAt_legs_mem_span K hd hu h0 h1 h2 hd'

end ArrowSpace

end WFoamB
