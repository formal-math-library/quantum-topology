import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# The unzip of an edge between two vertices and the relation VI

The unzip of the edge from the stem of a vertex `v` to the stem of a vertex `v'`
(`WFoamB.ArrowOp.edgeTerms`), on formal combinations of arrow diagrams, sends the relation VI
into the linear span of the relations of arrow diagrams on foam skeleta
(`WFoamB.ArrowSpace.opLin_edgeTerms_vi`).

The three diagrams of a VI relation carry an arrow end next to a vertex `u`, on each of its
three edges. If `u` is neither `v` nor `v'`, the arrow end is still next to `u` in every
unzipped diagram, and for every distribution of the marks of the edge the three unzipped
diagrams form a VI relation. If `u` is `v`, the arrow end on the stem is the first mark of the
unzipped edge and goes to one of its two copies; the arrow end on the inner leg is then the
first mark of the edge made of the inner edge and the inner copy, the one on the outer leg the
first mark of the edge made of the outer edge and the outer copy, and the signs are opposite:
the unzipped diagrams cancel in pairs of diagrams that are equal as diagrams on a skeleton.
The case where `u` is `v'` is the same with the last marks of the copies.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ : Type}

/-- Removing a mark that has been put next to an end of a diagram without this mark gives the
diagram back. -/
private theorem bindMarks_rmF_insertAt {Y : Diagram Unit} {m : Mark} (h : m ∉ Y.marks)
    (ε : End) : (insertAt ε m Y).bindMarks (rmF m) = Y := by
  have hfm : ∀ w : List Mark, m ∉ w → w.flatMap (rmF m) = w := by
    intro w hw
    rw [flatMap_rmF]
    exact List.filter_eq_self.2 fun x hx => decide_eq_true fun e => hw (e ▸ hx)
  have hstr : (Y.strands.map (insS ε m)).map (rmS m) = Y.strands := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Y.strands]
    refine List.map_congr_left fun s hs => ?_
    have hs' : m ∉ s.2.1 := fun hh => h (mem_marks.2 (Or.inl ⟨s, hs, hh⟩))
    have hm : rmF m m = [] := if_pos rfl
    simp only [Function.comp_apply, id]
    unfold insS rmS
    split_ifs
    · simp only [List.flatMap_cons, hm, List.nil_append, hfm _ hs']
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hm, List.append_nil,
        hfm _ hs']
    · simp only [hfm _ hs']
  have hloops : (Y.loops.map fun w => w.flatMap (rmF m)) = Y.loops := by
    conv_rhs => rw [← List.map_id Y.loops]
    exact List.map_congr_left fun w hw => hfm w fun hh => h (mem_marks.2 (Or.inr ⟨w, hw, hh⟩))
  change Diagram.mk Y.ends Y.vertices Y.caps ((Y.strands.map (insS ε m)).map (rmS m))
    (Y.loops.map fun w => w.flatMap (rmF m)) Y.chords = Y
  rw [hstr, hloops]
  rfl

/-- The vertices of the rest of a diagram are those of the diagram. -/
private theorem vertices_edgeRest (v : ℕ) (X : Diagram σ) :
    (edgeRest v X).vertices = X.vertices := by
  unfold edgeRest
  split <;> rfl

/-- The edges of the rest of a diagram start and stop at the ends at which the edges of the
diagram do, the two ends of the removed edge aside. -/
private theorem mem_edgeRest {X : Diagram σ} {v v' : ℕ} {w : List Mark}
    (hs : X.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) {ε : End}
    (h0 : ε ≠ End.leg v 0) (h0' : ε ≠ End.leg v' 0) :
    (ε ∈ (edgeRest v X).starts ↔ ε ∈ X.starts) ∧ (ε ∈ (edgeRest v X).stops ↔ ε ∈ X.stops) := by
  have e : edgeRest v X = X.setStrands (X.strands.erase (End.leg v 0, w, End.leg v' 0)) := by
    unfold edgeRest
    rw [hs]
  rw [e]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨t, List.mem_of_mem_erase ht, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨t, (List.mem_erase_of_ne fun e => h0 (by rw [e])).2 ht, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨t, List.mem_of_mem_erase ht, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨t, (List.mem_erase_of_ne fun e => h0' (by rw [e])).2 ht, rfl⟩

/-- A mark of the rest of a diagram is a mark of the diagram. -/
private theorem mem_marks_of_mem_edgeRest {X : Diagram σ} {v : ℕ} {x : Mark}
    (h : x ∈ (edgeRest v X).marks) : x ∈ X.marks := by
  unfold edgeRest at h
  split at h
  · rcases mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
    · exact mem_marks.2 (Or.inl ⟨s, List.mem_of_mem_erase hs, hx⟩)
    · exact mem_marks.2 (Or.inr ⟨w, hw, hx⟩)
  · exact h

/-- A mark of the word of the edge is a mark of the diagram. -/
private theorem mem_marks_of_mem_edgeWord {X : Diagram σ} {v : ℕ} {x : Mark}
    (h : x ∈ edgeWord v X) : x ∈ X.marks := by
  unfold edgeWord at h
  split at h
  · next s hs => exact mem_marks.2 (Or.inl ⟨s, List.mem_of_find?_eq_some hs, h⟩)
  · cases h

/-- The arrow ends of two words, one of them with one more arrow end, agree up to their order
when they do without this arrow end. -/
private theorem filter_perm_of_perm_cons {m : Mark} (hm : m ≠ Mark.wen) {a w a' w' : List Mark}
    (hp : (a.filter fun x => x ≠ Mark.wen).Perm (w.filter fun x => x ≠ Mark.wen))
    (ha : a'.Perm (m :: a)) (hw : w'.Perm (m :: w)) :
    (a'.filter fun x => x ≠ Mark.wen).Perm (w'.filter fun x => x ≠ Mark.wen) := by
  refine (ha.filter _).trans (List.Perm.trans ?_ (hw.filter _).symm)
  rw [List.filter_cons_of_pos (by simpa using hm), List.filter_cons_of_pos (by simpa using hm)]
  exact hp.cons m

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The relation VI as a sum of three diagrams with coefficients. -/
private theorem formalSum_viTerms (d : Diagram Unit) (u : ℕ) (m : Mark) :
    ArrowRel.formalSum K (ArrowRel.viTerms d u m) =
      ((if d.isOut (End.leg u 0) then 1 else -1 : ℤ) : K) •
          Finsupp.single (insertAt (End.leg u 0) m (d.bindMarks (rmF m))) (1 : K) +
        (((if d.isOut (End.leg u 1) then 1 else -1 : ℤ) : K) •
          Finsupp.single (insertAt (End.leg u 1) m (d.bindMarks (rmF m))) (1 : K) +
        ((if d.isOut (End.leg u 2) then 1 else -1 : ℤ) : K) •
          Finsupp.single (insertAt (End.leg u 2) m (d.bindMarks (rmF m))) (1 : K)) := by
  rw [Finsupp.smul_single_one, Finsupp.smul_single_one, Finsupp.smul_single_one]
  change ((([0, 1, 2] : List Leg).map fun l => ((if d.isOut (End.leg u l) then 1 else -1 : ℤ),
    insertAt (End.leg u l) m (d.bindMarks (rmF m)))).map fun t =>
      Finsupp.single t.2 (t.1 : K)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- The unzip of an edge between two vertices on a VI relation, when the edge can be unzipped
in each of its three diagrams. -/
private theorem opLin_edgeTerms_viTerms {v v' : ℕ} {d : Diagram Unit} {u : ℕ} {m : Mark}
    (hT : ∀ l : Leg, (insertAt (End.leg u l) m (d.bindMarks (rmF m))).Valid)
    (hU : ∀ l : Leg, EdgeUnzippable v v' (insertAt (End.leg u l) m (d.bindMarks (rmF m)))) :
    opLin K (ArrowOp.edgeTerms v v') (ArrowRel.formalSum K (ArrowRel.viTerms d u m)) =
      ((if d.isOut (End.leg u 0) then 1 else -1 : ℤ) : K) •
          ArrowOp.splitSum (fun a b => Finsupp.single (edgeGlue v v' a b
            (edgeRest v (insertAt (End.leg u 0) m (d.bindMarks (rmF m))))) (1 : K))
            (edgeWord v (insertAt (End.leg u 0) m (d.bindMarks (rmF m)))) +
        (((if d.isOut (End.leg u 1) then 1 else -1 : ℤ) : K) •
          ArrowOp.splitSum (fun a b => Finsupp.single (edgeGlue v v' a b
            (edgeRest v (insertAt (End.leg u 1) m (d.bindMarks (rmF m))))) (1 : K))
            (edgeWord v (insertAt (End.leg u 1) m (d.bindMarks (rmF m)))) +
        ((if d.isOut (End.leg u 2) then 1 else -1 : ℤ) : K) •
          ArrowOp.splitSum (fun a b => Finsupp.single (edgeGlue v v' a b
            (edgeRest v (insertAt (End.leg u 2) m (d.bindMarks (rmF m))))) (1 : K))
            (edgeWord v (insertAt (End.leg u 2) m (d.bindMarks (rmF m))))) := by
  rw [formalSum_viTerms, map_add, map_add, map_smul, map_smul, map_smul,
    opLin_edgeTerms_single K (hT 0) (hU 0), opLin_edgeTerms_single K (hT 1) (hU 1),
    opLin_edgeTerms_single K (hT 2) (hU 2)]

/-- The unzip of an edge between two vertices sends the relation VI of a valid diagram in
which the edge can be unzipped into the span of the relations. -/
theorem opLin_edgeTerms_vi (v v' : ℕ) {d : Diagram Unit} {u : ℕ} {m : Mark} (hd : d.Valid)
    (hu : u < d.vertices.length) (hm : m ∈ d.marks) (hw : m ≠ Mark.wen)
    (hU : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (ArrowRel.formalSum K (ArrowRel.viTerms d u m)) ∈
      Submodule.span K (ArrowRel K o) := by
  -- the diagram without the arrow end and the three diagrams of the relation
  have hXs : (d.bindMarks (rmF m)).HasSkeleton := by
    unfold HasSkeleton
    rw [strandEnds_bindMarks]
    exact hd.1
  have hXd : ParityEq d (d.bindMarks (rmF m)) := by
    refine parityEq_of_wenSame (wenSame_bindMarks d _ fun z => ?_) rfl rfl
    unfold rmF
    by_cases hz : z = Mark.wen
    · subst hz
      rw [if_neg (Ne.symm hw), if_pos rfl]
      rfl
    · rw [if_neg hz]
      by_cases h1 : z = m
      · rw [if_pos h1]
        rfl
      · rw [if_neg h1]
        simpa [wenCount, List.count_cons] using hz
  have hUX : EdgeUnzippable v v' (d.bindMarks (rmF m)) :=
    (hXd.edgeUnzippable_iff hd.1 hXs v v').1 hU
  have hT : ∀ l : Leg, (insertAt (End.leg u l) m (d.bindMarks (rmF m))).Valid := fun l =>
    valid_insertAt_rmF hd hw hm (hd.exists_strand_leg hu l)
  have hUT : ∀ l : Leg,
      EdgeUnzippable v v' (insertAt (End.leg u l) m (d.bindMarks (rmF m))) := fun l =>
    ((parityEq_of_wenSame (wenSame_insertAt _ _ m hw) rfl rfl).edgeUnzippable_iff hXs
      (hT l).1 v v').1 hUX
  have hZ := EdgeCut.of_edgeUnzippable hXs hUX
  obtain ⟨hvv, -, -, -, -, wX, hsX, -⟩ := id hUX
  have hsd : (End.leg v 0, wX, End.leg v' 0) ∈ (d.bindMarks (rmF m)).strands :=
    (strandFrom_some hsX).1
  have hstart : End.leg v 0 ∈ d.starts := by
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hsd
    exact List.mem_map.2 ⟨t, ht, congrArg Prod.fst e⟩
  have hstop : End.leg v' 0 ∈ d.stops := by
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hsd
    exact List.mem_map.2 ⟨t, ht, congrArg (fun s : Strand => s.2.2) e⟩
  rw [opLin_edgeTerms_viTerms K hT hUT]
  by_cases huv : u = v
  · -- the arrow end at the vertex at which the edge starts
    subst huv
    obtain ⟨hr0, hw0⟩ := edgeRest_insertAt_stem hXs hsX m
    obtain ⟨hr1, hw1⟩ := edgeRest_insertAt_of_ne hsX (ε := End.leg u 1)
      (fun e => absurd (leg_inj.1 e).2 (by decide))
      (fun e => absurd (leg_inj.1 e).2 (by decide)) m
    obtain ⟨hr2, hw2⟩ := edgeRest_insertAt_of_ne hsX (ε := End.leg u 2)
      (fun e => absurd (leg_inj.1 e).2 (by decide))
      (fun e => absurd (leg_inj.1 e).2 (by decide)) m
    have s0 : d.isOut (End.leg u 0) = false :=
      Bool.eq_false_iff.2 fun h => HasSkeleton.not_mem_stops hd.1 hstart (isOut_iff.1 h)
    have e : ∀ A B C D : Diagram Unit →₀ K, (((if false then 1 else -1 : ℤ) : ℤ) : K) • (A + B) +
        ((((if true then 1 else -1 : ℤ) : ℤ) : K) • C +
          (((if true then 1 else -1 : ℤ) : ℤ) : K) • D) = (C - A) + (D - B) := by
      intro A B C D
      simp only [if_true, Bool.false_eq_true, if_false, Int.cast_one, Int.cast_neg, one_smul,
        neg_smul]
      abel
    rw [hr0, hw0, hr1, hw1, hr2, hw2, s0, hU.2.1, hU.2.2.1, ArrowOp.splitSum_cons hw, e,
      ← ArrowOp.splitSum_sub, ← ArrowOp.splitSum_sub, ← ArrowOp.splitSum_add]
    refine ArrowOp.splitSum_mem fun p hp => Submodule.add_mem _ ?_ ?_
    · refine single_sub_single_mem_span_of_same K o ?_ ?_
        (same_edgeGlue_insertAt_inner hZ m p.1 p.2)
      · have h := valid_edgeGlue (hT 1) (hUT 1) (wi := p.1) (wo := p.2)
          (by rw [hw1]; exact ArrowOp.splitWord_filter_perm hp)
        rw [hr1] at h
        exact h
      · have hq := filter_perm_of_perm_cons hw (ArrowOp.splitWord_filter_perm hp)
          (List.Perm.refl (m :: (p.1 ++ p.2))) (List.Perm.refl _)
        rw [← hw0] at hq
        have h := valid_edgeGlue (hT 0) (hUT 0) (wi := m :: p.1) (wo := p.2) hq
        rw [hr0] at h
        exact h
    · refine single_sub_single_mem_span_of_same K o ?_ ?_
        (same_edgeGlue_insertAt_outer hZ m p.1 p.2)
      · have h := valid_edgeGlue (hT 2) (hUT 2) (wi := p.1) (wo := p.2)
          (by rw [hw2]; exact ArrowOp.splitWord_filter_perm hp)
        rw [hr2] at h
        exact h
      · have hq := filter_perm_of_perm_cons hw (ArrowOp.splitWord_filter_perm hp)
          (List.perm_middle (l₁ := p.1) (l₂ := p.2)) (List.Perm.refl _)
        rw [← hw0] at hq
        have h := valid_edgeGlue (hT 0) (hUT 0) (wi := p.1) (wo := m :: p.2) hq
        rw [hr0] at h
        exact h
  by_cases huv' : u = v'
  · -- the arrow end at the vertex at which the edge stops
    subst huv'
    obtain ⟨hr0, hw0⟩ := edgeRest_insertAt_stem' hXs hsX m
    obtain ⟨hr1, hw1⟩ := edgeRest_insertAt_of_ne hsX (ε := End.leg u 1)
      (fun e => absurd (leg_inj.1 e).2 (by decide))
      (fun e => absurd (leg_inj.1 e).2 (by decide)) m
    obtain ⟨hr2, hw2⟩ := edgeRest_insertAt_of_ne hsX (ε := End.leg u 2)
      (fun e => absurd (leg_inj.1 e).2 (by decide))
      (fun e => absurd (leg_inj.1 e).2 (by decide)) m
    have s1 : d.isOut (End.leg u 1) = false := Bool.eq_false_iff.2 fun h =>
      HasSkeleton.not_mem_stops hd.1 (strandFrom_isSome_iff.1 hU.2.2.2.1) (isOut_iff.1 h)
    have s2 : d.isOut (End.leg u 2) = false := Bool.eq_false_iff.2 fun h =>
      HasSkeleton.not_mem_stops hd.1 (strandFrom_isSome_iff.1 hU.2.2.2.2.1) (isOut_iff.1 h)
    have e : ∀ A B C D : Diagram Unit →₀ K, (((if true then 1 else -1 : ℤ) : ℤ) : K) • (A + B) +
        ((((if false then 1 else -1 : ℤ) : ℤ) : K) • C +
          (((if false then 1 else -1 : ℤ) : ℤ) : K) • D) = (A - C) + (B - D) := by
      intro A B C D
      simp only [if_true, Bool.false_eq_true, if_false, Int.cast_one, Int.cast_neg, one_smul,
        neg_smul]
      abel
    have e' : ∀ F : List Mark → List Mark → Diagram Unit →₀ K, ∀ w : List Mark,
        ArrowOp.splitSum F (w ++ [m]) = ArrowOp.splitSum (fun a b => F (a ++ [m]) b) w +
          ArrowOp.splitSum (fun a b => F a (b ++ [m])) w := by
      intro F w
      rw [ArrowOp.splitSum_append, ← ArrowOp.splitSum_add]
      refine ArrowOp.splitSum_congr fun p _ => ?_
      rw [ArrowOp.splitSum_cons hw, ArrowOp.splitSum_nil, ArrowOp.splitSum_nil,
        List.append_nil, List.append_nil]
    rw [hr0, hw0, hr1, hw1, hr2, hw2, isOut_iff.2 hstop, s1, s2, e', e,
      ← ArrowOp.splitSum_sub, ← ArrowOp.splitSum_sub, ← ArrowOp.splitSum_add]
    refine ArrowOp.splitSum_mem fun p hp => Submodule.add_mem _ ?_ ?_
    · refine single_sub_single_mem_span_of_same K o ?_ ?_
        (same_edgeGlue_insertAt_inner' hZ m p.1 p.2)
      · have hq := filter_perm_of_perm_cons hw (ArrowOp.splitWord_filter_perm hp)
          (a' := (p.1 ++ [m]) ++ p.2) (by
            rw [List.append_assoc]
            exact List.perm_middle)
          (List.perm_append_singleton m _)
        rw [← hw0] at hq
        have h := valid_edgeGlue (hT 0) (hUT 0) (wi := p.1 ++ [m]) (wo := p.2) hq
        rw [hr0] at h
        exact h
      · have h := valid_edgeGlue (hT 1) (hUT 1) (wi := p.1) (wo := p.2)
          (by rw [hw1]; exact ArrowOp.splitWord_filter_perm hp)
        rw [hr1] at h
        exact h
    · refine single_sub_single_mem_span_of_same K o ?_ ?_
        (same_edgeGlue_insertAt_outer' hZ m p.1 p.2)
      · have hq := filter_perm_of_perm_cons hw (ArrowOp.splitWord_filter_perm hp)
          (a' := p.1 ++ (p.2 ++ [m])) (by
            rw [← List.append_assoc]
            exact List.perm_append_singleton m _)
          (List.perm_append_singleton m _)
        rw [← hw0] at hq
        have h := valid_edgeGlue (hT 0) (hUT 0) (wi := p.1) (wo := p.2 ++ [m]) hq
        rw [hr0] at h
        exact h
      · have h := valid_edgeGlue (hT 2) (hUT 2) (wi := p.1) (wo := p.2)
          (by rw [hw2]; exact ArrowOp.splitWord_filter_perm hp)
        rw [hr2] at h
        exact h
  · -- the arrow end at a vertex that is not a vertex of the edge
    have hne : ∀ l l' : Leg, End.leg u l ≠ End.leg v l' ∧ End.leg u l ≠ End.leg v' l' :=
      fun l l' => ⟨fun e => huv (leg_inj.1 e).1, fun e => huv' (leg_inj.1 e).1⟩
    have hr := fun l : Leg => edgeRest_insertAt_of_ne hsX (hne l 0).1 (hne l 0).2 m
    have hmr := fun l : Leg => mem_edgeRest hsX (hne l 0).1 (hne l 0).2
    have hmem : ∀ l : Leg, End.leg u l ∈ (edgeRest v (d.bindMarks (rmF m))).starts ∨
        End.leg u l ∈ (edgeRest v (d.bindMarks (rmF m))).stops := by
      intro l
      obtain ⟨s, hs, h | h⟩ := hd.exists_strand_leg hu l
      · exact Or.inl ((hmr l).1.2
          (List.mem_map.2 ⟨rmS m s, List.mem_map.2 ⟨s, hs, rfl⟩, h⟩))
      · exact Or.inr ((hmr l).2.2
          (List.mem_map.2 ⟨rmS m s, List.mem_map.2 ⟨s, hs, rfl⟩, h⟩))
    rw [(hr 0).1, (hr 0).2, (hr 1).1, (hr 1).2, (hr 2).1, (hr 2).2, ArrowOp.smul_splitSum,
      ArrowOp.smul_splitSum, ArrowOp.smul_splitSum, ← ArrowOp.splitSum_add,
      ← ArrowOp.splitSum_add]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    rw [edgeGlue_insertAt hZ (hne 0) (hmem 0), edgeGlue_insertAt hZ (hne 1) (hmem 1),
      edgeGlue_insertAt hZ (hne 2) (hmem 2)]
    -- the diagram of the relation VI of which this is the relation
    have hD : (insertAt (End.leg (shiftDown [v, v'] u) 0) m
        (edgeGlue v v' p.1 p.2 (edgeRest v (d.bindMarks (rmF m))))).Valid := by
      have h := valid_edgeGlue (hT 0) (hUT 0) (wi := p.1) (wo := p.2)
        (by rw [(hr 0).2]; exact ArrowOp.splitWord_filter_perm hp)
      rw [(hr 0).1, edgeGlue_insertAt hZ (hne 0) (hmem 0)] at h
      exact h
    have hmX : m ∉ (d.bindMarks (rmF m)).marks := by
      rw [marks_bindMarks]
      exact ArrowOp.not_mem_flatMap_rmF m d.marks
    have hmG : m ∉ (edgeGlue v v' p.1 p.2 (edgeRest v (d.bindMarks (rmF m)))).marks := by
      intro h
      have h' := (marks_edgeGlue_perm v v' p.1 p.2 _).mem_iff.1 h
      rw [List.mem_append, List.mem_append, ← or_assoc] at h'
      rcases h' with h' | h'
      · exact hmX (mem_marks_of_mem_edgeWord ((ArrowOp.mem_of_mem_splitWord hp m).1 h'))
      · exact hmX (mem_marks_of_mem_edgeRest h')
    have hlen : shiftDown [v, v'] u < ((d.vertices.eraseIdx (max v v')).eraseIdx
        (min v v')).length := by
      have hv : v < d.vertices.length :=
        lt_of_leg_mem_skeletonEnds (hd.1.subset (mem_strandEnds_of_mem_starts hstart))
      have hv' : v' < d.vertices.length :=
        lt_of_leg_mem_skeletonEnds (hd.1.subset (mem_strandEnds_of_mem_stops hstop))
      have h1 : max v v' < d.vertices.length := max_lt hv hv'
      have h2 : min v v' < d.vertices.length - 1 := by omega
      rw [List.length_eraseIdx, List.length_eraseIdx, if_pos h1, if_pos h2]
      have h3 := shiftDown_pair_lt hv hv' hvv hu huv huv'
      omega
    have hu' : shiftDown [v, v'] u < (insertAt (End.leg (shiftDown [v, v'] u) 0) m
        (edgeGlue v v' p.1 p.2 (edgeRest v (d.bindMarks (rmF m))))).vertices.length := by
      change _ < (((edgeRest v (d.bindMarks (rmF m))).vertices.eraseIdx (max v v')).eraseIdx
        (min v v')).length
      rw [vertices_edgeRest]
      exact hlen
    have hmD : m ∈ (insertAt (End.leg (shiftDown [v, v'] u) 0) m
        (edgeGlue v v' p.1 p.2 (edgeRest v (d.bindMarks (rmF m))))).marks :=
      mem_marks_insertAt (mem_strandEnds.1 (mem_strandEnds_edgeGlue hZ (hne 0) (hmem 0) p.1 p.2))
    have hs : ∀ l : Leg, (insertAt (End.leg (shiftDown [v, v'] u) 0) m
        (edgeGlue v v' p.1 p.2 (edgeRest v (d.bindMarks (rmF m))))).isOut
          (End.leg (shiftDown [v, v'] u) l) = d.isOut (End.leg u l) := by
      intro l
      rw [insertAt_eq_edit, isOut_edit id (insertStrand_ends _ _)]
      refine (isOut_edgeGlue hZ (hne l) p.1 p.2).trans (Bool.eq_iff_iff.2 ?_)
      rw [isOut_iff, isOut_iff, (hmr l).2]
      change End.leg u l ∈ (d.strands.map (rmS m)).map _ ↔ _
      rw [List.map_map]
      rfl
    have h := formalSum_viTerms_mem_span K o hD hu' hmD hw
    rw [formalSum_viTerms, bindMarks_rmF_insertAt hmG, hs 0, hs 1, hs 2] at h
    exact h

end ArrowSpace

end WFoamB
