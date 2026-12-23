import Canon.Lemmas.WFoam.SKTG.Plane.Dress
import Canon.Lemmas.WFoam.SKTG.Plane.Glue

/-!
# Tangles put into a plane diagram at any place

A diagram is cut open at some place of an edge or of a closed component, and a tangle with two ends
is put there. For the place at the start of the edge this is the insertion of knotted graphs. When
the diagram and the tangle are planar, the result is planar.

## Main definitions

* `WFoamB.SKTG.cutEdge`, `WFoamB.SKTG.cutLoop`: diagrams cut open.
* `WFoamB.SKTG.plug`: a tangle put at the place of the cut.

## Main results

* `WFoamB.SKTG.IsDiagram.plug_cutEdge`, `WFoamB.SKTG.IsDiagram.plug_cutLoop`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {T S : Diagram Bool} {i : ℕ}

/-- The diagram `T` whose edge `t` is cut open after its first `m` marks. The first part stops at
the tangle end `T.ends + i` and the second part starts at the tangle end `T.ends + (1 - i)`. -/
def cutEdge (t : Strand) (m i : ℕ) (T : Diagram Bool) : Diagram Bool :=
  T.setStrands ((t.1, t.2.1.take m, End.tangle (T.ends + i)) ::
    (End.tangle (T.ends + (1 - i)), t.2.1.drop m, t.2.2) :: T.strands.erase t)

/-- The diagram `T` whose closed component number `k` is cut open after its first `m` marks. The
edge stops at the tangle end `T.ends + i` and starts at the tangle end `T.ends + (1 - i)`. -/
def cutLoop (k m i : ℕ) (T : Diagram Bool) : Diagram Bool :=
  (T.setStrands ((End.tangle (T.ends + (1 - i)), (T.loops.getD k []).rotate m,
    End.tangle (T.ends + i)) :: T.strands)).setLoops (T.loops.eraseIdx k)

/-- The tangle `S` put into the diagram `J`, which is cut open: the edge of `J` that stops at the
end `J.ends + i` runs on in `S` at its end `i`, and the edge of `S` that stops at its other end runs
on in `J`. -/
def plug (i : ℕ) (J S : Diagram Bool) : Diagram Bool :=
  (fuse (End.tangle (J.ends + (1 - i))) (fuse (End.tangle (J.ends + i)) (juxt J S))).setEnds J.ends

/-- The heights on the two sides lift the flow at every end of a diagram without caps. -/
theorem IsLift.sub_eq {F E F' E'} (h : IsLift F E F' E' T) (hT : T.HasSkeleton) (hc : T.caps = 0) :
    ∀ e ∈ T.strandEnds, (E' e).1 - (E' e).2 = E e := fun e he => by
  rcases mem_skeletonEnds_cases (hT.subset he) with ⟨k, hk, rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨c, h, rfl⟩
  · exact h.tangle k hk
  · exact h.leg v hv l
  · omega

/-- The heights on the two sides lift the flow at every mark of a diagram without wens. -/
theorem IsLift.sub_eq_mark {F E F' E'} (h : IsLift F E F' E' T) (hT : T.Valid)
    (hw : Mark.wen ∉ T.marks) : ∀ x ∈ T.marks, ∀ i, (F' x i).1 - (F' x i).2 = F x i :=
      fun x hx i => by
  rcases hT.mark_lt hx with rfl | ⟨c, hc, rfl | rfl⟩
  exacts [absurd hx hw, (h.mark c hc i).1, (h.mark c hc i).2]

theorem cutsAt_cutEdge (hT : IsDiagram T) {t : Strand} (ht : t ∈ T.strands) (m i : ℕ) :
    CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + (1 - i))) T (cutEdge t m i T) := by
  have hp := List.perm_cons_erase ht
  have hall : ∀ {P : Strand → Prop}, (∀ s ∈ T.strands, P s) ↔ P t ∧ ∀ s ∈ T.strands.erase t, P s :=
    fun {P} => by
      rw [← List.forall_mem_cons]
      exact forall_congr' fun s => by rw [hp.mem_iff]
  have he0 : ∀ s ∈ T.strands, s.1 ∈ T.strandEnds := fun s hs =>
    List.mem_flatMap.2 ⟨s, hs, by simp⟩
  have he1 : ∀ s ∈ T.strands, s.2.2 ∈ T.strandEnds := fun s hs =>
    List.mem_flatMap.2 ⟨s, hs, by simp⟩
  have hne := fun k => ne_tangle_of_mem hT.1.1 k
  have key : ∀ {α : Type} {ι : α → α} {F : Mark → Bool → α} {E : End → α} {p : α},
      Follows ι F (update E (End.tangle (T.ends + (1 - i))) p)
        (update E (End.tangle (T.ends + i)) (ι p)) (cutEdge t m i T) ↔
        (Runs ι F (E t.1) (t.2.1.take m) (ι p) ∧ Runs ι F p (t.2.1.drop m) (E t.2.2)) ∧
          (∀ s ∈ T.strands.erase t, Runs ι F (E s.1) s.2.1 (E s.2.2)) ∧
            ∀ w ∈ T.loops, ∃ u, Runs ι F u w (ι u) := by
    intro α ι F E p
    have hc : (∀ s ∈ T.strands.erase t,
      Runs ι F (update E (End.tangle (T.ends + (1 - i))) p s.1) s.2.1
        (update E (End.tangle (T.ends + i)) (ι p) s.2.2)) ↔
          ∀ s ∈ T.strands.erase t, Runs ι F (E s.1) s.2.1 (E s.2.2) :=
      forall₂_congr fun s hs => by
        rw [update_of_ne (hne _ _ (he0 s (List.mem_of_mem_erase hs))),
          update_of_ne (hne i _ (he1 s (List.mem_of_mem_erase hs)))]
    simp only [Follows, cutEdge, setStrands, strands_mk, loops_mk, List.forall_mem_cons, hc,
      update_self, update_of_ne (hne _ _ (he0 t ht)), update_of_ne (hne i _ (he1 t ht)), and_assoc]
  have hF : ∀ {α : Type} {ι : α → α} {F : Mark → Bool → α} {E : End → α} (_ : Involutive ι),
      Follows ι F E E T ↔ (∃ m', Runs ι F (E t.1) (t.2.1.take m) m' ∧
        Runs ι F (ι m') (t.2.1.drop m) (E t.2.2)) ∧
          (∀ s ∈ T.strands.erase t, Runs ι F (E s.1) s.2.1 (E s.2.2)) ∧
            ∀ w ∈ T.loops, ∃ u, Runs ι F u w (ι u) := by
    intro α ι F E hι
    rw [← runs_append hι, List.take_append_drop, Follows, hall, and_assoc]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun x hx => ?_, fun {F E p} h => ?_,
    fun {F E F' E' p} h h' => ?_⟩
  · exact (List.Perm.swap ..).trans ((hp.map fun s : Strand => s.1).symm.cons _)
  · exact (hp.map fun s : Strand => s.2.2).symm.cons _
  · rcases mem_marks.1 hx with ⟨s, hs, hx⟩ | h
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact mem_marks.2 (Or.inl ⟨t, ht, List.mem_of_mem_take hx⟩)
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact mem_marks.2 (Or.inl ⟨t, ht, List.mem_of_mem_drop hx⟩)
        · exact mem_marks.2 (Or.inl ⟨s, List.mem_of_mem_erase hs, hx⟩)
    · exact mem_marks.2 (Or.inr h)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := key.1 h
    exact (hF neg_involutive).2
      ⟨⟨_, h1, by rwa [show flowRule.opp = Neg.neg from rfl, neg_neg]⟩, h3⟩
  · obtain ⟨⟨h1, -⟩, -⟩ := key.1 h'
    obtain ⟨⟨m', h2, h3⟩, h4⟩ := (hF Prod.swap_swap).1 h.follows
    refine ⟨m'.swap, ?_, key.2 ⟨⟨?_, h3⟩, h4⟩⟩
    · have h5 := h2.comp (κ := Neg.neg) (φ := fun a : ℚ × ℚ => a.1 - a.2)
        fun a => (neg_sub _ _).symm
      rw [h.sub_eq hT.1.1 hT.2.1 _ (he0 t ht), runs_congr fun x hx => funext
        (h.sub_eq_mark hT.1 hT.2.2.1 x (mem_marks.2 (Or.inl ⟨t, ht, List.mem_of_mem_take hx⟩)))]
          at h5
      have h6 : m'.1 - m'.2 = -p := h5.eq_right h1
      show m'.2 - m'.1 = p
      linarith
    · rwa [show sideRule.opp = Prod.swap from rfl, Prod.swap_swap]

theorem cutsAt_cutLoop (hT : IsDiagram T) {k : ℕ} (hk : k < T.loops.length) (m i : ℕ) :
    CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + (1 - i))) T (cutLoop k m i T) := by
  have hp : T.loops.Perm (T.loops[k] :: T.loops.eraseIdx k) :=
    (List.getElem_cons_eraseIdx_perm hk).symm
  have hne := fun k => ne_tangle_of_mem hT.1.1 k
  have hr : T.loops[k] ~r T.loops[k].rotate m := ⟨m, rfl⟩
  have hw : T.loops.getD k [] = T.loops[k] := List.getD_eq_getElem _ _ hk
  have hm : ∀ x ∈ T.loops[k].rotate m, x ∈ T.marks := fun x hx =>
    mem_marks.2 (Or.inr ⟨_, List.getElem_mem hk, List.mem_rotate.1 hx⟩)
  have key : ∀ {α : Type} {ι : α → α} {F : Mark → Bool → α} {E : End →
    α} {p : α} (_ : Involutive ι),
      Follows ι F (update E (End.tangle (T.ends + (1 - i))) p)
        (update E (End.tangle (T.ends + i)) (ι p)) (cutLoop k m i T) ↔
          Runs ι F p (T.loops[k].rotate m) (ι p) ∧ Follows ι F E E T := by
    intro α ι F E p hι
    have hc : (∀ t ∈ T.strands, Runs ι F (update E (End.tangle (T.ends + (1 - i))) p t.1) t.2.1
        (update E (End.tangle (T.ends + i)) (ι p) t.2.2)) ↔
          ∀ t ∈ T.strands, Runs ι F (E t.1) t.2.1 (E t.2.2) :=
      forall₂_congr fun t ht => by
        rw [update_of_ne (hne _ _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)),
          update_of_ne (hne i _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩))]
    have hl : (∀ w ∈ T.loops, ∃ u, Runs ι F u w (ι u)) ↔
        (∃ u, Runs ι F u T.loops[k] (ι u)) ∧ ∀ w ∈ T.loops.eraseIdx k, ∃ u, Runs ι F u w (ι u) := by
      rw [← List.forall_mem_cons (p := fun w => ∃ u, Runs ι F u w (ι u))]
      exact forall_congr' fun t => by rw [hp.mem_iff]
    simp only [Follows, cutLoop, setStrands, setLoops, strands_mk, loops_mk, List.forall_mem_cons,
      update_self, hc, hl, hw]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, exists_runs_of_isRotated hι hr.symm ⟨p, h1⟩, h3⟩,
      fun ⟨h1, h2, _, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  refine ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _, fun x hx => ?_,
    fun h => ((key neg_involutive).1 h).2, fun {F E F' E' p} h h' => ?_⟩
  · rcases mem_marks.1 hx with ⟨t, ht, hx⟩ | ⟨w, hw, hx⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact hm x (hw ▸ hx)
      · exact mem_marks.2 (Or.inl ⟨t, ht, hx⟩)
    · exact mem_marks.2 (Or.inr ⟨w, List.mem_of_mem_eraseIdx hw, hx⟩)
  · have h1 := ((key neg_involutive).1 h').1
    obtain ⟨u, hu⟩ := exists_runs_of_isRotated Prod.swap_swap hr
      (h.follows.2 _ (List.getElem_mem hk))
    by_cases hw : T.loops[k].rotate m = []
    · exact ⟨(p, 0), sub_zero p, (key Prod.swap_swap).2 ⟨by rw [hw]; rfl, h.follows⟩⟩
    · refine ⟨u, ?_, (key Prod.swap_swap).2 ⟨hu, h.follows⟩⟩
      have h2 := hu.comp (κ := Neg.neg) (φ := fun a : ℚ × ℚ => a.1 - a.2)
        fun a => (neg_sub _ _).symm
      rw [runs_congr fun x hx => funext (h.sub_eq_mark hT.1 hT.2.2.1 x (hm x hx))] at h2
      exact (h2.eq_of_ne_nil neg_involutive hw h1).1

/-- The skeleton of a diagram with two more tangle ends. -/
theorem skeletonEnds_setEnds_perm (hi : i = 0 ∨ i = 1) (n : ℕ) (d : Diagram Bool) :
    (d.setEnds (n + 2)).skeletonEnds.Perm
      (End.tangle (n + i) :: End.tangle (n + (1 - i)) :: (d.setEnds n).skeletonEnds) := by
  have h : ((List.range (n + 2)).map End.tangle).Perm
      (End.tangle (n + i) :: End.tangle (n + (1 - i)) :: (List.range n).map End.tangle) := by
    rw [List.range_succ, List.range_succ, List.append_assoc, List.map_append]
    refine List.perm_append_comm.trans
      (List.Perm.append_right (l₂ := [End.tangle (n + i), End.tangle (n + (1 - i))]) _ ?_)
    rcases hi with rfl | rfl
    exacts [List.Perm.refl _, List.Perm.swap ..]
  exact (h.append_right _).append_right _

/-- A cut diagram is valid once its two new ends are counted. -/
theorem CutsAt.valid {T' : Diagram Bool} (hT : T.Valid) (hi : i = 0 ∨ i = 1)
    (h : CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + (1 - i))) T T')
    (hm : T'.marks.Perm T.marks) : (T'.setEnds (T.ends + 2)).Valid := by
  have hs : ∀ n, (T'.setEnds n).skeletonEnds = (T.setEnds n).skeletonEnds := fun n => by
    unfold skeletonEnds
    rw [show (T'.setEnds n).vertices = T.vertices from h.vertices,
      show (T'.setEnds n).caps = T.caps from h.caps]
    rfl
  refine ⟨?_, (hasChords_congr (d := T) hm (congrArg List.length h.chords)).2 hT.2⟩
  refine List.perm_iff_count.2 fun e => ?_
  have h1 := List.perm_iff_count.1 hT.1 e
  have h2 := (skeletonEnds_setEnds_perm hi T.ends T).count_eq e
  rw [hs, h2]
  show T'.strandEnds.count e = _
  rw [count_strandEnds] at h1 ⊢
  rw [h.starts.count_eq, h.stops.count_eq]
  simp only [List.count_cons] at *
  show _ = T.skeletonEnds.count e + _ + _
  omega

/-- A tangle put into a cut diagram gives a valid diagram again. -/
theorem CutsAt.isPlain_plug {T' : Diagram Bool} (hT : IsPlain T) (hS : IsPlain S) (h2 : S.ends = 2)
    (hi : i = 0 ∨ i = 1) (hi₀ : End.tangle i ∈ S.starts) (hi₁ : End.tangle (1 - i) ∈ S.stops)
    (h : CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + (1 - i))) T T')
    (hm : T'.marks.Perm T.marks) : IsPlain (plug i T' S) := by
  obtain ⟨⟨hn₀, hn₁⟩, hmem⟩ := h.juxt_facts hT.valid hS.valid hi₀ hi₁
  have hV := Valid.juxt hT.valid hS.valid
  set x := End.tangle (T.ends + i) with hx
  set y := End.tangle (T.ends + (1 - i)) with hy
  have hyx : y ≠ x := fun e => by have := Sum.inl.inj e; omega
  have hcx := count_fuse (hmem x (by simp)).2 (hmem x (by simp)).1
  have hcy := count_fuse (((mem_fuse hn₀ hn₁ (hmem x (by simp)).2 (hmem x (by simp)).1 y).2).2
    ⟨(hmem y (by simp)).2, hyx⟩)
      (((mem_fuse hn₀ hn₁ (hmem x (by simp)).2 (hmem x (by simp)).1 y).1).2
      ⟨(hmem y (by simp)).1, hyx⟩)
  have e1 : plug i T' S = (fuse y (fuse x (juxt T' S))).setEnds T.ends := by
    unfold plug
    rw [h.ends]
  have hmj : (juxt T' S).marks.Perm (juxt T S).marks := by
    refine (marks_juxt_perm T' S).trans (List.Perm.trans ?_ (marks_juxt_perm T S).symm)
    rw [h.chords]
    exact hm.append_right _
  rw [e1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, hT.ends⟩
  · have hst : (juxt T' S).starts.Perm (y :: (juxt T S).starts) := by
      simp only [Diagram.starts, juxt, strands_mk, List.map_append, h.ends,
        h.vertices, h.caps, h.chords]
      exact h.starts.append_right _
    have hsp : (juxt T' S).stops.Perm (x :: (juxt T S).stops) := by
      simp only [Diagram.stops, juxt, strands_mk, List.map_append, h.ends,
        h.vertices, h.caps, h.chords]
      exact h.stops.append_right _
    refine List.perm_iff_count.2 fun e => ?_
    have h3 := (List.perm_iff_count.1 hV.1) e
    have h4 := hcx e
    have h5 := hcy e
    have h6 : (juxt T S).skeletonEnds.Perm
        (x :: y :: ((fuse y (fuse x (juxt T' S))).setEnds T.ends).skeletonEnds) := by
      have hv : ((fuse y (fuse x (juxt T' S))).setEnds T.ends).vertices = (juxt T S).vertices := by
        show (fuse y (fuse x (juxt T' S))).vertices = _
        rw [vertices_fuse, vertices_fuse]
        exact congrArg (· ++ S.vertices) h.vertices
      have hc : ((fuse y (fuse x (juxt T' S))).setEnds T.ends).caps = (juxt T S).caps := by
        show (fuse y (fuse x (juxt T' S))).caps = _
        rw [caps_fuse, caps_fuse]
        exact congrArg (· + S.caps) h.caps
      have h7 := skeletonEnds_setEnds_perm hi T.ends (juxt T S)
      rw [show (juxt T S).setEnds (T.ends + 2) = juxt T S by rw [← h2]; rfl] at h7
      unfold skeletonEnds at h7 ⊢
      rwa [hv, hc]
    rw [hst.count_eq, hsp.count_eq] at h4
    rw [h6.count_eq, count_strandEnds] at h3
    show (fuse y (fuse x (juxt T' S))).strandEnds.count e = _
    rw [count_strandEnds]
    simp only [List.count_cons, beq_iff_eq] at h3 h4
    simp only [eq_comm (a := x), eq_comm (a := y)] at h3 h4
    omega
  · refine (hasChords_congr (d := juxt T S)
      (((marks_fuse_perm y _).trans (marks_fuse_perm x _)).trans hmj) ?_).2 hV.2
    show (fuse y (fuse x (juxt T' S))).chords.length = _
    rw [chords_fuse, chords_fuse, chords_juxt, chords_juxt, h.chords]
  · show (fuse y (fuse x (juxt T' S))).caps = 0
    rw [caps_fuse, caps_fuse]
    show T'.caps + S.caps = 0
    rw [h.caps, hT.caps, hS.caps]
  · intro hw
    have hw := (((marks_fuse_perm y _).trans (marks_fuse_perm x _)).trans hmj).mem_iff.1 hw
    rcases List.mem_append.1 ((marks_juxt_perm T S).mem_iff.1 hw) with hw | hw
    · exact hT.wen hw
    · obtain ⟨z, hz, e⟩ := List.mem_map.1 hw
      exact hS.wen ((Mark.map_eq_wen _ _).1 e ▸ hz)

/-- The ends of a tangle that can be inserted. -/
theorem Insertable.exists_ends (hS : S.HasSkeleton) (h : Insertable S) :
    let i := if S.isOut (End.tangle 0) then 1 else 0
    (i = 0 ∨ i = 1) ∧ End.tangle i ∈ S.starts ∧ End.tangle (1 - i) ∈ S.stops := by
  obtain ⟨h2, hne⟩ := h
  have hst : ∀ k < 2, S.isOut (End.tangle k) = false → End.tangle k ∈ S.starts := fun k hk h => by
    have hm : End.tangle k ∈ S.strandEnds :=
      hS.symm.subset (mem_skeletonEnds_tangle (by omega))
    rw [← List.count_pos_iff, count_strandEnds] at hm
    refine List.count_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [isOut_iff.2 (List.count_pos_iff.1 (by omega))] at h
    exact absurd h (by decide)
  cases h0 : S.isOut (End.tangle 0) <;> rw [h0] at hne
  · exact ⟨Or.inl rfl, hst 0 (by omega) h0, isOut_iff.1 (by simpa using hne.symm)⟩
  · exact ⟨Or.inr rfl, hst 1 (by omega) (by simpa using hne.symm), isOut_iff.1 h0⟩

/-- A planar tangle put into a cut of a planar diagram gives a planar diagram. -/
theorem CutsAt.isDiagram_plug {T' : Diagram Bool} (hT : IsDiagram T) (hS : IsDiagram S)
    (h2 : S.ends = 2) (hi : i = 0 ∨ i = 1) (hi₀ : End.tangle i ∈ S.starts)
    (hi₁ : End.tangle (1 - i) ∈ S.stops)
    (h : CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + (1 - i))) T T')
    (hm : T'.marks.Perm T.marks) : IsDiagram (plug i T' S) := by
  have hp := h.isPlain_plug hT.isPlain hS.isPlain h2 hi hi₀ hi₁ hm
  have e : plug i T' S = (fuse (End.tangle (T.ends + (1 - i))) (fuse (End.tangle (T.ends + i))
      (juxt T' S))).setEnds T.ends := by
    unfold plug
    rw [h.ends]
  refine hp.isDiagram ?_
  rw [e] at hp ⊢
  exact planar_of_cutsAt hT hS (by omega) h2 hi₀ hi₁ h hp

theorem marks_cutEdge_perm {t : Strand} (ht : t ∈ T.strands) (m i : ℕ) :
    (cutEdge t m i T).marks.Perm T.marks := by
  have h1 : (cutEdge t m i T).marks =
      t.2.1.take m ++ (t.2.1.drop m ++ ((T.strands.erase t).map fun s => s.2.1).flatten) ++
        T.loops.flatten := by
    simp [marks, words, cutEdge, setStrands]
  have h2 := ((List.perm_cons_erase ht).map fun s : Strand => s.2.1).flatten
  rw [h1, ← List.append_assoc, List.take_append_drop, marks, words, List.flatten_append]
  exact h2.symm.append_right _

theorem marks_cutLoop_perm {k : ℕ} (hk : k < T.loops.length) (m i : ℕ) :
    (cutLoop k m i T).marks.Perm T.marks := by
  have h1 : (cutLoop k m i T).marks = T.loops[k].rotate m ++
      (T.strands.map fun s => s.2.1).flatten ++ (T.loops.eraseIdx k).flatten := by
    simp [marks, words, cutLoop, setStrands, setLoops, hk]
  have h2 := (List.getElem_cons_eraseIdx_perm hk).flatten
  rw [h1, marks, words, List.flatten_append]
  refine (List.perm_append_comm.append_right _).trans ?_
  rw [List.append_assoc]
  exact (((List.rotate_perm _ _).append_right _).trans h2).append_left _

/-- **A planar tangle put into an edge of a planar diagram gives a planar diagram.** -/
theorem IsDiagram.plug_cutEdge (hT : IsDiagram T) (hS : IsDiagram S) (h : Insertable S) {t : Strand}
    (ht : t ∈ T.strands) (m : ℕ) :
    IsDiagram (plug (if S.isOut (End.tangle 0) then 1 else 0)
      (cutEdge t m (if S.isOut (End.tangle 0) then 1 else 0) T) S) := by
  obtain ⟨hi, hi₀, hi₁⟩ := h.exists_ends hS.1.1
  exact (cutsAt_cutEdge hT ht m _).isDiagram_plug hT hS h.1 hi hi₀ hi₁ (marks_cutEdge_perm ht m _)

/-- **A planar tangle put into a closed component of a planar diagram gives a planar diagram.** -/
theorem IsDiagram.plug_cutLoop (hT : IsDiagram T) (hS : IsDiagram S) (h : Insertable S) {k : ℕ}
    (hk : k < T.loops.length) (m : ℕ) :
    IsDiagram (plug (if S.isOut (End.tangle 0) then 1 else 0)
      (cutLoop k m (if S.isOut (End.tangle 0) then 1 else 0) T) S) := by
  obtain ⟨hi, hi₀, hi₁⟩ := h.exists_ends hS.1.1
  exact (cutsAt_cutLoop hT hk m _).isDiagram_plug hT hS h.1 hi hi₀ hi₁ (marks_cutLoop_perm hk m _)

end WFoamB.SKTG
