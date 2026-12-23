import Canon.Lemmas.WFoam.ChordRel.Basic

/-!
# The orientation switch and the relations of chord diagrams

The orientation switch of an edge and of a closed component, with its sign `-1` for every
chord end on what is reversed, sends the relations of chord diagrams to relations
(`WFoamB.ChordRel.respects_chordSwitch`, `WFoamB.ChordRel.respects_chordSwitchLoop`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ChordSpace

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-! ### The value on the two sorts of relations -/

/-- The value on a 4T list. -/
theorem evalTerms_fourTTerms (F : Diagram Unit → M) (d : Diagram Unit) (a b : ℕ) :
    evalTerms K F (ArrowRel.fourTTerms d a b) =
      (F (ArrowRel.reattach d (Mark.under a) (Mark.over b) true) -
          F (ArrowRel.reattach d (Mark.under a) (Mark.over b) false)) +
        (F (ArrowRel.reattach d (Mark.under a) (Mark.under b) true) -
          F (ArrowRel.reattach d (Mark.under a) (Mark.under b) false)) := by
  simp [ArrowRel.fourTTerms, sub_eq_add_neg, add_assoc]

/-- The value on a VI list. -/
theorem evalTerms_viTerms (F : Diagram Unit → M) (d : Diagram Unit) (v : ℕ) (m : Mark) :
    evalTerms K F (ArrowRel.viTerms d v m) =
      ∑ l : Leg, (((if d.isOut (End.leg v l) then 1 else -1 : ℤ) : K)) •
        F (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))) := by
  unfold ArrowRel.viTerms evalTerms
  rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-! ### Changing the signs of the vertices -/

/-- The number of vertices is the same in all diagrams of a shape. -/
theorem SameShape.length_vertices {d d' : Diagram Unit} (h : SameShape d d') :
    d'.vertices.length = d.vertices.length :=
  congrArg List.length h.2.1

/-- A chord diagram with the signs of its vertices changed is a chord diagram. -/
theorem IsChordDiagram.setVertices {d : Diagram Unit} (hd : IsChordDiagram d) {vs : List Bool}
    (h : vs.length = d.vertices.length) : IsChordDiagram (d.setVertices vs) :=
  ⟨(valid_setVertices d vs h).2 hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩

/-- The class of a diagram with given signs of its vertices respects the relations between
diagrams with as many vertices. -/
theorem respectsOn_setVertices (vs : List Bool) :
    RespectsOn K (fun d => vs.length = d.vertices.length)
      fun d => cls K (d.setVertices vs) where
  rewrite d d' hP hd hd' hr := by
    refine (respects_cls K).rewrite _ _ trivial (hd.setVertices hP)
      (hd'.setVertices (hP.trans hr.sameShape.length_vertices.symm)) ?_
    rcases hr with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨h.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    · exact Or.inr (Or.inl ⟨σ, rfl⟩)
    · exact Or.inr (Or.inr ⟨c, rfl⟩)
  fourT d a b hP hd ha hb hab := by
    refine Eq.trans ?_ ((respects_cls K).fourT (d.setVertices vs) a b trivial
      (hd.setVertices hP) ha hb hab)
    rw [evalTerms_fourTTerms, evalTerms_fourTTerms]
    rfl
  vi d v m hP hd hv hm := by
    refine Eq.trans ?_ ((respects_cls K).vi (d.setVertices vs) v m trivial (hd.setVertices hP)
      (by simpa [hP] using hv) hm)
    rw [evalTerms_viTerms, evalTerms_viTerms]
    rfl

/-! ### Words in which a chord end is moved -/

/-- The length of a word in which a chord end is moved next to another one. -/
theorem length_flatMap_reF {m m' : Mark} (hne : m ≠ m') (b : Bool) (w : List Mark) :
    (w.flatMap (reF m m' b)).length = (w.flatMap (rmF m)).length + w.count m' := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih,
      List.count_cons]
    unfold reF rmF
    by_cases h1 : x = m
    · simp [h1, hne]
    · by_cases h2 : x = m'
      · subst h2
        cases b <;> simp [h1] <;> omega
      · simp [h1, h2]
        omega

/-! ### The switch of an edge -/

/-- The switched diagram of a chord diagram is a chord diagram. -/
theorem IsChordDiagram.switch {d : Diagram Unit} (hd : IsChordDiagram d) (ε : End) :
    IsChordDiagram (d.switch id ε) := by
  have hnd := HasSkeleton.nodup_strandEnds hd.1.1
  refine ⟨(valid_switch id ε d).2 hd.1, by rw [caps_switch hnd]; exact hd.2.1, ?_, ?_⟩
  · exact fun h => hd.2.2.1 ((Diagram.mem_marks_switch id ε d _).1 h)
  · have e : (d.switch id ε).ends = d.ends := by rw [switch_eq_map hnd]; rfl
    rw [e]
    exact hd.2.2.2

/-- Two writings that differ by the order of the edges keep doing so after a switch. -/
theorem relisted_switch {d d' : Diagram Unit} (hnd : d.strandEnds.Nodup)
    (hnd' : d'.strandEnds.Nodup) (h : Relisted d d') (ε : End) :
    Relisted (d.switch id ε) (d'.switch id ε) := by
  rw [switch_eq_map hnd, switch_eq_map hnd']
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

/-- Two writings that list the same edges are equal as diagrams on a skeleton. -/
theorem same_of_relisted {σ : Type} {d d' : Diagram σ} (h : Relisted d d') : Same d d' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, List.Perm.of_eq h.2.2.2.2.2⟩

/-- The signed class of the diagram with the edge at `ε` reversed respects the relations
between diagrams of one shape, for a given value of the classes that respects them. -/
theorem respectsOn_switch (ε : End) {n : ℕ} {F : Diagram Unit → M}
    (hF : RespectsOn K (fun d => n = d.vertices.length) F) :
    RespectsOn K (fun d => n = d.vertices.length) fun d =>
      ((-1 : K) ^ (wordAt ε d).length) • F (d.switch id ε) where
  rewrite d d' hP hd hd' hr := by
    have hnd := HasSkeleton.nodup_strandEnds hd.1.1
    have hnd' := HasSkeleton.nodup_strandEnds hd'.1.1
    have hP' : n = (d.switch id ε).vertices.length := by rw [vertices_switch hnd]; exact hP
    rcases hr with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
    · rw [(same_of_relisted h).wordAt_eq hnd hnd' ε,
        hF.rewrite _ _ hP' (hd.switch ε) (hd'.switch ε) (Or.inl (relisted_switch hnd hnd' h ε))]
    · have e := switch_mapMarks hd.1 (Mark.map σ) ε
      rw [hF.rewrite _ _ hP' (hd.switch ε) (hd'.switch ε) (Or.inr (Or.inl ⟨σ, e⟩)),
        mapMarks_eq_reword, wordAt_reword rfl, List.length_map]
    · have e := switch_mapMarks hd.1
        (fun z => if z = Mark.over c then Mark.under c else if z = Mark.under c then Mark.over c
          else z) ε
      rw [hF.rewrite _ _ hP' (hd.switch ε) (hd'.switch ε) (Or.inr (Or.inr ⟨c, e⟩))]
      unfold swapMarks
      rw [mapMarks_eq_reword, wordAt_reword rfl, List.length_map]
  fourT d a b hP hd ha hb hab := by
    have hnd := HasSkeleton.nodup_strandEnds hd.1.1
    have hD := hd.switch ε
    have hP' : n = (d.switch id ε).vertices.length := by rw [vertices_switch hnd]; exact hP
    have key : ∀ m', m' ≠ Mark.under a → m' ≠ Mark.wen →
        ((-1 : K) ^ (wordAt ε (ArrowRel.reattach d (Mark.under a) m' true)).length) •
              F ((ArrowRel.reattach d (Mark.under a) m' true).switch id ε) -
            ((-1 : K) ^ (wordAt ε (ArrowRel.reattach d (Mark.under a) m' false)).length) •
              F ((ArrowRel.reattach d (Mark.under a) m' false).switch id ε) =
          ((-1 : K) ^ ((wordAt ε d).flatMap (rmF (Mark.under a))).length) •
            (F (ArrowRel.reattach (d.switch id ε) (Mark.under a) m' true) -
              F (ArrowRel.reattach (d.switch id ε) (Mark.under a) m' false)) := by
      intro m' hne hw
      have hlen : ∀ β, (wordAt ε (ArrowRel.reattach d (Mark.under a) m' β)).length =
          ((wordAt ε d).flatMap (rmF (Mark.under a))).length + (wordAt ε d).count m' := fun β => by
        rw [reattach_eq, bindMarks_eq_reword, wordAt_reword rfl, length_flatMap_reF hne.symm]
      rw [switch_reattach hd.1 _ hw true ε, switch_reattach hd.1 _ hw false ε, hlen, hlen]
      by_cases hmem : m' ∈ wordAt ε d
      · have hc : (wordAt ε d).count m' = 1 :=
          le_antisymm (hd.1.count_wordAt_le_one hw ε) (List.count_pos_iff.2 hmem)
        rw [if_pos hmem, if_pos hmem, hc, pow_succ, Bool.not_true, Bool.not_false, mul_neg_one,
          neg_smul, neg_smul, smul_sub]
        abel
      · rw [if_neg hmem, if_neg hmem, List.count_eq_zero.2 hmem, add_zero, smul_sub]
    rw [evalTerms_fourTTerms, key (Mark.over b) (over_ne_under b a) (over_ne_wen b),
      key (Mark.under b) (fun h => hab (Sum.inr.inj (Sum.inl.inj h)).symm) (under_ne_wen b), ← smul_add,
      ← evalTerms_fourTTerms (K := K), hF.fourT _ a b hP' hD (by rw [chords_switch]; exact ha)
        (by rw [chords_switch]; exact hb) hab, smul_zero]
  vi d v m hP hd hv hm := by
    have hnd := HasSkeleton.nodup_strandEnds hd.1.1
    have hD := hd.switch ε
    have hP' : n = (d.switch id ε).vertices.length := by rw [vertices_switch hnd]; exact hP
    have key : ∀ l : Leg,
        (((if d.isOut (End.leg v l) then 1 else -1 : ℤ) : K)) •
          (((-1 : K) ^ (wordAt ε (Diagram.insertAt (End.leg v l) m
              (d.bindMarks (rmF m)))).length) •
            F ((Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))).switch id ε)) =
          ((-1 : K) ^ ((wordAt ε d).flatMap (rmF m)).length) •
            ((((if (d.switch id ε).isOut (End.leg v l) then 1 else -1 : ℤ) : K)) •
              F (Diagram.insertAt (End.leg v l) m ((d.switch id ε).bindMarks (rmF m)))) := by
      intro l
      obtain ⟨t₀, ht₀, he⟩ := hd.1.exists_strand_leg hv l
      have hndX : (d.bindMarks (rmF m)).strandEnds.Nodup := by
        rw [strandEnds_bindMarks]
        exact hnd
      have hlen : (wordAt ε (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m)))).length =
          ((wordAt ε d).flatMap (rmF m)).length +
            if t₀.1 = ε ∨ t₀.2.2 = ε then 1 else 0 := by
        rcases wordAt_cases ε (d.bindMarks (rmF m)) with ⟨hs, hno, e0⟩ | ⟨s, hs, hsm, hsε, e0⟩
        · have e1 : wordAt ε (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))) = [] := by
            unfold wordAt
            rw [strandAt_insertAt, hs]
            rfl
          rw [bindMarks_eq_reword, wordAt_reword rfl] at e0
          rw [e1, e0, if_neg (show ¬(t₀.1 = ε ∨ t₀.2.2 = ε) from
            hno (rmS m t₀) (List.mem_map_of_mem ht₀))]
          rfl
        · have e1 : wordAt ε (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))) =
              (insS (End.leg v l) m s).2.1 := by
            unfold wordAt
            rw [strandAt_insertAt, hs]
            rfl
          rw [bindMarks_eq_reword, wordAt_reword rfl] at e0
          rw [e1, e0]
          have ht₀X : rmS m t₀ ∈ (d.bindMarks (rmF m)).strands := List.mem_map_of_mem ht₀
          by_cases hε : t₀.1 = ε ∨ t₀.2.2 = ε
          · rw [if_pos hε, eq_of_common_end hndX hsm ht₀X hsε hε,
              (insS_perm m (s := rmS m t₀) (ε := End.leg v l) he).length_eq]
            rfl
          · have hse : ¬ (s.1 = End.leg v l ∨ s.2.2 = End.leg v l) := fun h =>
              hε (by
                have hts := eq_of_common_end hndX hsm ht₀X h he
                subst hts
                exact hsε)
            rw [if_neg hε, insS_of_ne m (fun h => hse (Or.inl h)) fun h => hse (Or.inr h)]
            rfl
      rw [switch_insertAt_rmF hd.1, hlen, isOut_switch hnd ht₀ he ε, smul_smul, smul_smul]
      congr 1
      by_cases hε : t₀.1 = ε ∨ t₀.2.2 = ε
      · rw [if_pos hε, if_pos hε]
        cases d.isOut (End.leg v l) <;> simp [pow_succ]
      · rw [if_neg hε, if_neg hε, add_zero, mul_comm]
    rw [evalTerms_viTerms, Finset.sum_congr rfl fun l _ => key l, ← Finset.smul_sum,
      ← evalTerms_viTerms, hF.vi _ v m hP' hD (by rw [vertices_switch hnd]; exact hv)
        (mem_marks_of_valid hd.1 hD.1 (congrArg List.length (chords_switch d ε)) hm
          (hd.ne_wen hm)), smul_zero]

/-- The orientation switch of an edge sends relations to relations. -/
theorem respects_chordSwitch (ε : End) :
    Respects K fun d => evalTerms K (cls K) (chordSwitch ε d) := by
  refine respects_of_shape fun d₀ hd₀ => ?_
  cases hs₀ : d₀.strandAt ε with
  | none =>
    refine ⟨cls K, respectsOn_cls _, fun d hd h => ?_⟩
    have hs : d.strandAt ε = none := by
      refine List.find?_eq_none.2 fun t ht => ?_
      obtain ⟨t', ht', e⟩ := List.mem_map.1 (h.2.2.1.mem_iff.1
        (List.mem_map.2 ⟨t, ht, rfl⟩ : (t.1, t.2.2) ∈ d.strands.map fun s => (s.1, s.2.2)))
      have := not_end_of_strandAt_eq_none hs₀ ht'
      simp only [Prod.mk.injEq] at e
      rw [e.1, e.2] at this
      simpa using this
    unfold chordSwitch
    rw [hs]
    simp
  | some s₀ =>
    refine ⟨fun d => ((-1 : K) ^ (wordAt ε d).length) •
      cls K ((d.switch id ε).setVertices (SKTG.flipAt s₀.2.2 (SKTG.flipAt s₀.1 d₀.vertices))), ?_,
      fun d hd h => ?_⟩
    · have hlen : (SKTG.flipAt s₀.2.2 (SKTG.flipAt s₀.1 d₀.vertices)).length = d₀.vertices.length := by
        have : ∀ (e : End) (vs : List Bool), (SKTG.flipAt e vs).length = vs.length := fun e vs => by
          rcases e with i | ⟨v, l⟩ | c <;> simp only [SKTG.flipAt]
          split_ifs <;> simp
        rw [this, this]
      have h' := respectsOn_switch (K := K) ε
        (respectsOn_setVertices (K := K) (SKTG.flipAt s₀.2.2 (SKTG.flipAt s₀.1 d₀.vertices)))
      exact ⟨fun d d' hP => h'.rewrite d d' (hlen.trans hP.length_vertices.symm),
        fun d a b hP => h'.fourT d a b (hlen.trans hP.length_vertices.symm),
        fun d v m hP => h'.vi d v m (hlen.trans hP.length_vertices.symm)⟩
    · obtain ⟨hs₀m, hs₀ε⟩ := strandAt_some hs₀
      obtain ⟨t, ht, e⟩ := List.mem_map.1 (h.2.2.1.mem_iff.2
        (List.mem_map.2 ⟨s₀, hs₀m, rfl⟩ : (s₀.1, s₀.2.2) ∈ d₀.strands.map fun s => (s.1, s.2.2)))
      simp only [Prod.mk.injEq] at e
      have hnd := HasSkeleton.nodup_strandEnds hd.1.1
      have htε : t.1 = ε ∨ t.2.2 = ε := by rw [e.1, e.2]; exact hs₀ε
      cases hs : d.strandAt ε with
      | none => exact absurd htε (not_end_of_strandAt_eq_none hs ht)
      | some s =>
        obtain ⟨hsm, hsε⟩ := strandAt_some hs
        have hst : s = t := eq_of_common_end hnd hsm ht hsε htε
        subst hst
        unfold chordSwitch
        rw [hs]
        have e' : switchWith id ε d =
            (d.switch id ε).setVertices (SKTG.flipAt s₀.2.2 (SKTG.flipAt s₀.1 d₀.vertices)) := by
          unfold switchWith
          rw [hs, ← e.1, ← e.2, ← h.2.1]
        simp only [evalTerms_cons, evalTerms_nil, add_zero, e', wordAt_eq hnd hsm hsε]
        push_cast
        rfl

/-! ### The switch of a closed component -/

/-- The diagram with the closed component number `k` reversed. -/
theorem switchLoop_eq {d : Diagram Unit} {k : ℕ} {w : List Mark} (h : d.loops[k]? = some w) :
    switchLoop id k d = d.setLoops (d.loops.set k w.reverse) := by
  unfold switchLoop
  rw [h]
  exact congrArg (fun cs => (d.setLoops (d.loops.set k w.reverse)).setChords cs)
    (eq_of_length_eq_unit (by simp))

/-- A chord diagram with a closed component reversed is a chord diagram, with the same
marks. -/
theorem IsChordDiagram.reverseLoop {d : Diagram Unit} (hd : IsChordDiagram d) {k : ℕ}
    {w : List Mark} (h : d.loops[k]? = some w) :
    IsChordDiagram (d.setLoops (d.loops.set k w.reverse)) ∧
      (d.setLoops (d.loops.set k w.reverse)).marks.Perm d.marks := by
  obtain ⟨hk, hkw⟩ := List.getElem?_eq_some_iff.1 h
  have hp : (d.loops.set k w.reverse).flatten.Perm d.loops.flatten := by
    have e1 : d.loops = d.loops.take k ++ w :: d.loops.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k d.loops, List.drop_eq_getElem_cons hk, hkw]
    have e2 : d.loops.set k w.reverse = d.loops.take k ++ w.reverse :: d.loops.drop (k + 1) :=
      List.set_eq_take_append_cons_drop.trans (if_pos hk)
    conv_rhs => rw [e1]
    rw [e2]
    simp only [List.flatten_append, List.flatten_cons]
    exact (((List.reverse_perm w).append_right _)).append_left _
  have hm : (d.setLoops (d.loops.set k w.reverse)).marks.Perm d.marks := by
    unfold Diagram.marks Diagram.words
    simp only [setLoops, strands_mk, loops_mk, List.flatten_append]
    exact hp.append_left _
  exact ⟨⟨⟨hd.1.1, (hasChords_congr hm rfl).2 hd.1.2⟩, hd.2.1,
    fun h' => hd.2.2.1 (hm.subset h'), hd.2.2.2⟩, hm⟩

/-- In a chord diagram a mark on a closed component lies on no edge and on no other closed
component. -/
theorem not_mem_of_mem_loop {d : Diagram Unit} (hd : IsChordDiagram d) {k : ℕ} {w : List Mark}
    (h : d.loops[k]? = some w) {x : Mark} (hx : x ∈ w) :
    (∀ t ∈ d.strands, x ∉ t.2.1) ∧ ∀ j u, j ≠ k → d.loops[j]? = some u → x ∉ u := by
  obtain ⟨hk, hkw⟩ := List.getElem?_eq_some_iff.1 h
  have hmem : x ∈ d.marks :=
    Diagram.mem_marks.2 (Or.inr ⟨w, List.mem_of_getElem? h, hx⟩)
  have hc := ArrowFlow.count_marks_of_valid hd.1 (hd.ne_wen hmem) hmem
  have e1 : d.loops = d.loops.take k ++ w :: d.loops.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k d.loops, List.drop_eq_getElem_cons hk, hkw]
  unfold Diagram.marks Diagram.words at hc
  rw [e1, List.flatten_append, List.flatten_append, List.flatten_cons, List.count_append,
    List.count_append, List.count_append] at hc
  have hw1 := List.count_pos_iff.2 hx
  refine ⟨fun t ht hxt => ?_, fun j u hjk hj hxu => ?_⟩
  · have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨t.2.1,
      List.mem_map_of_mem (f := fun s : Strand => s.2.1) ht, hxt⟩)
    omega
  · obtain ⟨hj', hju⟩ := List.getElem?_eq_some_iff.1 hj
    rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
    · have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨u,
        List.mem_of_getElem? (i := j) (by rw [List.getElem?_take_of_lt hlt]; exact hj), hxu⟩)
      omega
    · have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨u,
        List.mem_of_getElem? (i := j - (k + 1)) (l := d.loops.drop (k + 1)) (by
          rw [List.getElem?_drop, show k + 1 + (j - (k + 1)) = j by omega]
          exact hj), hxu⟩)
      omega

/-- The signed class of the diagram with the closed component number `k` reversed. -/
noncomputable def revLoopCls (K : Type*) [Field K] (k : ℕ) (d : Diagram Unit) : Classes K :=
  match d.loops[k]? with
  | none => cls K d
  | some w => ((-1 : K) ^ w.length) • cls K (d.setLoops (d.loops.set k w.reverse))

/-- The value of the switch of a closed component. -/
theorem evalTerms_chordSwitchLoop (k : ℕ) (d : Diagram Unit) :
    evalTerms K (cls K) (chordSwitchLoop k d) = revLoopCls K k d := by
  unfold chordSwitchLoop revLoopCls
  cases h : d.loops[k]? with
  | none => simp
  | some w =>
    rw [evalTerms_cons, evalTerms_nil, add_zero, switchLoop_eq h]
    push_cast
    rfl

/-- The orientation switch of a closed component sends relations to relations. -/
theorem respects_chordSwitchLoop (k : ℕ) :
    Respects K fun d => evalTerms K (cls K) (chordSwitchLoop k d) := by
  have e : (fun d => evalTerms K (cls K) (chordSwitchLoop k d)) = revLoopCls K k :=
    funext (evalTerms_chordSwitchLoop k)
  rw [e]
  refine respects_of_shape fun d₀ _ => ?_
  by_cases hk₀ : k < d₀.loops.length
  swap
  · refine ⟨cls K, respectsOn_cls _, fun d _ h => ?_⟩
    have : d.loops[k]? = none := List.getElem?_eq_none (by rw [h.2.2.2]; omega)
    unfold revLoopCls
    rw [this]
  refine ⟨revLoopCls K k, ⟨fun d d' hP hd hd' hr => ?_, fun d a b hP hd ha hb hab => ?_,
    fun d v m hP hd hv hm => ?_⟩, fun _ _ _ => rfl⟩
  · obtain ⟨w, hw⟩ : ∃ w, d.loops[k]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [hP.2.2.2]; exact hk₀)⟩
    unfold revLoopCls
    rw [hw]
    rcases hr with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨w', hw'⟩ : ∃ w', d'.loops[k]? = some w' :=
        ⟨_, List.getElem?_eq_getElem (by
          rw [(Rewritten.sameShape (Or.inl h)).2.2.2, hP.2.2.2]; exact hk₀)⟩
      have hr' : (w' : Cycle Mark) = (w : Cycle Mark) := by
        have e := congrArg (fun L => L[k]?) ((relisted_iff d d').1 h).2.2.2.2.2
        simp only [List.getElem?_map, hw, hw', Option.map_some, Option.some.injEq] at e
        exact e
      have hrot : w'.IsRotated w := Cycle.coe_eq_coe.1 hr'
      rw [hw']
      simp only
      rw [hrot.perm.length_eq, (respects_cls K).rewrite _ _ trivial (hd.reverseLoop hw).1
        (hd'.reverseLoop hw').1 (Or.inl ((relisted_iff _ _).2
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩))]
      simp only [setLoops, loops_mk, List.map_set, ((relisted_iff d d').1 h).2.2.2.2.2]
      rw [Cycle.coe_eq_coe.2 hrot.reverse]
    · have hw' : (d.mapMarks (Mark.map σ)).loops[k]? = some (w.map (Mark.map σ)) := by
        simp [Diagram.mapMarks, List.getElem?_map, hw]
      rw [hw']
      simp only
      rw [List.length_map, (respects_cls K).rewrite _ _ trivial (hd.reverseLoop hw).1
        (hd'.reverseLoop hw').1 (Or.inr (Or.inl ⟨σ, ?_⟩))]
      simp [Diagram.mapMarks, List.map_set, List.map_reverse]
    · have hw' : (d.swapMarks (Mark.over c) (Mark.under c)).loops[k]? =
          some (w.map fun z => if z = Mark.over c then Mark.under c
            else if z = Mark.under c then Mark.over c else z) := by
        simp [Diagram.swapMarks, Diagram.mapMarks, List.getElem?_map, hw]
      rw [hw']
      simp only
      rw [List.length_map, (respects_cls K).rewrite _ _ trivial (hd.reverseLoop hw).1
        (hd'.reverseLoop hw').1 (Or.inr (Or.inr ⟨c, ?_⟩))]
      simp [Diagram.swapMarks, Diagram.mapMarks, List.map_set, List.map_reverse]
  · obtain ⟨w, hw⟩ : ∃ w, d.loops[k]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [hP.2.2.2]; exact hk₀)⟩
    obtain ⟨hD, -⟩ := hd.reverseLoop hw
    have key : ∀ m', m' ≠ Mark.under a → m' ≠ Mark.wen →
        revLoopCls K k (ArrowRel.reattach d (Mark.under a) m' true) -
            revLoopCls K k (ArrowRel.reattach d (Mark.under a) m' false) =
          ((-1 : K) ^ (w.flatMap (rmF (Mark.under a))).length) •
            (cls K (ArrowRel.reattach (d.setLoops (d.loops.set k w.reverse))
                (Mark.under a) m' true) -
              cls K (ArrowRel.reattach (d.setLoops (d.loops.set k w.reverse))
                (Mark.under a) m' false)) := by
      intro m' hne hmw
      have hval : ∀ β, revLoopCls K k (ArrowRel.reattach d (Mark.under a) m' β) =
          ((-1 : K) ^ ((w.flatMap (rmF (Mark.under a))).length + w.count m')) •
            cls K (ArrowRel.reattach (d.setLoops (d.loops.set k w.reverse)) (Mark.under a) m'
              (if m' ∈ w then !β else β)) := by
        intro β
        have hw' : (ArrowRel.reattach d (Mark.under a) m' β).loops[k]? =
            some (w.flatMap (reF (Mark.under a) m' β)) := by
          rw [reattach_eq]
          simp [Diagram.bindMarks, List.getElem?_map, hw]
        unfold revLoopCls
        rw [hw']
        simp only
        rw [length_flatMap_reF hne.symm]
        congr 2
        by_cases hmem : m' ∈ w
        · obtain ⟨hs1, hs2⟩ := not_mem_of_mem_loop hd hw hmem
          rw [if_pos hmem, reattach_eq, reattach_eq]
          have e1 : (d.strands.map fun s : Strand =>
              (s.1, s.2.1.flatMap (reF (Mark.under a) m' β), s.2.2)) =
              d.strands.map fun s : Strand =>
                (s.1, s.2.1.flatMap (reF (Mark.under a) m' (!β)), s.2.2) :=
            List.map_congr_left fun s hs => by rw [flatMap_reF_congr (hs1 s hs) β (!β)]
          have e2 : (d.loops.map fun u => u.flatMap (reF (Mark.under a) m' β)).set k
              (w.flatMap (reF (Mark.under a) m' β)).reverse =
              (d.loops.set k w.reverse).map fun u => u.flatMap (reF (Mark.under a) m' (!β)) := by
            apply List.ext_getElem?
            intro j
            by_cases hjk : j = k
            · subst hjk
              simp [reverse_flatMap_reF,
                (List.getElem?_eq_some_iff.1 hw).1]
            · simp only [List.getElem?_set, List.getElem?_map, if_neg (Ne.symm hjk)]
              cases hu : d.loops[j]? with
              | none => rfl
              | some u =>
                simp [flatMap_reF_congr (hs2 j u hjk hu) β (!β)]
          simp only [Diagram.bindMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk,
            vertices_mk, caps_mk, chords_mk]
          rw [e1, e2]
        · rw [if_neg hmem, reattach_eq, reattach_eq]
          simp only [Diagram.bindMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk,
            vertices_mk, caps_mk, chords_mk, List.map_set]
          rw [reverse_flatMap_reF, flatMap_reF_congr (by simpa using hmem) (!β) β]
      rw [hval, hval]
      by_cases hmem : m' ∈ w
      · have hc : w.count m' = 1 := le_antisymm
          (hd.1.count_le_one (List.mem_append_right _ (List.mem_of_getElem? hw)) hmw)
          (List.count_pos_iff.2 hmem)
        rw [if_pos hmem, if_pos hmem, hc, pow_succ, Bool.not_true, Bool.not_false, mul_neg_one,
          neg_smul, neg_smul, smul_sub]
        abel
      · rw [if_neg hmem, if_neg hmem, List.count_eq_zero.2 hmem, add_zero, smul_sub]
    rw [evalTerms_fourTTerms, key (Mark.over b) (over_ne_under b a) (over_ne_wen b),
      key (Mark.under b) (fun h => hab (Sum.inr.inj (Sum.inl.inj h)).symm) (under_ne_wen b), ← smul_add,
      ← evalTerms_fourTTerms (K := K), (respects_cls K).fourT _ a b trivial hD ha hb hab, smul_zero]
  · obtain ⟨w, hw⟩ : ∃ w, d.loops[k]? = some w :=
      ⟨_, List.getElem?_eq_getElem (by rw [hP.2.2.2]; exact hk₀)⟩
    obtain ⟨hD, hperm⟩ := hd.reverseLoop hw
    have hterm : ∀ l : Leg,
        revLoopCls K k (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))) =
          ((-1 : K) ^ (w.flatMap (rmF m)).length) • cls K (Diagram.insertAt (End.leg v l) m
            ((d.setLoops (d.loops.set k w.reverse)).bindMarks (rmF m))) := by
      intro l
      have hw' : (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))).loops[k]? =
          some (w.flatMap (rmF m)) := by
        simp [Diagram.insertAt, Diagram.bindMarks, List.getElem?_map, hw]
      unfold revLoopCls
      rw [hw']
      simp only
      congr 2
      simp [Diagram.insertAt, Diagram.bindMarks, List.map_set, flatMap_rmF_reverse]
    have hvi := (respects_cls K).vi _ v m trivial hD hv (hperm.symm.subset hm)
    rw [evalTerms_viTerms] at hvi ⊢
    rw [Finset.sum_congr rfl fun l _ => by rw [hterm l, smul_comm], ← Finset.smul_sum]
    exact (congrArg (((-1 : K) ^ (w.flatMap (rmF m)).length) • ·) hvi).trans (smul_zero _)

end WFoamB.ChordRel
