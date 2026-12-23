import Canon.Lemmas.WFoam.ChordRel.Closing
import Canon.Lemmas.WFoam.RelSpan.SplitSum

/-!
# Sliding a chord end along the boundary of a part of a diagram

In a chord diagram take some of the edges and closed components that carry both ends of each
of their chords, and a chord end `m` of another chord. Summing the 4T relations of `m` with
these chords and telescoping along every edge, and then using VI at the vertices of the part,
leaves a relation between the diagrams in which `m` sits at the boundary ends of the part
(`WFoamB.ChordRel.sum_boundary_eq_zero`). The diagrams are taken after a closing step.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ArrowOp

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M]

/-! ### Classes of two writings -/

/-- Two writings of one diagram are both chord diagrams or neither is. -/
theorem isChordDiagram_of_relisted {d d' : Diagram Unit} (h : Relisted d d')
    (hd : IsChordDiagram d) : IsChordDiagram d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (relisted_iff d d').1 h
  have hf : ∀ L L' : List (List Mark),
      L'.map (fun w : List Mark => (w : Cycle Mark)) =
        L.map (fun w : List Mark => (w : Cycle Mark)) → L'.flatten.Perm L.flatten := by
    intro L
    induction L with
    | nil => intro L' e; cases L' <;> simp_all
    | cons w L ih =>
      intro L' e
      cases L' with
      | nil => simp at e
      | cons w' L' =>
        simp only [List.map_cons, List.cons.injEq] at e
        rw [List.flatten_cons, List.flatten_cons]
        exact (Cycle.coe_eq_coe.1 e.1).perm.append (ih L' e.2)
  have hm : d'.marks.Perm d.marks := by
    unfold Diagram.marks Diagram.words
    rw [List.flatten_append, List.flatten_append]
    exact (h5.map fun s : Strand => s.2.1).flatten.append (hf _ _ h6)
  refine ⟨⟨?_, (hasChords_congr hm (congrArg List.length h4)).2 hd.1.2⟩, h3.trans hd.2.1,
    fun hw => hd.2.2.1 (hm.subset hw), h1 ▸ hd.2.2.2⟩
  show d'.strandEnds.Perm d'.skeletonEnds
  rw [skeletonEnds_eq, h1, h2, h3, ← skeletonEnds_eq]
  exact (h5.flatMap_right _).trans hd.1.1

/-- Two writings of one diagram have one class, chord diagrams or not. -/
theorem cls_relisted {d d' : Diagram Unit} (h : Relisted d d') : cls K d = cls K d' := by
  by_cases hd : IsChordDiagram d
  · exact (respects_cls K).rewrite d d' trivial hd (isChordDiagram_of_relisted h hd) (Or.inl h)
  · have hd' : ¬IsChordDiagram d' := fun h' => hd (isChordDiagram_of_relisted (relisted_symm h) h')
    have e : ∀ x, ¬IsChordDiagram x → cls K x = 0 := fun x hx => by
      unfold cls
      rw [show chordSum K [(1, x)] = 0 from ?_, Submodule.Quotient.mk_zero]
      ext y
      simp [chordSum, ArrowRel.formalSum, Finsupp.single_apply]
      exact fun e => hx (e ▸ y.2)
    rw [e d hd, e d' hd']

/-! ### Telescoping along a word -/

/-- The sum, over the marks of a word, of the differences of the value with `m` just before
the mark and just after it. -/
theorem sum_word_telescope {m : Mark} : ∀ (w : List Mark), w.Nodup → m ∉ w →
    ∀ f : List Mark → M,
      (w.map fun z => f (w.flatMap (reF m z true)) - f (w.flatMap (reF m z false))).sum =
        f (m :: w) - f (w ++ [m]) := by
  intro w
  induction w with
  | nil => intros; simp
  | cons z t ih =>
    intro hnd hm f
    obtain ⟨hz, hnd'⟩ := List.nodup_cons.1 hnd
    have hmz : z ≠ m := fun e => hm (by rw [e]; exact List.mem_cons_self)
    have hmt : m ∉ t := fun h => hm (List.mem_cons_of_mem _ h)
    have hfix : ∀ b, t.flatMap (reF m z b) = t := fun b => flatMap_reF_of_not_mem b hmt hz
    have hrest : ∀ z' ∈ t, ∀ b, (z :: t).flatMap (reF m z' b) = z :: t.flatMap (reF m z' b) :=
      fun z' hz' b => by
        have hne : z ≠ z' := fun e => hz (e ▸ hz')
        simp [List.flatMap_cons, reF, hmz, hne]
    rw [List.map_cons, List.sum_cons, List.map_congr_left fun z' hz' => by
      rw [hrest z' hz' true, hrest z' hz' false], ih hnd' hmt fun W => f (z :: W)]
    simp [List.flatMap_cons, hfix, reF, hmz]

/-- Moving a mark next to another one after it has been removed is moving it. -/
theorem bindMarks_reF_rmF {m z : Mark} (hz : z ≠ m) (b : Bool) (d : Diagram Unit) :
    (d.bindMarks (rmF m)).bindMarks (reF m z b) = ArrowRel.reattach d m z b := by
  rw [reattach_eq, bindMarks_eq_reword, bindMarks_eq_reword, bindMarks_eq_reword, reword_reword]
  refine reword_congr (fun w _ => ?_) _
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun x _ => ?_
  by_cases hx : x = m
  · subst hx
    simp [rmF, reF]
  · simp [rmF, hx]

/-! ### The 4T relation with either end of a chord -/

/-- The two ends of a chord `b`, with an end `m` of another chord moved before and after
them: the 4T relation. -/
theorem cls_fourT_any {d : Diagram Unit} (hd : IsChordDiagram d) {m : Mark} (hm : m ∈ d.marks)
    {b : ℕ} (hb : b < d.chords.length) (h1 : m ≠ Mark.over b) (h2 : m ≠ Mark.under b) :
    (cls K (ArrowRel.reattach d m (Mark.over b) true) -
        cls K (ArrowRel.reattach d m (Mark.over b) false)) +
      (cls K (ArrowRel.reattach d m (Mark.under b) true) -
        cls K (ArrowRel.reattach d m (Mark.under b) false)) = 0 := by
  have hmw := hd.ne_wen hm
  have hlt : ∀ c, m.chord = some c → c < d.chords.length := fun c hc => hd.1.chord_lt hm hc
  rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  rotate_left
  · have hc : c ≠ b := fun e => h2 (by rw [e])
    rw [← evalTerms_fourTTerms (K := K)]
    exact (respects_cls K).fourT d c b trivial hd (hlt c rfl) hb hc
  · exact absurd rfl hmw
  · have hc : c ≠ b := fun e => h1 (by rw [e])
    let g : Mark → Mark := fun z => if z = Mark.over c then Mark.under c
      else if z = Mark.under c then Mark.over c else z
    have hgo : g (Mark.over c) = Mark.under c := if_pos rfl
    have hgu : g (Mark.under c) = Mark.over c := by
      show (if _ then _ else _) = _
      rw [if_neg (over_ne_under c c).symm, if_pos rfl]
    have hgz : ∀ z, z ≠ Mark.over c → z ≠ Mark.under c → g z = z := fun z h h' => by
      show (if _ then _ else _) = _
      rw [if_neg h, if_neg h']
    have hinv : ∀ z, g (g z) = z := fun z => by
      by_cases e : z = Mark.over c
      · rw [e, hgo, hgu]
      · by_cases e' : z = Mark.under c
        · rw [e', hgu, hgo]
        · rw [hgz z e e', hgz z e e']
    have hD : IsChordDiagram (d.swapMarks (Mark.over c) (Mark.under c)) := by
      refine hd.of_sameShape (sameShape_mapMarks _ d) rfl ⟨?_, ?_⟩ ?_
      · show (d.mapMarks g).HasSkeleton
        unfold HasSkeleton
        rw [strandEnds_mapMarks]
        exact hd.1.1
      · refine (hasChords_congr (d := d)
          (d' := d.swapMarks (Mark.over c) (Mark.under c)) ?_ rfl).2 hd.1.2
        show (d.mapMarks g).marks.Perm d.marks
        rw [marks_mapMarks, List.perm_iff_count]
        intro x
        conv_lhs => rw [← hinv x]
        rw [List.count_map_of_injective _ g (Function.LeftInverse.injective hinv)]
        have hcnt : ∀ z, (z = Mark.over c ∨ z = Mark.under c) → d.marks.count z = 1 := by
          rintro z (rfl | rfl)
          · exact count_marks_of_valid hd.1 (over_ne_wen c) (over_mem_marks hd.1 (hlt c rfl))
          · exact count_marks_of_valid hd.1 (under_ne_wen c) (under_mem_marks hd.1 (hlt c rfl))
        by_cases e : x = Mark.over c
        · rw [e, hgo, hcnt _ (Or.inr rfl), hcnt _ (Or.inl rfl)]
        · by_cases e' : x = Mark.under c
          · rw [e', hgu, hcnt _ (Or.inr rfl), hcnt _ (Or.inl rfl)]
          · rw [hgz x e e']
      · intro hw
        rw [show (d.swapMarks (Mark.over c) (Mark.under c)).marks = d.marks.map g from
          marks_mapMarks _ _] at hw
        obtain ⟨z, hz, e⟩ := List.mem_map.1 hw
        refine hd.ne_wen hz ?_
        rw [← hinv z, e, hgz _ (over_ne_wen c).symm (under_ne_wen c).symm]
    have key : ∀ z, z ≠ Mark.over c → z ≠ Mark.under c → z ∈ d.marks → ∀ β,
        cls K (ArrowRel.reattach (d.swapMarks (Mark.over c) (Mark.under c)) (Mark.under c) z β) =
          cls K (ArrowRel.reattach d (Mark.over c) z β) := by
      intro z hz1 hz2 hzm β
      have e : ArrowRel.reattach (d.swapMarks (Mark.over c) (Mark.under c)) (Mark.under c) z β =
          (ArrowRel.reattach d (Mark.over c) z β).swapMarks (Mark.over c) (Mark.under c) := by
        show ArrowRel.reattach (d.mapMarks g) _ _ _ = (ArrowRel.reattach d _ _ _).mapMarks g
        rw [reattach_eq, reattach_eq, mapMarks_eq_reword, mapMarks_eq_reword,
          bindMarks_eq_reword, bindMarks_eq_reword, reword_reword, reword_reword]
        refine reword_congr (fun w _ => ?_) _
        rw [List.flatMap_map, List.map_flatMap]
        refine List.flatMap_congr fun x _ => ?_
        by_cases hx : x = Mark.over c
        · subst hx
          simp [reF, hgo]
        · have hgx : g x ≠ Mark.under c := fun e => hx (by rw [← hinv x, e, hgu])
          by_cases hxz : x = z
          · subst hxz
            cases β <;> simp [reF, hx, hgz x hz1 hz2, hgo, hz2]
          · have hgxz : g x ≠ z := fun e => hxz (by rw [← hinv x, e, hgz z hz1 hz2])
            simp [reF, hx, hgx, hxz, hgxz]
      have hR : IsChordDiagram (ArrowRel.reattach d (Mark.over c) z β) :=
        hd.reattach (Ne.symm hz1) (over_mem_marks hd.1 (hlt c rfl)) hzm β
      have hR' : IsChordDiagram (ArrowRel.reattach (d.swapMarks (Mark.over c) (Mark.under c))
          (Mark.under c) z β) := by
        refine hD.reattach (Ne.symm hz2) ?_ ?_ β
        · exact under_mem_marks hD.1 (hlt c rfl)
        · rw [show (d.swapMarks (Mark.over c) (Mark.under c)).marks = d.marks.map g from
            marks_mapMarks _ _]
          exact List.mem_map.2 ⟨z, hzm, hgz z hz1 hz2⟩
      rw [e] at hR' ⊢
      exact ((respects_cls K).rewrite _ _ trivial hR hR' (Or.inr (Or.inr ⟨c, rfl⟩))).symm
    have hoc : Mark.over b ≠ Mark.over c := fun e => h1 e.symm
    have hou : Mark.over b ≠ Mark.under c := over_ne_under b c
    have huc : Mark.under b ≠ Mark.over c := (over_ne_under c b).symm
    have huu : Mark.under b ≠ Mark.under c := fun e => hc (Sum.inr.inj (Sum.inl.inj e)).symm
    rw [← key _ hoc hou (over_mem_marks hd.1 hb), ← key _ hoc hou (over_mem_marks hd.1 hb),
      ← key _ huc huu (under_mem_marks hd.1 hb), ← key _ huc huu (under_mem_marks hd.1 hb),
      ← evalTerms_fourTTerms (K := K)]
    exact (respects_cls K).fourT _ c b trivial hD (hlt c rfl) hb hc

/-! ### Sums over the strands and closed components of a part -/

/-- Replace the word of the edge `s` by `W`. -/
def setWord (s : Strand) (W : List Mark) (C : Diagram Unit) : Diagram Unit :=
  C.setStrands (C.strands.map fun t => if t = s then (t.1, W, t.2.2) else t)

/-- With `m` removed and a mark `z` of the edge `s`, moving `m` next to `z` changes the word
of `s` alone. -/
theorem bindMarks_reF_eq_setWord {C : Diagram Unit} {m : Mark}
    (hm : m ∉ C.marks) {s : Strand} (hs : s ∈ C.strands) {z : Mark} (hz : z ∈ s.2.1)
    (hC : C.marks.count z ≤ 1) (b : Bool) :
    C.bindMarks (reF m z b) = setWord s (s.2.1.flatMap (reF m z b)) C := by
  have hnm : ∀ w ∈ C.words, m ∉ w := fun w hw h => hm (List.mem_flatten.2 ⟨w, hw, h⟩)
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hs
  unfold Diagram.marks Diagram.words at hC
  rw [e] at hC
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    List.count_append] at hC
  have hpos := List.count_pos_iff.2 hz
  have hS : ∀ t ∈ C.strands, t ≠ s → z ∉ t.2.1 := fun t ht hne hzt => by
    rw [e] at ht
    rcases List.mem_append.1 ht with ht | ht
    · have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨t.2.1, List.mem_map_of_mem ht, hzt⟩ :
        z ∈ (l₁.map fun s : Strand => s.2.1).flatten)
      omega
    · rcases List.mem_cons.1 ht with ht | ht
      · exact hne ht
      · have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨t.2.1, List.mem_map_of_mem ht, hzt⟩ :
          z ∈ (l₂.map fun s : Strand => s.2.1).flatten)
        omega
  have hL : ∀ w ∈ C.loops, z ∉ w := fun w hw hzw => by
    have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨w, hw, hzw⟩ : z ∈ C.loops.flatten)
    omega
  have e1 : C.strands.map (fun t : Strand => (t.1, t.2.1.flatMap (reF m z b), t.2.2)) =
      C.strands.map fun t => if t = s then (t.1, s.2.1.flatMap (reF m z b), t.2.2) else t :=
    List.map_congr_left fun t ht => by
      by_cases e : t = s
      · rw [if_pos e, e]
      · rw [if_neg e, flatMap_reF_of_not_mem b
          (hnm _ (List.mem_append_left _ (List.mem_map_of_mem ht))) (hS t ht e)]
  have e2 : C.loops.map (fun w => w.flatMap (reF m z b)) = C.loops :=
    (List.map_congr_left fun w hw => flatMap_reF_of_not_mem b
      (hnm _ (List.mem_append_right _ hw)) (hL w hw)).trans (List.map_id' _)
  unfold Diagram.bindMarks setWord
  rw [e1, e2]
  rfl

/-- The differences along the marks of one edge add up to the difference of the values with
`m` at its two ends. -/
theorem sum_strand {C : Diagram Unit} (hs : C.starts.Nodup) (ht : C.stops.Nodup)
    {m : Mark} (hm : m ∉ C.marks) {s : Strand} (hsm : s ∈ C.strands)
    (hC : ∀ z ∈ s.2.1, C.marks.count z ≤ 1) (φ : Diagram Unit → M) :
    (s.2.1.map fun z => φ (C.bindMarks (reF m z true)) - φ (C.bindMarks (reF m z false))).sum =
      φ (prependAt s.1 m C) - φ (appendAt s.2.2 m C) := by
  have hw : s.2.1.Nodup := List.nodup_iff_count_le_one.2 fun z => by
    by_cases hz : z ∈ s.2.1
    · exact ((List.sublist_flatten_of_mem (List.mem_append_left _
        (List.mem_map_of_mem (f := fun t : Strand => t.2.1) hsm))).count_le z).trans (hC z hz)
    · rw [List.count_eq_zero.2 hz]
      exact Nat.zero_le 1
  rw [List.map_congr_left fun z hz => by
      rw [bindMarks_reF_eq_setWord hm hsm hz (hC z hz),
        bindMarks_reF_eq_setWord hm hsm hz (hC z hz)],
    sum_word_telescope s.2.1 hw
      (fun h => hm (List.mem_flatten.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem hsm), h⟩))
      fun W => φ (setWord s W C)]
  congr 2
  · unfold setWord prependAt
    congr 1
    refine List.map_congr_left fun t htm => ?_
    by_cases e : t = s
    · rw [if_pos e, e, if_pos rfl]
    · rw [if_neg e, if_neg fun e' => e (List.inj_on_of_nodup_map hs htm hsm e')]
  · unfold setWord appendAt
    congr 1
    refine List.map_congr_left fun t htm => ?_
    by_cases e : t = s
    · rw [if_pos e, e, if_pos rfl]
    · rw [if_neg e, if_neg fun e' => e (List.inj_on_of_nodup_map ht htm hsm e')]

/-- The differences along the marks of one closed component cancel, for values that do not
see the starting point of a closed component. -/
theorem sum_loop {C : Diagram Unit} {m : Mark} (hm : m ∉ C.marks) {k : ℕ}
    {w : List Mark} (hk : C.loops[k]? = some w) (hC : ∀ z ∈ w, C.marks.count z ≤ 1)
    (φ : Diagram Unit → M) (hφ : ∀ X Y, X.strands = C.strands → Relisted X Y → φ X = φ Y) :
    (w.map fun z => φ (C.bindMarks (reF m z true)) - φ (C.bindMarks (reF m z false))).sum = 0 := by
  obtain ⟨hkl, hkw⟩ := List.getElem?_eq_some_iff.1 hk
  have hwm : w ∈ C.loops := List.mem_of_getElem? hk
  have hnm : ∀ u ∈ C.words, m ∉ u := fun u hu h => hm (List.mem_flatten.2 ⟨u, hu, h⟩)
  have hw : w.Nodup := List.nodup_iff_count_le_one.2 fun z => by
    by_cases hz : z ∈ w
    · exact ((List.sublist_flatten_of_mem (List.mem_append_right _ hwm)).count_le z).trans (hC z hz)
    · rw [List.count_eq_zero.2 hz]
      exact Nat.zero_le 1
  have key : ∀ z ∈ w, ∀ b, C.bindMarks (reF m z b) =
      C.setLoops (C.loops.set k (w.flatMap (reF m z b))) := by
    intro z hz b
    have hsplit : C.loops = C.loops.take k ++ w :: C.loops.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k C.loops, List.drop_eq_getElem_cons hkl, hkw]
    have hc := hC z hz
    unfold Diagram.marks Diagram.words at hc
    rw [hsplit] at hc
    simp only [List.flatten_append, List.flatten_cons, List.count_append] at hc
    have hpos := List.count_pos_iff.2 hz
    have e1 : C.strands.map (fun t : Strand => (t.1, t.2.1.flatMap (reF m z b), t.2.2)) =
        C.strands :=
      (List.map_congr_left fun t ht => by
        rw [flatMap_reF_of_not_mem b (hnm _ (List.mem_append_left _ (List.mem_map_of_mem ht)))
          fun h => by
            have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨t.2.1, List.mem_map_of_mem ht, h⟩ :
              z ∈ (C.strands.map fun s : Strand => s.2.1).flatten)
            omega]).trans (List.map_id' _)
    have e2 : C.loops.map (fun u => u.flatMap (reF m z b)) =
        C.loops.set k (w.flatMap (reF m z b)) := by
      have hfix : ∀ u, (u ∈ C.loops.take k ∨ u ∈ C.loops.drop (k + 1)) →
          u.flatMap (reF m z b) = u := by
        intro u hu
        have hum : u ∈ C.loops := hu.elim List.mem_of_mem_take List.mem_of_mem_drop
        refine flatMap_reF_of_not_mem b (hnm _ (List.mem_append_right _ hum)) fun h => ?_
        rcases hu with hu | hu
        · have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨u, hu, h⟩ :
            z ∈ (C.loops.take k).flatten)
          omega
        · have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨u, hu, h⟩ :
            z ∈ (C.loops.drop (k + 1)).flatten)
          omega
      rw [List.set_eq_take_append_cons_drop, if_pos hkl]
      conv_lhs => rw [hsplit]
      rw [List.map_append, List.map_cons,
        List.map_congr_left fun u hu => hfix u (Or.inl hu),
        List.map_congr_left fun u hu => hfix u (Or.inr hu), List.map_id', List.map_id']
    unfold Diagram.bindMarks
    rw [e1, e2]
    rfl
  rw [List.map_congr_left fun z hz => by rw [key z hz, key z hz],
    sum_word_telescope w hw (hnm _ (List.mem_append_right _ hwm))
      fun W => φ (C.setLoops (C.loops.set k W)), sub_eq_zero]
  refine hφ _ _ rfl ((relisted_iff _ _).2 ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, ?_⟩)
  simp only [setLoops, loops_mk, List.map_set]
  rw [Cycle.coe_eq_coe.2 (List.isRotated_append (l := w) (l' := [m]))]
  rfl

/-- The value with `m` at the boundary end `e` of a part with the edges `L`: `m` put first on
the edge of the part that starts at `e`, or last, with the sign `-`, on the one that stops
there. -/
def atEnd (φ : Diagram Unit → M) (L : List Strand) (m : Mark) (C : Diagram Unit) (e : End) : M :=
  if e ∈ L.map (fun s => s.1) then φ (prependAt e m C) else -φ (appendAt e m C)

/-- A part of a diagram: when the differences along the two ends of each of its chords vanish
and so do the sums at its vertices, the values at its boundary ends add up to zero. -/
theorem sum_boundary {C : Diagram Unit} (hs : C.starts.Nodup) (ht : C.stops.Nodup)
    {m : Mark} (hm : m ∉ C.marks) (φ : Diagram Unit → M)
    (hφ : ∀ X Y, X.strands = C.strands → Relisted X Y → φ X = φ Y) (L : List Strand)
    (hL : ∀ s ∈ L, s ∈ C.strands)
    (Λ : List (List Mark)) (hΛ : ∀ w ∈ Λ, w ∈ C.loops)
    (hC : ∀ z ∈ (L.map fun s => s.2.1).flatten ++ Λ.flatten, C.marks.count z ≤ 1)
    (hnd : (endsOf L).Nodup) (B : List ℕ)
    (hB : ((L.map fun s => s.2.1).flatten ++ Λ.flatten).Perm
      (B.flatMap fun b => [Mark.over b, Mark.under b]))
    (hpair : ∀ b ∈ B,
      (φ (C.bindMarks (reF m (Mark.over b) true)) - φ (C.bindMarks (reF m (Mark.over b) false))) +
        (φ (C.bindMarks (reF m (Mark.under b) true)) -
          φ (C.bindMarks (reF m (Mark.under b) false))) = 0)
    {V : List ℕ} {bd : List End} (hE : (endsOf L).Perm
      ((V.flatMap fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) ++ bd))
    (hV : ∀ v ∈ V, atEnd φ L m C (End.leg v 0) +
      (atEnd φ L m C (End.leg v 1) + atEnd φ L m C (End.leg v 2)) = 0) :
    (bd.map (atEnd φ L m C)).sum = 0 := by
  let δ : Mark → M := fun z =>
    φ (C.bindMarks (reF m z true)) - φ (C.bindMarks (reF m z false))
  have h0 : (((L.map fun s => s.2.1).flatten ++ Λ.flatten).map δ).sum = 0 := by
    rw [(hB.map δ).sum_eq]
    clear hB
    induction B with
    | nil => rfl
    | cons b B ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append,
        ih fun b' hb' => hpair b' (List.mem_cons_of_mem _ hb'), add_zero]
      simpa [δ] using hpair b List.mem_cons_self
  have hΛ0 : (Λ.flatten.map δ).sum = 0 := by
    replace hC := fun z hz => hC z (List.mem_append_right _ hz)
    clear hB h0
    induction Λ with
    | nil => rfl
    | cons w Λ ih =>
      obtain ⟨k, hk⟩ := List.getElem?_of_mem (hΛ w List.mem_cons_self)
      rw [List.flatten_cons, List.map_append, List.sum_append,
        ih (fun w' hw' => hΛ w' (List.mem_cons_of_mem _ hw'))
          fun z hz => hC z (List.mem_flatten.2 (by
            obtain ⟨u, hu, hzu⟩ := List.mem_flatten.1 hz
            exact ⟨u, List.mem_cons_of_mem _ hu, hzu⟩)), add_zero]
      exact sum_loop hm hk (fun z hz => hC z (by rw [List.flatten_cons]; exact List.mem_append_left _ hz))
        φ hφ
  rw [List.map_append, List.sum_append, hΛ0, add_zero] at h0
  have key : ∀ L' : List Strand, (∀ s ∈ L', s ∈ L) →
      ((L'.map fun s => s.2.1).flatten.map δ).sum = ((endsOf L').map (atEnd φ L m C)).sum := by
    intro L'
    induction L' with
    | nil => intro _; rfl
    | cons s L' ih =>
      intro hsub
      have hsL := hsub s List.mem_cons_self
      have h1 : atEnd φ L m C s.1 = φ (prependAt s.1 m C) :=
        if_pos (List.mem_map.2 ⟨s, hsL, rfl⟩)
      have h2 : atEnd φ L m C s.2.2 = -φ (appendAt s.2.2 m C) := by
        refine if_neg fun h => ?_
        obtain ⟨t, htL, hte⟩ := List.mem_map.1 h
        have hc := List.nodup_iff_count_le_one.1 hnd s.2.2
        rw [count_endsOf] at hc
        have a1 : 0 < (L.map fun u : Strand => u.1).count s.2.2 :=
          List.count_pos_iff.2 (List.mem_map.2 ⟨t, htL, hte⟩)
        have a2 : 0 < (L.map fun u : Strand => u.2.2).count s.2.2 :=
          List.count_pos_iff.2 (List.mem_map.2 ⟨s, hsL, rfl⟩)
        omega
      rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        ih fun t ht' => hsub t (List.mem_cons_of_mem _ ht'),
        sum_strand hs ht hm (hL s hsL) (fun z hz => hC z (List.mem_append_left _
          (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hsL, hz⟩))) φ,
        endsOf_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h1, h2]
      abel
  rw [key L fun _ h => h, (hE.map _).sum_eq, List.map_append, List.sum_append] at h0
  have hV0 : ((V.flatMap fun v => [End.leg v 0, End.leg v 1, End.leg v 2]).map
      (atEnd φ L m C)).sum = 0 := by
    clear hE h0
    induction V with
    | nil => rfl
    | cons v V ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append,
        ih fun v' hv' => hV v' (List.mem_cons_of_mem _ hv'), add_zero]
      simpa using hV v List.mem_cons_self
  rwa [hV0, zero_add] at h0

/-! ### A vertex after a closing step -/

/-- A closing step commutes with putting a mark next to an end that stays. -/
theorem Closing.finish_insertAt {σ : Type} {P : Closing} {C : Diagram σ} (hC : P.Ready C) {ε : End}
    (hε : P.Stays ε C) (h1 : ε ∈ C.starts → ε ∉ C.stops) (m : Mark) :
    P.finish (Diagram.insertAt ε m C) = Diagram.insertAt (P.ren ε) m (P.finish C) := by
  have hst : (P.finish C).starts = ((P.fused.foldr Diagram.fuse C).starts).map P.ren :=
    starts_mapEnds _ _
  have hsp : (P.finish C).stops = ((P.fused.foldr Diagram.fuse C).stops).map P.ren :=
    stops_mapEnds _ _
  have hmem := mem_foldr_fuse hC.2.2.1 hC.1 hC.2.1 hC.2.2.2
  by_cases hs : ε ∈ C.starts
  · rw [insertAt_eq_prependAt (h1 hs), finish_prependAt hC hε, insertAt_eq_prependAt]
    rw [hsp]
    intro h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
    obtain ⟨hx', hxf⟩ := (hmem x).2.1 hx
    exact h1 hs (hε.2 x (List.mem_append_right _ hx') hxf hxe ▸ hx')
  · rw [insertAt_eq_appendAt hs, finish_appendAt hC hε, insertAt_eq_appendAt]
    rw [hst]
    intro h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
    obtain ⟨hx', hxf⟩ := (hmem x).1.1 hx
    exact hs (hε.2 x (List.mem_append_left _ hx') hxf hxe ▸ hx')

/-- VI at a vertex of a diagram obtained by a closing step, read before the step, for a value
`φ` that vanishes on it. -/
theorem Closing.sum_vertex [Module K M] (φ : Diagram Unit → M) {P : Closing} {C Q : Diagram Unit}
    (hC : P.Ready C) {m : Mark} (hQC : Q.bindMarks (rmF m) = P.finish C) {v : ℕ}
    (e : Leg → End) (he : ∀ l, P.ren (e l) = End.leg v l) (hst : ∀ l, P.Stays (e l) C)
    (h1 : ∀ l, e l ∈ C.starts → e l ∉ C.stops)
    (hvi : ∑ l : Leg, (((if Q.isOut (End.leg v l) then 1 else -1 : ℤ) : K)) •
      φ (Diagram.insertAt (End.leg v l) m (Q.bindMarks (rmF m))) = 0) :
    ∑ l : Leg, (((if C.isOut (e l) then 1 else -1 : ℤ) : K)) •
      φ (P.finish (Diagram.insertAt (e l) m C)) = 0 := by
  refine Eq.trans ?_ hvi
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : Q.isOut (End.leg v l) = (Q.bindMarks (rmF m)).isOut (End.leg v l) := by
    rw [bindMarks_eq_reword, isOut_reword]
  rw [e1, hQC, finish_insertAt hC (hst l) (h1 l), he, ← he l, isOut_finish hC (hst l)]

end WFoamB.ChordRel
