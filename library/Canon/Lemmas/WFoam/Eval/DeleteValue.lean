import Canon.Lemmas.WFoam.Eval.SwitchValue

/-!
# The value commutes with the deletion of long strands

The deletion of a long strand of a frame kills what stands in its slots, so the crossings with a
passage on the strand may carry the series `1`; then it removes a strand without boxes.

## Main results

* `WFoamB.ArrowSpace.value_delete`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- A mark that is no wen has a chord; the wens of a word are what the chords of the word
leave. -/
theorem restrict_filterMap_chord (f : ℕ → ℕ) (w : List Mark) :
    ∀ x ∈ Mark.restrict (w.filterMap Mark.chord) f w, x = Mark.wen := by
  intro x hx
  unfold Mark.restrict at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_filter] at hy
  rcases ArrowFlow.mark_cases y with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · exact absurd rfl (of_decide_eq_true hy.2 c (List.mem_filterMap.2 ⟨_, hy.1, rfl⟩))
  · exact absurd rfl (of_decide_eq_true hy.2 c (List.mem_filterMap.2 ⟨_, hy.1, rfl⟩))
  · rfl

/-- Removing chords leaves a valid diagram. -/
theorem Valid.valid_removeChords {d : Diagram σ} (hd : d.Valid) (cs : List ℕ) :
    (removeChords cs d).Valid := by
  refine ⟨?_, hasChords_removeChords (w := []) hd.2 fun x hx => absurd hx List.not_mem_nil⟩
  have h := hd.1
  rw [strandEnds_removeChords]
  refine h.trans (List.Perm.of_eq ?_)
  unfold skeletonEnds
  rw [vertices_removeChords, caps_removeChords]
  rfl

/-- The strand at an end can be erased before its chords are removed. -/
theorem Valid.removeChords_erase {d : Diagram σ} (hd : d.Valid) {ε : End} {s : Strand}
    (hs : d.strandAt ε = some s) :
    ∃ f : ℕ → ℕ, (removeChords (s.2.1.filterMap Mark.chord) d).strandAt ε =
        some (s.1, Mark.restrict (s.2.1.filterMap Mark.chord) f s.2.1, s.2.2) ∧
      removeChords (s.2.1.filterMap Mark.chord) (d.setStrands (d.strands.erase s)) =
        (removeChords (s.2.1.filterMap Mark.chord) d).setStrands
          ((removeChords (s.2.1.filterMap Mark.chord) d).strands.erase
            (s.1, Mark.restrict (s.2.1.filterMap Mark.chord) f s.2.1, s.2.2)) := by
  set cs := s.2.1.filterMap Mark.chord with hcs
  set U := (List.range d.chords.length).filter fun c => !decide (c ∉ cs)
  set cs' := (d.chords.zipIdx.filter fun a => decide (a.2 ∉ U)).map Prod.fst
  have h1 : removeChords cs d = d.reword (Mark.restrict cs (shiftDown U)) cs' :=
    hd.removeChords_eq_restrict cs
  refine ⟨shiftDown U, by rw [h1, strandAt_reword, hs]; rfl, ?_⟩
  rw [h1, ← erase_strandAt_reword _ _ hs]
  set X := d.setStrands (d.strands.erase s)
  have hp : d.marks.Perm (s.2.1 ++ X.marks) :=
    marksOf_perm (List.perm_cons_erase (ArrowFlow.strandAt_some hs).1) d.loops
  have hm : ((X.setStrands (X.strands.map fun t =>
      (t.1, t.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), t.2.2))).setLoops
      (X.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).marks =
      X.marks.filter (Mark.survives cs) := by
    simp [marks, words, setStrands, setLoops, strands, loops, mk, List.filter_flatten,
      Function.comp_def]
    rfl
  have hun : ((List.range X.chords.length).filter fun c =>
      decide (Mark.over c ∉ X.marks.filter (Mark.survives cs) ∧
        Mark.under c ∉ X.marks.filter (Mark.survives cs))) = U := by
    refine List.filter_congr fun c hc => ?_
    have hin : Mark.over c ∈ d.marks :=
      (List.mem_filter.1 (hd.2.mem_iff.2 (mem_flatMap_over.2 hc))).1
    by_cases h : c ∈ cs
    · simp [h]
    · have : Mark.over c ∈ X.marks := (List.mem_append.1 (hp.mem_iff.1 hin)).resolve_left
        fun h' => h (List.mem_filterMap.2 ⟨_, h', rfl⟩)
      simp [h, this]
  unfold Diagram.removeChords Diagram.compact
  simp only [hm]
  rw [show ((X.setStrands (X.strands.map fun t =>
      (t.1, t.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), t.2.2))).setLoops
      (X.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).chords =
      X.chords from rfl, hun]
  unfold Diagram.reword mapMarks setChords setStrands setLoops Mark.restrict
  simp only [mk, strands, loops, ends, vertices, caps, chords, List.map_map]
  rfl

/-- The frame of a diagram without an edge. -/
theorem frameWith_erase {n : ℕ} (ψ : Site → List (Fin n)) {d : Diagram σ} {ε : End} {s : Strand}
    (hs : d.strandAt ε = some s) :
    (d.setStrands (d.strands.erase s)).frameWith ψ = (d.frameWith ψ).setStrands
      ((d.frameWith ψ).strands.erase (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2)) := by
  have e : ((d.strands.erase s).map fun t : Strand =>
      (t.1, (strandSites t).flatMap (siteWord ψ), t.2.2)) =
      (d.strands.map fun t : Strand =>
        (t.1, (strandSites t).flatMap (siteWord ψ), t.2.2)).erase
          (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2) :=
    map_erase_of_find? (fun t : Strand => (t.1, (strandSites t).flatMap (siteWord ψ), t.2.2))
      (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) d.strands s hs
  unfold frameWith setStrands
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk]
  rw [e]

/-- Renaming tangle ends commutes with taking the frame. -/
theorem frameWith_mapEnds_setEnds {n : ℕ} {ψ : Site → List (Fin n)}
    (hψ : ∀ i, ψ (Sum.inr (End.tangle i)) = []) (g : ℕ → ℕ) (k : ℕ) (d : Diagram σ) :
    ((d.mapEnds (End.map g id id)).setEnds k).frameWith ψ =
      ((d.frameWith ψ).mapEnds (End.map g id id)).setEnds k := by
  have he : ∀ e, siteWord ψ (Sum.inr (End.map g id id e)) = siteWord ψ (Sum.inr e) := by
    rintro (i | ⟨v, l⟩ | c)
    · change siteWord ψ (Sum.inr (End.tangle (g i))) = siteWord ψ (Sum.inr (End.tangle i))
      simp [siteWord, hψ]
    · rfl
    · rfl
  unfold frameWith mapEnds setStrands setEnds
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map]
  refine congrArg (fun a => Diagram.mk _ _ _ a _ _) (List.map_congr_left fun s _ => ?_)
  simp [strandSites, he]

/-- Renaming tangle ends keeps the directions of the other ends. -/
theorem isOut_mapEnds_setEnds (g : ℕ → ℕ) (k : ℕ) (d : Diagram σ) {e : End}
    (he : ∀ i, e ≠ End.tangle i) :
    ((d.mapEnds (End.map g id id)).setEnds k).isOut e = d.isOut e := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
  change e ∈ (d.mapEnds (End.map g id id)).stops ↔ _
  rw [stops_mapEnds, List.mem_map]
  constructor
  · rintro ⟨(i | ⟨v, l⟩ | c), h, rfl⟩
    · exact absurd rfl (he (g i))
    · exact h
    · exact h
  · intro h
    refine ⟨e, h, ?_⟩
    rcases e with i | ⟨v, l⟩ | c
    · exact absurd rfl (he i)
    · rfl
    · rfl

end Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n m : ℕ}

/-- Forgetting a strand that carries an end of every arrow kills the arrow. -/
theorem cable_placeHom_arrow {f : Fin m → Fin n} {h : Fin 2 → Fin n} (hh : Function.Injective h)
    {j : Fin 2} (hj : ∀ a, f a ≠ h j) :
    cable K f (placeHom K h hh (of K (StrandDiagram.arrow 0 1))) = 0 := by
  rw [placeHom_of, cable_of f _ rfl]
  refine Finset.sum_eq_zero fun L hL => ?_
  have ha : (StrandDiagram.arrow 0 1 : StrandDiagram 2).1 = ![[Sum.inl 0], [Sum.inr 0]] := by
    decide
  obtain ⟨z, hz⟩ : ∃ z, z ∈ (StrandDiagram.arrow 0 1 : StrandDiagram 2).1 j := by
    rw [ha]
    fin_cases j <;> simp
  have hmem : z ∈ ((StrandDiagram.arrow 0 1 : StrandDiagram 2).reword (collect h)).1 (h j) := by
    rw [StrandDiagram.reword_val (isRewiring_collect h)]
    exact List.mem_flatMap.2 ⟨j, mem_collect.2 rfl, hz⟩
  obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 ((Finset.mem_filter.1 hL).2 _ _ hmem)
  exact absurd ha (hj a)

variable [CharZero K]

/-- Forgetting a strand of a crossing leaves `1`. -/
theorem cableSeries_placeSeries_crossingSeries {f : Fin m → Fin n} {h : Fin 2 → Fin n}
    (hh : Function.Injective h) {j : Fin 2} (hj : ∀ a, f a ≠ h j) (s : Bool) :
    cableSeries K f (placeSeries K h hh (crossingSeries K s)) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_cableSeries, component_placeSeries, component_crossingSeries,
    GradedCompletion.component_one]
  have hp : ∀ i : ℕ, of K ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ i) =
      of K (StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ i := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_zero, of, ← MonoidAlgebra.one_def, map_one]
    | succ i ih => rw [pow_succ, pow_succ, of_mul, ih]
  rw [map_smul, map_smul, hp, map_pow, map_pow, cable_placeHom_arrow hh hj]
  rcases d with _ | d <;> simp

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra StrandDiagram

variable (K : Type*) [Field K] (o : Bool) {n m : ℕ}

/-- Deleting a long strand of a frame gives a frame. -/
theorem isFrame_delete {F : Diagram Unit} (hF : F.IsFrame n) {ε : End} {i₀ j₀ : ℕ}
    {w : List Mark} (hs : F.strandAt ε = some (End.tangle i₀, w, End.tangle j₀))
    {f : Fin m → Fin n} (hrange : ∀ i : Fin n, (∃ j, f j = i) ↔ Mark.over i.1 ∉ w) :
    ((((F.setStrands (F.strands.erase (End.tangle i₀, w, End.tangle j₀))).reword
      (fun u => u.flatMap (slotWord fun i => (collect f i).map fun j => Mark.over j.1))
      (List.replicate m ())).mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2)).IsFrame m := by
  set g : Fin n → List Mark := fun i => (collect f i).map fun j => Mark.over j.1
  set s₀ : Strand := (End.tangle i₀, w, End.tangle j₀)
  have hv := valid_fillIn hF (1 : StrandDiagram n)
  have hs' : ((1 : StrandDiagram n).fillIn F).strandAt ε =
      some (End.tangle i₀, w.flatMap (slots (1 : StrandDiagram n)), End.tangle j₀) := by
    rw [fillIn, strandAt_reword, hs]
    rfl
  have hlen : (w.flatMap (slots (1 : StrandDiagram n))).length =
      wenCount (w.flatMap (slots (1 : StrandDiagram n))) := by
    rw [wenCount, eq_comm, List.count_eq_length]
    intro z hz
    obtain ⟨q, -, hzq⟩ := List.mem_flatMap.1 hz
    rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · change z ∈ (if h : i < n then _ else []) at hzq
      split_ifs at hzq <;> exact absurd hzq List.not_mem_nil
    · simp [slots, slotWord] at hzq
    · exact (List.mem_singleton.1 hzq).symm
  refine ⟨?_, by simp [setEnds, mapEnds, setStrands], ?_⟩
  · have h := (hv.delete ε).1
    rw [delete_of_wens hv hs' hlen, fillIn, ← erase_strandAt_reword _ _ hs] at h
    have hends : ∀ (X : Diagram Unit) (φ : List Mark → List Mark) (cs : List Unit),
        (((X.reword φ cs).mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2)).strandEnds =
          (X.strands.flatMap fun t => [ArrowFlow.cSh i₀ j₀ t.1, ArrowFlow.cSh i₀ j₀ t.2.2]) := by
      intro X φ cs
      simp [strandEnds, setEnds, mapEnds, setStrands, List.flatMap_map]
    have hsk : ∀ (X : Diagram Unit) (φ : List Mark → List Mark) (cs : List Unit),
        (((X.reword φ cs).mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2)).skeletonEnds =
          ((X.mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (F.ends - 2)).skeletonEnds :=
      fun _ _ _ => rfl
    have hF' : ∀ (φ : List Mark → List Mark) (cs : List Unit), (F.reword φ cs).ends = F.ends :=
      fun _ _ => rfl
    rw [hF', hends, hsk] at h
    unfold HasSkeleton
    rw [hends, hsk]
    exact h
  · change ((((F.setStrands (F.strands.erase s₀)).reword (fun u => u.flatMap (slotWord g))
      (List.replicate m ())).mapEnds (ArrowFlow.cSh i₀ j₀)).marks.filter
        fun x => x ≠ Mark.wen).Perm _
    rw [marks_mapEnds', marks_reword']
    have hp : F.marks.Perm (w ++ (F.setStrands (F.strands.erase s₀)).marks) :=
      marksOf_perm (List.perm_cons_erase (ArrowFlow.strandAt_some hs).1) F.loops
    have h2 := ((hp.flatMap_right (slotWord g)).filter fun x => x ≠ Mark.wen).symm.trans
      (hF.filter_flatMap_perm g fun i x hx => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        exact fun h => by cases h)
    have h3 : ((w.flatMap (slotWord g)).filter fun x => x ≠ Mark.wen) = [] := by
      refine List.filter_eq_nil_iff.2 fun z hz => ?_
      obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hz
      rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · change z ∈ (if h : i < n then g ⟨i, h⟩ else []) at hzq
        split_ifs at hzq with hi
        · obtain ⟨a, ha, -⟩ := List.mem_map.1 hzq
          exact absurd hq ((hrange ⟨i, hi⟩).1 ⟨a, mem_collect.1 ha⟩)
        · simp at hzq
      · exact absurd hzq List.not_mem_nil
      · simp [List.mem_singleton.1 hzq]
    rw [List.flatMap_append, List.filter_append, h3, List.nil_append] at h2
    refine h2.trans ?_
    rw [← List.map_flatMap, ← List.map_coe_finRange_eq_range, List.map_map]
    exact (isRewiring_collect f).map _

/-- The deletion at an end where no long strand starts or stops changes nothing. -/
theorem aux_delete_fill_of_not_long {F : Diagram Unit} (hF : F.IsFrame n) {ε : End}
    (hs : ∀ i w j, F.strandAt ε ≠ some (End.tangle i, w, End.tangle j)) (x : ArrowAlgebra K n) :
    aux K o (Sum.inl (Sum.inr (Sum.inr ε))) (fill K o F x) = fill K o F x := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, fill_of K o hF, aux_of K o _ (valid_fillIn hF D)]
    have e : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr ε))) (D.fillIn F) = [(1, D.fillIn F)] := by
      change ArrowOp.delete ε _ = _
      unfold ArrowOp.delete
      rw [fillIn, strandAt_reword]
      rcases h : F.strandAt ε with _ | ⟨(i | x), u, (j | y)⟩
      · rfl
      · exact absurd h (hs i u j)
      · rfl
      · rfl
      · rfl
    simp [e]

/-- Deleting a strand without boxes. -/
theorem value_delete_of_wens (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) {ε : End}
    {i₀ j₀ : ℕ} {w : List Mark} (hs : d.strandAt ε = some (End.tangle i₀, w, End.tangle j₀))
    (hw : ∀ x ∈ w, x = Mark.wen) {d' : Diagram Bool} (hd' : d'.Valid)
    (he : d' = ((d.setStrands (d.strands.erase (End.tangle i₀, w, End.tangle j₀))).mapEnds
      (ArrowFlow.cSh i₀ j₀)).setEnds (d.ends - 2)) :
    value K o X d' = fun k => aux K o (Sum.inl (Sum.inr (Sum.inr ε))) (value K o X d k) := by
  classical
  have hout : ∀ e, (∀ i, e ≠ End.tangle i) → d'.isOut e = d.isOut e := by
    intro e hne
    subst he
    refine (isOut_mapEnds_setEnds _ _ _ hne).trans ?_
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      exact List.mem_map_of_mem (List.mem_of_mem_erase ht)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      refine List.mem_map_of_mem ((List.mem_erase_of_ne ?_).2 ht)
      rintro rfl
      exact hne _ rfl
  rw [value_eq_boxEval_slotAt K o X hd' (d := d) (by subst he; rfl) (by subst he; rfl)
    (by subst he; rfl) (Y₂ := X.two d) (Y₁ := X.one d)]
  rotate_left
  · intro c h h'
    subst he
    rfl
  · intro v h h'
    subst he
    change X.vertex v _ (!Diagram.isOut _ (End.leg v 1)) (!Diagram.isOut _ (End.leg v 2)) = _
    rw [hout (End.leg v 1) (fun i h => by cases h), hout (End.leg v 2) (fun i h => by cases h)]
    rfl
  · intro k h h'
    exact congrArg X.cap (hout _ fun i h => by cases h)
  funext k
  set e := Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))
  set ψ : Site → List (Fin _) := fun x => (d.slotAt x).map e
  have hF := (hd.isLabelling_slotAt.map e).isFrame
  have hFs : (d.frameWith ψ).strandAt ε =
      some (End.tangle i₀, (strandSites (End.tangle i₀, w, End.tangle j₀)).flatMap (siteWord ψ),
        End.tangle j₀) := by
    rw [strandAt_frameWith, hs]
    rfl
  have hrange : ∀ i : Fin (Fintype.card
      (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))),
      (∃ j, (fun a => a) j = i) ↔ Mark.over i.1 ∉
        (strandSites (End.tangle i₀, w, End.tangle j₀)).flatMap (siteWord ψ) := by
    intro i
    refine iff_of_true ⟨i, rfl⟩ fun h => ?_
    obtain ⟨x, hx, hi⟩ := List.mem_flatMap.1 h
    simp only [strandSites, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | ⟨q, hq, rfl⟩ | rfl
    · simp [siteWord, ψ, slotAt] at hi
    · rw [hw q hq] at hi
      simp only [siteWord, if_true, List.mem_singleton] at hi
      cases hi
    · simp [siteWord, ψ, slotAt] at hi
  unfold value boxEval fillSeries
  rw [aux_delete_fill K o hF hFs (f := fun a => a) Function.injective_id hrange
    (isFrame_delete hF hFs hrange), cable_id]
  congr 2
  change d'.frameWith ψ = _
  rw [he, ArrowFlow.cSh, frameWith_mapEnds_setEnds (fun i => rfl), frameWith_erase ψ hs]
  refine congrArg (fun A => Diagram.setEnds (Diagram.mapEnds _ A) _) ?_
  set A := (d.frameWith ψ).setStrands ((d.frameWith ψ).strands.erase _)
  let g : Fin (Fintype.card (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))) →
      List Mark := fun i => (collect (fun a => a) i).map fun j => Mark.over j.1
  have hA : ∀ u ∈ A.words, u.flatMap (slotWord g) = u := by
    intro u hu
    conv_rhs => rw [← List.flatMap_singleton' u]
    refine List.flatMap_congr fun q hq => ?_
    have hqF : q ∈ (d.frameWith ψ).marks := by
      have hp : (d.frameWith ψ).marks.Perm (_ ++ A.marks) :=
        marksOf_perm (List.perm_cons_erase (ArrowFlow.strandAt_some hFs).1) _
      exact hp.mem_iff.2 (List.mem_append_right _ (List.mem_flatten.2 ⟨u, hu, hq⟩))
    by_cases hqw : q = Mark.wen
    · subst hqw
      rfl
    · obtain ⟨i, rfl⟩ := hF.eq_over hqF hqw
      change (if h : i.1 < _ then _ else []) = _
      rw [dif_pos i.2]
      change (collect (fun a => a) i).map _ = _
      rw [collect_apply (fun a b h => h) i]
      rfl
  unfold Diagram.reword
  change A = _
  have hS : A.strands.map (fun t : Strand => (t.1, t.2.1.flatMap (slotWord g), t.2.2)) =
      A.strands := by
    conv_rhs => rw [← List.map_id A.strands]
    exact List.map_congr_left fun t ht => by
      rw [hA _ (List.mem_append_left _ (List.mem_map_of_mem ht))]
      rfl
  have hL : A.loops.map (fun u => u.flatMap (slotWord g)) = A.loops := by
    conv_rhs => rw [← List.map_id A.loops]
    exact List.map_congr_left fun u hu => hA _ (List.mem_append_right _ hu)
  simp only [g] at hS hL
  simp only [hS, hL]
  rfl

variable [CharZero K]

/-- **The value commutes with the deletion of long strands.** -/
theorem value_delete (W : ℕ → Series K 2) (C : Series K 1) {d : Diagram Bool} (hd : d.Valid)
    (ε : End) :
    value K o (BoxValues.standard W C) (Diagram.delete ε d) =
      fun k => aux K o (Sum.inl (Sum.inr (Sum.inr ε)))
        (value K o (BoxValues.standard W C) d k) := by
  classical
  set X := BoxValues.standard W C
  set e := Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))
  set F := d.frameWith fun x => (d.slotAt x).map e
  have hF : F.IsFrame _ := (hd.isLabelling_slotAt.map e).isFrame
  by_cases hl : ∃ i w j, d.strandAt ε = some (End.tangle i, w, End.tangle j)
  swap
  · have e1 : Diagram.delete ε d = d := by
      unfold Diagram.delete
      split
      · rename_i i w j h
        exact absurd ⟨i, w, j, h⟩ hl
      · rfl
      · rfl
      · rfl
    rw [e1]
    funext k
    refine (aux_delete_fill_of_not_long K o hF (fun i w j h => hl ?_) _).symm
    rw [strandAt_frameWith, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, u, b⟩, hs, h⟩ := h
    obtain ⟨rfl, -, rfl⟩ := by simpa using h
    exact ⟨_, _, _, hs⟩
  obtain ⟨i₀, w, j₀, hs⟩ := hl
  set cs := w.filterMap Mark.chord with hcs
  obtain ⟨f₁, hs₁, herase⟩ := hd.removeChords_erase hs
  dsimp only at hs₁ herase
  have hd₁ := hd.valid_removeChords cs
  have hdel : Diagram.delete ε d = (((removeChords cs d).setStrands
      ((removeChords cs d).strands.erase (End.tangle i₀, Mark.restrict cs f₁ w,
        End.tangle j₀))).mapEnds (ArrowFlow.cSh i₀ j₀)).setEnds (d.ends - 2) := by
    have hsm := (ArrowFlow.strandAt_some hs).1
    have hi : i₀ < d.ends :=
      ArrowFlow.tangle_lt_of_mem (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, by simp⟩))
    have hj : j₀ < d.ends :=
      ArrowFlow.tangle_lt_of_mem (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, by simp⟩))
    have hij : i₀ ≠ j₀ := fun h =>
      ends_ne_of_nodup (HasSkeleton.nodup_strandEnds hd.1) hsm (by rw [h])
    unfold Diagram.delete
    rw [hs]
    simp only [if_pos (And.intro hi (And.intro hj hij))]
    rw [← herase]
    rfl
  have hends : (removeChords cs d).ends = d.ends := rfl
  rw [value_delete_of_wens K o X hd₁ hs₁ (restrict_filterMap_chord f₁ w) (hd.delete ε)
    (by rw [hends]; exact hdel)]
  rw [value_removeChords K o X hd cs]
  funext k
  -- both sides factor through the cabling that forgets the slots of the strand
  let w' := (strandSites (End.tangle i₀, w, End.tangle j₀)).flatMap
    (siteWord fun x => (d.slotAt x).map e)
  let T := {i : Fin (Fintype.card (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length)
    (Fin d.caps))) // Mark.over i.1 ∉ w'}
  let f : Fin (Fintype.card T) → Fin (Fintype.card (BoxSlot (Fin d.chords.length ⊕
      Fin d.vertices.length) (Fin d.caps))) := fun a => ((Fintype.equivFin T).symm a).1
  have hf : Function.Injective f := fun a b h =>
    (Fintype.equivFin T).symm.injective (Subtype.ext h)
  have hFs : F.strandAt ε = some (End.tangle i₀, w', End.tangle j₀) := by
    rw [strandAt_frameWith, hs]
    rfl
  have hrange : ∀ i, (∃ a, f a = i) ↔ Mark.over i.1 ∉ w' := fun i =>
    ⟨fun ⟨a, ha⟩ => ha ▸ ((Fintype.equivFin T).symm a).2,
      fun h => ⟨Fintype.equivFin T ⟨i, h⟩, by simp [f]⟩⟩
  unfold value boxEval fillSeries
  rw [aux_delete_fill K o hF hFs hf hrange (isFrame_delete hF hFs hrange),
    aux_delete_fill K o hF hFs hf hrange (isFrame_delete hF hFs hrange),
    ← component_cableSeries, ← component_cableSeries]
  congr 2
  unfold boxProd
  refine (Finset.map_noncommProd _ _ _ (cableSeries K f)).trans
    (Eq.trans ?_ (Finset.map_noncommProd _ _ _ (cableSeries K f)).symm)
  refine Finset.noncommProd_congr rfl (fun a _ => ?_) _
  rcases a with (c | v) | q
  · change cableSeries K f (placeSeries K _ _ (if c.1 ∈ cs then 1 else _)) = _
    by_cases hc : c.1 ∈ cs
    · rw [if_pos hc, map_one, map_one]
      obtain ⟨q, hq, hqc⟩ := List.mem_filterMap.1 hc
      obtain ⟨j, hj⟩ : ∃ j, q = (if j = (0 : Fin 2) then Mark.over c.1 else Mark.under c.1) := by
        rcases ArrowFlow.mark_cases q with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
        · exact ⟨0, by simp [Option.some.inj hqc]⟩
        · exact ⟨1, by simp [Option.some.inj hqc]⟩
        · cases hqc
      refine (cableSeries_placeSeries_crossingSeries
        (h := fun i => e (Sum.inl (Sum.inl c, i))) _ (j := j) (fun a ha => ?_) _).symm
      refine (hrange _).1 ⟨a, ha⟩ ?_
      have h := (over_mem_wordAt_frameWith ε e.injective (Sum.inl (Sum.inl c, j))).2
        (by simp only [sitesAt, hs, Option.elim_some, siteOf, strandSites]
            simp [← hj, hq])
      unfold wordAt at h
      rw [hFs] at h
      exact h
    · rw [if_neg hc]
      rfl
  · rfl
  · rfl

end ArrowSpace

end WFoamB
