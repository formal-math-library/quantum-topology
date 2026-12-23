import Canon.Lemmas.WFoam.Eval.CableFrame
import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.Eval.Symmetry
import Canon.Lemmas.WFoam.RelSpan.SwitchDeleteWen

/-!
# The value commutes with switches and wenjugation

The orientation switch of an edge of a frame acts on an inserted series by switching the slots
on that edge, and wenjugation by the sign of all tails. Box by box these are the orientation
switches and the wenjugates of the series of a homomorphic expansion, so the value of a switched
or wenjugated diagram is the switched or wenjugated value.

## Main results

* `WFoamB.ArrowSpace.value_switchEdge`, `WFoamB.ArrowSpace.value_wenjugate`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type} {n : ℕ}

/-- The sites on the edge that starts or stops at the end `ε`. -/
def sitesAt (ε : End) (d : Diagram σ) : List Site :=
  (d.strandAt ε).elim [] strandSites

theorem mem_slotAt_siteOf (d : Diagram σ)
    (z : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) :
    z ∈ d.slotAt (d.siteOf z) := by
  rcases z with ⟨c | v, j⟩ | k
  · fin_cases j <;> simp [siteOf, slotAt]
  · fin_cases j <;> simp [siteOf, slotAt]
  · simp [siteOf, slotAt]

/-- Every site has at most one slot. -/
theorem length_slotAt_le (d : Diagram σ) (x : Site) : (d.slotAt x).length ≤ 1 := by
  rcases x with ((c | c) | ⟨⟩) | (i | ⟨u, l⟩ | k) <;> unfold slotAt <;>
    simp only <;> (try split_ifs) <;> simp

/-- The slots at a site of diagrams with as many crossings, vertices and caps agree. -/
theorem slotAt_map_finCongr {τ : Type} {d : Diagram σ} {d' : Diagram τ}
    (hc : d'.chords.length = d.chords.length) (hv : d'.vertices.length = d.vertices.length)
    (hk : d'.caps = d.caps) (x : Site) :
    (d'.slotAt x).map (Equiv.sumCongr ((Equiv.sumCongr (finCongr hc) (finCongr hv)).prodCongr
      (Equiv.refl _)) (finCongr hk)) = d.slotAt x := by
  rcases x with ((c | c) | ⟨⟩) | (i | ⟨u, l⟩ | k) <;> unfold slotAt <;>
    simp only [hc, hv, hk] <;> (try split_ifs) <;> simp

theorem strandAt_frameWith (ψ : Site → List (Fin n)) (d : Diagram σ) (ε : End) :
    (d.frameWith ψ).strandAt ε =
      (d.strandAt ε).map fun s => (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2) := by
  unfold strandAt frameWith
  rw [strands_mk, List.find?_map]
  rfl

/-- The frame of a switched diagram is the switched frame. -/
theorem frameWith_switch (flip : σ → σ) {d : Diagram σ} (hd : d.HasSkeleton)
    {ψ : Site → List (Fin n)} (hψ : ∀ x, (ψ x).length ≤ 1) (ε : End) :
    (d.switch flip ε).frameWith ψ = (d.frameWith ψ).switch id ε := by
  cases hs : d.strandAt ε with
  | none =>
    rw [ArrowFlow.switch_of_none ε (by rw [strandAt_frameWith, hs]; rfl)]
    unfold Diagram.switch
    rw [hs]
  | some s =>
    have hsm := (ArrowFlow.strandAt_some hs).1
    have hs' : (d.frameWith ψ).strandAt ε =
        some (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2) := by
      rw [strandAt_frameWith, hs]
      rfl
    rw [ArrowFlow.switch_of_some ε hs']
    unfold Diagram.switch
    rw [hs]
    have hrev : ((strandSites s).flatMap (siteWord ψ)).reverse =
        (strandSites (s.2.2, s.2.1.reverse, s.1)).flatMap (siteWord ψ) := by
      have h1 : ∀ x, (siteWord ψ x).reverse = siteWord ψ x := fun x => by
        have : (siteWord ψ x).length ≤ 1 := by
          rcases x with m | e
          · simp only [siteWord]; split_ifs <;> simp [hψ]
          · simp [siteWord, hψ]
        rcases hl : siteWord ψ x with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [hl] at this ⊢
      rw [List.reverse_flatMap, show List.reverse ∘ siteWord ψ = siteWord ψ from funext h1]
      congr 1
      simp [strandSites]
    unfold frameWith setStrands setChords
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
    refine congrArg₂ (fun a b => Diagram.mk _ _ _ a _ b) ?_
      (eq_of_length_eq_unit (by simp))
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply]
    by_cases hts : t = s
    · subst hts
      rw [if_pos rfl, if_pos rfl, hrev]
    · have hne : ((t.1, (strandSites t).flatMap (siteWord ψ), t.2.2) : Strand) ≠
          (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2) := fun e =>
        hts (hd.eq_of_start ht hsm (Prod.mk.inj e).1)
      rw [if_neg hne, if_neg hts]

/-- The slots on an edge of the frame of a diagram are those of the sites on the edge. -/
theorem over_mem_wordAt_frameWith {d : Diagram σ} (ε : End)
    {f : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) → Fin n}
    (hf : Function.Injective f)
    (z : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) :
    Mark.over (f z).1 ∈ wordAt ε (d.frameWith fun x => (d.slotAt x).map f) ↔
      d.siteOf z ∈ d.sitesAt ε := by
  unfold wordAt sitesAt
  rw [strandAt_frameWith]
  cases d.strandAt ε with
  | none => simp
  | some s =>
    simp only [Option.map_some, Option.elim_some, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hz⟩
      have key : ∀ l : List (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)),
          Mark.over (f z).1 ∈ (l.map f).map (fun i => Mark.over i.1) → z ∈ l := by
        intro l hl
        obtain ⟨i, hi, he⟩ := List.mem_map.1 hl
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
        have : (f y).1 = (f z).1 := Sum.inl.inj (Sum.inl.inj he)
        exact hf (Fin.ext this) ▸ hy
      rcases x with m | e
      · simp only [siteWord] at hz
        split_ifs at hz with hw
        · cases List.mem_singleton.1 hz
        · exact (d.nodup_slotAt _).2 z (key _ hz) ▸ hx
      · exact (d.nodup_slotAt _).2 z (key _ hz) ▸ hx
    · intro h
      refine ⟨_, h, ?_⟩
      have hmem := List.mem_map_of_mem (f := fun i : Fin n => Mark.over i.1)
        (List.mem_map_of_mem (f := f) (d.mem_slotAt_siteOf z))
      generalize d.siteOf z = x at hmem
      rcases x with m | e
      · simp only [siteWord]
        rw [if_neg]
        · exact hmem
        · rintro rfl
          simp [slotAt] at hmem
      · exact hmem

open Classical in
/-- The direction of an end after a switch: it changes exactly on the switched edge. -/
theorem isOut_switch_eq (flip : σ → σ) {d : Diagram σ} (hd : d.HasSkeleton) (ε e : End) :
    (d.switch flip ε).isOut e = (d.isOut e != decide (Sum.inr e ∈ d.sitesAt ε)) := by
  unfold sitesAt
  cases hs : d.strandAt ε with
  | none =>
    unfold Diagram.switch
    rw [hs]
    simp
  | some s =>
    have hsm := (ArrowFlow.strandAt_some hs).1
    have hsite : (Sum.inr e : Site) ∈ strandSites s ↔ s.1 = e ∨ s.2.2 = e := by
      simp [strandSites, eq_comm]
    rw [Option.elim_some, decide_eq_decide.2 hsite]
    have hout : ∀ L : List Strand,
        ((L.find? fun t => decide (t.2.2 = e)).isSome = true ↔ ∃ t ∈ L, t.2.2 = e) := by
      intro L
      simp [List.find?_isSome]
    have hnew : (d.switch flip ε).isOut e = true ↔
        ∃ t ∈ d.strands, (if t = s then t.1 else t.2.2) = e := by
      unfold Diagram.switch
      rw [hs]
      refine (hout _).trans ?_
      simp only [setStrands, setChords, strands_mk, List.mem_map, exists_exists_and_eq_and]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      split_ifs with h
      · subst h; rfl
      · rfl
    have hold : d.isOut e = true ↔ ∃ t ∈ d.strands, t.2.2 = e := hout _
    have hnd := hd.nodup_strandEnds
    by_cases he : s.1 = e ∨ s.2.2 = e
    · have huniq : ∀ t ∈ d.strands, (t.1 = e ∨ t.2.2 = e) → t = s := fun t ht h =>
        eq_of_common_end hnd ht hsm h he
      have hne := ends_ne_of_nodup hnd hsm
      have h1 : (d.switch flip ε).isOut e = true ↔ s.1 = e := by
        rw [hnew]
        refine ⟨?_, fun h => ⟨s, hsm, by rw [if_pos rfl, h]⟩⟩
        rintro ⟨t, ht, hte⟩
        by_cases h : t = s
        · rwa [if_pos h, h] at hte
        · rw [if_neg h] at hte
          exact absurd (huniq t ht (Or.inr hte)) h
      have h2 : d.isOut e = true ↔ s.2.2 = e := by
        rw [hold]
        refine ⟨?_, fun h => ⟨s, hsm, h⟩⟩
        rintro ⟨t, ht, hte⟩
        rwa [huniq t ht (Or.inr hte)] at hte
      rw [decide_eq_true he, Bool.bne_true, Bool.eq_iff_iff, h1, Bool.not_eq_true', ←
        Bool.not_eq_true, h2]
      exact ⟨fun h h' => hne (h.trans h'.symm), fun h => he.resolve_right h⟩
    · rw [decide_eq_false he, Bool.bne_false, Bool.eq_iff_iff, hnew, hold]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      by_cases h : t = s
      · subst h
        rw [if_pos rfl]
        exact ⟨fun h => absurd (Or.inl h) he, fun h => absurd (Or.inr h) he⟩
      · rw [if_neg h]

/-- Switching an edge of a frame gives a frame. -/
theorem IsFrame.switch {F : Diagram Unit} (hF : F.IsFrame n) (ε : End) :
    (F.switch id ε).IsFrame n := by
  refine ⟨(hasSkeleton_switch id ε F).2 hF.1, by rw [chords_switch]; exact hF.2.1, ?_⟩
  refine List.Perm.trans (List.Perm.filter _ ?_) hF.2.2
  unfold Diagram.switch
  split
  · exact List.Perm.refl _
  · rename_i s hs
    exact marksOf_map_perm _ _ _ fun t _ => by
      by_cases h : t = s
      · rw [if_pos h, h]; exact List.reverse_perm _
      · rw [if_neg h]

/-- Changing the types of the vertices of a frame gives a frame. -/
theorem IsFrame.setVertices_map_not {F : Diagram Unit} (hF : F.IsFrame n) :
    (F.setVertices (F.vertices.map not)).IsFrame n := by
  refine ⟨?_, hF.2.1, hF.2.2⟩
  have h := hF.1
  unfold HasSkeleton skeletonEnds at h ⊢
  simpa [setVertices, strandEnds] using h

end Diagram

namespace StrandDiagram

variable {n : ℕ}

/-- Switching the edge of a filled frame fills the switched frame. -/
theorem fillIn_switch {F : Diagram Unit} (hF : F.IsFrame n) (ε : End) {S : Fin n → Bool}
    (hS : ∀ i : Fin n, S i = true ↔ Mark.over i.1 ∈ wordAt ε F) (D : StrandDiagram n) :
    (D.fillIn F).switch id ε = (D.reverseOn S).fillIn (F.switch id ε) := by
  have hval : ∀ i, (D.reverseOn S).1 i = if S i then (D.1 i).reverse else D.1 i := fun i => by
    rw [reverseOn_val]
  have hdeg := degree_reverseOn S D
  cases hs : F.strandAt ε with
  | none =>
    have h0 : ∀ i, S i = false := fun i => Bool.eq_false_iff.2 fun h => by
      simpa [wordAt, hs] using (hS i).1 h
    rw [ArrowFlow.switch_of_none ε hs,
      ArrowFlow.switch_of_none ε (by rw [fillIn, strandAt_reword, hs]; rfl)]
    unfold fillIn
    rw [hdeg]
    congr 1
    funext w
    congr 1
    funext x
    rcases ArrowFlow.mark_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · simp [slotWord, hval, h0]
    · rfl
    · rfl
  | some s =>
    have hsm := (ArrowFlow.strandAt_some hs).1
    have hs' : (D.fillIn F).strandAt ε = some (s.1, s.2.1.flatMap (slots D), s.2.2) := by
      rw [fillIn, strandAt_reword, hs]
      rfl
    have hS' : ∀ i : Fin n, S i = true ↔ Mark.over i.1 ∈ s.2.1 := fun i => by
      simpa [wordAt, hs] using hS i
    -- off the edge nothing is reversed
    have hoff : ∀ w ∈ (F.setStrands (F.strands.erase s)).words,
        w.flatMap (slots D) = w.flatMap (slots (D.reverseOn S)) := fun w hw => by
      refine List.flatMap_congr fun q hq => ?_
      rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · change (if h : i < n then _ else []) = if h : i < n then _ else []
        by_cases hi : i < n
        · have : S ⟨i, hi⟩ = false := Bool.eq_false_iff.2 fun h =>
            hF.notMem_of_mem_erase hsm ((hS' _).1 h) hw hq
          simp [hi, hval, this]
        · rw [dif_neg hi, dif_neg hi]
      · rfl
      · rfl
    have hrev : (s.2.1.flatMap (slots D)).reverse =
        s.2.1.reverse.flatMap (slots (D.reverseOn S)) := by
      rw [List.reverse_flatMap]
      refine List.flatMap_congr fun q hq => ?_
      rw [List.mem_reverse] at hq
      rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · change (if h : i < n then _ else []).reverse = if h : i < n then _ else []
        by_cases hi : i < n
        · have : S ⟨i, hi⟩ = true := (hS' _).2 hq
          simp [hi, hval, this]
        · rw [dif_neg hi, dif_neg hi]
          rfl
      · rfl
      · rfl
    rw [ArrowFlow.switch_of_some ε hs', ArrowFlow.switch_of_some ε hs, fillIn, fillIn, hdeg]
    unfold Diagram.reword setStrands setChords
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
    have hch : ∀ (l : List Unit) (g : Unit × ℕ → Unit), l.zipIdx.map g = l := fun l g =>
      eq_of_length_eq_unit (by simp)
    rw [hch]
    refine congrArg₂ (fun a b => Diagram.mk _ _ _ a b _) ?_ ?_
    · refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply]
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, if_pos rfl, hrev]
      · have hne : ((t.1, t.2.1.flatMap (slots D), t.2.2) : Strand) ≠
            (s.1, s.2.1.flatMap (slots D), s.2.2) := fun e =>
          hts (HasSkeleton.eq_of_start hF.1 ht hsm (Prod.mk.inj e).1)
        rw [if_neg hne, if_neg hts]
        exact Prod.ext rfl (Prod.ext (hoff _ (List.mem_append_left _
          (List.mem_map.2 ⟨t, (List.mem_erase_of_ne hts).2 ht, rfl⟩))) rfl)
    · exact List.map_congr_left fun w hw => hoff _ (List.mem_append_right _ hw)

/-- The arrow ends on an edge of a filled frame are the ends on its slots. -/
theorem countP_wordAt_fillIn {F : Diagram Unit} (hF : F.IsFrame n) (ε : End) {S : Fin n → Bool}
    (hS : ∀ i : Fin n, S i = true ↔ Mark.over i.1 ∈ wordAt ε F) (D : StrandDiagram n) :
    (wordAt ε (D.fillIn F)).countP ArrowOp.isArrowEnd = D.endsOn S := by
  have hw : wordAt ε (D.fillIn F) = (wordAt ε F).flatMap (slots D) := by
    unfold wordAt fillIn
    rw [strandAt_reword]
    cases F.strandAt ε <;> rfl
  have key : ∀ w : List Mark, (w.flatMap (slots D)).countP ArrowOp.isArrowEnd =
      ((w.filter fun x => x ≠ Mark.wen).flatMap (slots D)).length := by
    intro w
    induction w with
    | nil => rfl
    | cons q w ih =>
      rw [List.flatMap_cons, List.countP_append, ih]
      rcases ArrowFlow.mark_cases q with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · rw [List.filter_cons, if_pos (decide_eq_true fun h => by cases h), List.flatMap_cons,
          List.length_append]
        congr 1
        refine List.countP_eq_length.2 fun z hz => ?_
        change z ∈ (if h : i < n then _ else []) at hz
        split_ifs at hz
        · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
          exact decide_eq_true (endMark_ne_wen a)
        · simp at hz
      · rw [List.filter_cons, if_pos (decide_eq_true fun h => by cases h), List.flatMap_cons]
        simp [slots, slotWord]
      · rw [List.filter_cons_of_neg (by simp)]
        change List.countP _ [Mark.wen] + _ = _
        simp [ArrowOp.isArrowEnd]
  have hp : ((wordAt ε F).filter fun x => x ≠ Mark.wen).Perm
      (((List.finRange n).filter S).map fun i => Mark.over i.1) := by
    have hsub : (wordAt ε F).Sublist F.marks := by
      unfold wordAt
      cases hs : F.strandAt ε with
      | none => exact List.nil_sublist _
      | some s => exact List.sublist_flatten_of_mem (List.mem_append_left _
          (List.mem_map.2 ⟨s, (ArrowFlow.strandAt_some hs).1, rfl⟩))
    have hn : ((wordAt ε F).filter fun x => x ≠ Mark.wen).Nodup :=
      (hF.2.2.nodup_iff.2 (List.nodup_range.map fun _ _ h => by cases h; rfl)).sublist
        (hsub.filter _)
    have hinj : Function.Injective fun i : Fin n => Mark.over i.1 := fun a b h =>
      Fin.ext (Sum.inl.inj (Sum.inl.inj h))
    refine (List.perm_ext_iff_of_nodup hn
      (((List.nodup_finRange n).filter _).map hinj)).2 fun q => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨hq, hne⟩
      obtain ⟨i, rfl⟩ := hF.eq_over (hsub.subset hq) hne
      exact ⟨i, (hS i).2 hq, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hS i).1 hi, fun h => by cases h⟩
  rw [hw, key, (hp.flatMap_right _).length_eq, List.flatMap_map]
  unfold endsOn
  rw [List.length_flatMap, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  change (if h : i.1 < n then _ else []).length = _
  rw [dif_pos i.2]
  simp

/-- Every arrow has one tail. -/
theorem tailsOn_true (D : StrandDiagram n) : D.tailsOn (fun _ => true) = D.degree := by
  unfold tailsOn
  rw [List.filter_eq_self.2 fun _ _ => rfl]
  refine (D.2.countP_eq _).trans ?_
  have h : ∀ d, ((List.range d).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]).countP
      Sum.isLeft = d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [List.range_succ, List.flatMap_append, List.countP_append, ih]; rfl
  exact h _

end StrandDiagram

namespace ArrowSpace

open ArrowAlgebra StrandDiagram

variable (K : Type*) [Field K] (o : Bool) {n : ℕ}

/-- **The switch of an edge on an inserted element** switches the slots on the edge. -/
theorem aux_switch_fill {F : Diagram Unit} (hF : F.IsFrame n) (ε : End) {S : Fin n → Bool}
    (hS : ∀ i : Fin n, S i = true ↔ Mark.over i.1 ∈ wordAt ε F) (x : ArrowAlgebra K n) :
    aux K o (Sum.inl (Sum.inl ε)) (fill K o F x) =
      fill K o (F.switch id ε) (switchStrands K S x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, switchStrands_of, fill_of K o hF, fill_of K o (hF.switch ε),
      aux_of K o _ (valid_fillIn hF D), aux_switch, countP_wordAt_fillIn hF ε hS D,
      fillIn_switch hF ε hS D]
    simp

/-- **Wenjugation of an inserted element** is the sign of all tails. -/
theorem aux_wenjugate_fill {F : Diagram Unit} (hF : F.IsFrame n) (x : ArrowAlgebra K n) :
    aux K o (Sum.inr ()) (fill K o F x) =
      fill K o (F.setVertices (F.vertices.map not)) (tailSign K (fun _ => true) x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    have hv := valid_fillIn hF D
    simp only [map_smul, tailSign_of, fill_of K o hF, fill_of K o hF.setVertices_map_not,
      aux_of K o _ hv, aux_wenjugate hv (chords_fillIn F D), tailsOn_true]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    rfl

/-- The value read on the slots of a diagram with as many crossings, vertices and caps. -/
theorem value_eq_boxEval_slotAt (X : BoxValues K) {d d' : Diagram Bool} (hd' : d'.Valid)
    (hc : d'.chords.length = d.chords.length) (hv : d'.vertices.length = d.vertices.length)
    (hk : d'.caps = d.caps) {Y₂ : Fin d.chords.length ⊕ Fin d.vertices.length → Series K 2}
    {Y₁ : Fin d.caps → Series K 1}
    (hcr : ∀ c h h', X.two d' (Sum.inl ⟨c, h⟩) = Y₂ (Sum.inl ⟨c, h'⟩))
    (hvx : ∀ v h h', X.two d' (Sum.inr ⟨v, h⟩) = Y₂ (Sum.inr ⟨v, h'⟩))
    (hcap : ∀ k h h', X.one d' ⟨k, h⟩ = Y₁ ⟨k, h'⟩) :
    value K o X d' = boxEval K o Y₂ Y₁ d.slotAt d' := by
  set r₂ := Equiv.sumCongr (finCongr hc) (finCongr hv)
  set r := Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) (finCongr hk)
  have hsl : ∀ x, (d'.slotAt x).map r = d.slotAt x := slotAt_map_finCongr hc hv hk
  refine value_eq_boxEval K o X r₂.symm (finCongr hk).symm ?_
    (fun i => by rcases i with c | v
                 exacts [hcr _ _ c.2, hvx _ _ v.2])
    (fun i => hcap _ _ i.2) fun f => ?_
  · exact (funext hsl : (fun x => (d'.slotAt x).map r) = d.slotAt) ▸
      hd'.isLabelling_slotAt.map r
  · congr 1
    funext x
    rw [← hsl x, List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => congrArg f ?_
    rcases z with ⟨z, j⟩ | z <;> simp [r]

variable [CharZero K]

/-- **The value commutes with the orientation switches.** -/
theorem value_switchEdge (W : ℕ → Series K 2) (C : Series K 1) {d : Diagram Bool}
    (hd : d.Valid) (ε : End) :
    value K o (BoxValues.standard W C) (switchEdge ε d) =
      fun m => aux K o (Sum.inl (Sum.inl ε)) (value K o (BoxValues.standard W C) d m) := by
  classical
  set X := BoxValues.standard W C
  set e := Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))
  let b : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) → Bool :=
    fun z => decide (d.siteOf z ∈ d.sitesAt ε)
  let S := fun i => b (e.symm i)
  have hd' : (switchEdge ε d).Valid := (valid_switchEdge ε d).2 hd
  have hc : (switchEdge ε d).chords.length = d.chords.length := by
    unfold switchEdge Diagram.switch
    split <;> simp [setChords, setStrands]
  have hV : (switchEdge ε d).vertices = d.vertices := by
    unfold switchEdge Diagram.switch
    split <;> rfl
  have hk : (switchEdge ε d).caps = d.caps := by
    unfold switchEdge Diagram.switch
    split <;> rfl
  have hv : (switchEdge ε d).vertices.length = d.vertices.length := congrArg List.length hV
  rw [value_eq_boxEval_slotAt K o X hd' hc hv hk
    (Y₂ := fun i => switchSeries K (fun j => b (Sum.inl (i, j))) (X.two d i))
    (Y₁ := fun i => switchSeries K (fun _ => b (Sum.inr i)) (X.one d i)) ?_ ?_ ?_]
  · funext m
    have hF := (hd.isLabelling_slotAt.map e).isFrame
    unfold value boxEval fillSeries
    rw [aux_switch_fill K o hF ε (S := S) fun i => ?_, ← component_switchSeries,
      switchSeries_boxProd, switchEdge, frameWith_switch not hd.1 fun x => by
        simpa using d.length_slotAt_le x]
    · simp only [S, e, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    · rw [← e.apply_symm_apply i]
      simp only [S, b, Equiv.symm_apply_apply, decide_eq_true_eq]
      exact (over_mem_wordAt_frameWith ε e.injective _).symm
  · intro c h h'
    change crossingSeries K _ = switchSeries K _ (crossingSeries K _)
    rw [switchSeries_crossingSeries]
    refine congrArg _ ?_
    simp only [b, siteOf, sitesAt, Fin.isValue, if_true, one_ne_zero, if_false]
    cases hs : d.strandAt ε with
    | none => simp [switchEdge, Diagram.switch, hs]
    | some s =>
      have hm : ∀ q : Mark, (Sum.inl q : Site) ∈ strandSites s ↔ q ∈ s.2.1 := fun q => by
        simp [strandSites]
      simp only [switchEdge, Diagram.switch, hs, Option.elim_some, hm, setChords, chords_mk,
        List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      by_cases h0 : Mark.over c ∈ s.2.1 <;> by_cases h1 : Mark.under c ∈ s.2.1 <;>
        simp [h0, h1]
  · intro v h h'
    change vertexSeries K _ _ _ _ = switchSeries K _ (vertexSeries K _ _ _ _)
    unfold vertexSeries
    rw [switchSeries_switchSeries]
    have ht : (switchEdge ε d).vertices[v] = d.vertices[v] := by simp [hV]
    rw [ht]
    refine congrArg (fun T => switchSeries K T _) (funext fun j => ?_)
    simp only [switchEdge, isOut_switch_eq not hd.1, b, siteOf]
    fin_cases j <;> simp <;>
      cases d.isOut _ <;> simp
  · intro k h h'
    change switchSeries K _ C = switchSeries K _ (switchSeries K _ C)
    rw [switchSeries_switchSeries]
    refine congrArg (fun T => switchSeries K T _) (funext fun j => ?_)
    simp only [switchEdge, isOut_switch_eq not hd.1, b, siteOf]
    cases d.isOut _ <;> simp <;> exact decide_eq_decide.2 Iff.rfl

/-- **The value commutes with wenjugation**, which replaces the series of the caps by its
wenjugate and keeps those of the vertices. -/
theorem value_wenjugate (W : ℕ → Series K 2) (C : Series K 1) {d : Diagram Bool}
    (hd : d.Valid) :
    value K o (BoxValues.standard W C) (WFoamB.wenjugate d) = fun m => aux K o (Sum.inr ())
      (value K o (BoxValues.standard W (tailSignSeries K (fun _ => true) C)) d m) := by
  classical
  set C' := tailSignSeries K (fun _ => true) C
  set X' := BoxValues.standard W C'
  have hd' : (WFoamB.wenjugate d).Valid :=
    (valid_setVertices _ _ (List.length_map _)).2 (by simpa [Valid, setChords, strandEnds, skeletonEnds, marks, words] using hd)
  have hc : (WFoamB.wenjugate d).chords.length = d.chords.length := List.length_map _
  have hv : (WFoamB.wenjugate d).vertices.length = d.vertices.length := List.length_map _
  rw [value_eq_boxEval_slotAt K o _ hd' hc hv rfl
    (Y₂ := fun i => tailSignSeries K (fun _ => true) (X'.two d i))
    (Y₁ := fun i => tailSignSeries K (fun _ => true) (X'.one d i)) ?_ ?_ ?_]
  · funext m
    unfold value boxEval fillSeries
    rw [aux_wenjugate_fill K o (hd.isLabelling_slotAt.map _).isFrame,
      ← component_tailSignSeries, tailSignSeries_boxProd]
    rfl
  · intro c h h'
    change crossingSeries K _ = tailSignSeries K _ (crossingSeries K _)
    rw [tailSignSeries_crossingSeries]
    refine congrArg _ ?_
    simp [WFoamB.wenjugate, setChords, setVertices]
  · intro v h h'
    change vertexSeries K (W v) _ _ _ = tailSignSeries K _ (vertexSeries K (W v) _ _ _)
    have ht : (WFoamB.wenjugate d).vertices[v] = !d.vertices[v] := List.getElem_map _
    rw [ht]
    unfold vertexSeries
    rw [← switchSeries_tailSignSeries]
    have ho : ∀ ε, (WFoamB.wenjugate d).isOut ε = d.isOut ε := fun _ => rfl
    simp only [ho]
    refine congrArg (switchSeries K _) ?_
    cases d.vertices[v] <;> simp [tailSignSeries_tailSignSeries]
  · intro k h h'
    change switchSeries K _ C = tailSignSeries K _ (switchSeries K _ C')
    rw [← switchSeries_tailSignSeries, tailSignSeries_tailSignSeries]
    rfl

/-- Without caps the value does not depend on the series of the caps. -/
theorem value_standard_congr_cap (W : ℕ → Series K 2) (C C' : Series K 1) {d : Diagram Bool}
    (h : d.caps = 0) :
    value K o (BoxValues.standard W C) d = value K o (BoxValues.standard W C') d := by
  have h₁ : (BoxValues.standard W C).one d = (BoxValues.standard W C').one d :=
    funext fun k => absurd k.2 (by omega)
  unfold value
  rw [h₁]
  rfl

end ArrowSpace

end WFoamB
