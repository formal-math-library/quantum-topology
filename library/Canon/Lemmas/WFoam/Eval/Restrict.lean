import Canon.Lemmas.WFoam.Eval.Local
import Canon.Lemmas.WFoam.ArrowPlace
import Canon.Lemmas.WFoam.ArrowCoproductRel

/-!
# Values of recoded and restricted diagrams

The evaluation of foam diagrams does not see the order in which edges and closed components are
listed, the point from which a closed component is read or the numbers of the crossings. When
crossings are removed, or marks renamed, the value is that of the old diagram with the series
`1` at the removed crossings, or with the slots at the old places.

## Main results

* `WFoamB.ArrowSpace.value_same`, `WFoamB.ArrowSpace.value_renumber`.
* `WFoamB.ArrowSpace.value_mapMarks`, `WFoamB.ArrowSpace.value_removeChords`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ τ : Type}

theorem isRotated_flatMap {α β : Type*} (φ : α → List β) {l l' : List α} (h : l ~r l') :
    l.flatMap φ ~r l'.flatMap φ := by
  obtain ⟨n, rfl⟩ := h
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.flatMap_append]
  rw [Nat.mod_mod, List.flatMap_append]
  exact List.isRotated_append

/-- The cyclic words of the images of two lists of words with the same cyclic words are the
same, for a map of words that respects rotations. -/
theorem perm_cycles_map {g : List Mark → List Mark} (hg : ∀ l l', l ~r l' → g l ~r g l')
    {L L' : List (List Mark)}
    (h : (L'.map fun w => (w : Cycle Mark)).Perm (L.map fun w => (w : Cycle Mark))) :
    ((L'.map g).map fun w => (w : Cycle Mark)).Perm
      ((L.map g).map fun w => (w : Cycle Mark)) := by
  have e : ∀ M : List (List Mark), List.map (fun (w : Cycle Mark) => w)
        ((M.map g) >>= fun a => pure (a : Cycle Mark)) =
      (List.map (fun (w : Cycle Mark) => w) (M >>= fun a => pure (a : Cycle Mark))).map
        (Quotient.map (sa := List.IsRotated.setoid Mark) (sb := List.IsRotated.setoid Mark)
          g hg) := by
    intro M
    induction M with
    | nil => rfl
    | cons w M ih =>
      simp only [List.map_cons]
      change (g w : Cycle Mark) :: _ = (g w : Cycle Mark) :: _
      exact congrArg _ ih
  exact (List.Perm.of_eq (e L')).trans ((h.map _).trans (List.Perm.of_eq (e L).symm))

/-- Replacing the marks by words respects equality as diagrams on a skeleton. -/
theorem Same.reword_flatMap {d d' : Diagram σ} (h : Same d d') (φ : Mark → List Mark)
    (cs : List τ) :
    Same (d.reword (fun w => w.flatMap φ) cs) (d'.reword (fun w => w.flatMap φ) cs) := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  exact ⟨h1, h2, h3, rfl, h5.map _,
    perm_cycles_map (fun _ _ hw => isRotated_flatMap φ hw) h6⟩

/-- Frames of diagrams that are equal as diagrams on a skeleton are so. -/
theorem Same.frameWith {n : ℕ} {d d' : Diagram σ} (h : Same d d') (ψ : Site → List (Fin n)) :
    Same (d.frameWith ψ) (d'.frameWith ψ) := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  exact ⟨h1, h2, h3, rfl, h5.map _, perm_cycles_map
    (fun _ _ hw => isRotated_flatMap _ (hw.map (Sum.inl : Mark → Site))) h6⟩

theorem Same.isOut_eq {d d' : Diagram σ} (h : Same d d') (ε : End) : d'.isOut ε = d.isOut ε := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
  exact (h.2.2.2.2.1.map _).mem_iff

theorem mapMarks_eq_bindMarks (f : Mark → Mark) (d : Diagram σ) :
    d.mapMarks f = d.bindMarks fun x => [f x] := by
  simp only [mapMarks, bindMarks, ← List.map_eq_flatMap]

/-- Two marks next to each other in a valid diagram differ. -/
theorem Valid.ne_of_adjacent {d : Diagram σ} (hd : d.Valid) {x y : Mark} (hx : x ≠ Mark.wen)
    (h : Adjacent x y d) : x ≠ y := by
  rintro rfl
  have hb : Before x x d := h.elim id id
  obtain ⟨w, hw, hi⟩ := hb
  have hnd : (d.marks.filter fun x => x ≠ Mark.wen).Nodup :=
    hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hs : ([x, x].filter fun x => x ≠ Mark.wen).Sublist (d.marks.filter fun x => x ≠ Mark.wen) :=
    (hi.sublist.trans (List.sublist_flatten_of_mem hw)).filter _
  have := hnd.sublist hs
  simp [hx] at this

/-- Removing chords from a valid diagram: the words are restricted and the chords that stay are
numbered in order. -/
theorem Valid.removeChords_eq_restrict {d : Diagram σ} (hd : d.Valid) (cs : List ℕ) :
    removeChords cs d =
      (d.mapWords (Mark.restrict cs
        (shiftDown ((List.range d.chords.length).filter fun c => !decide (c ∉ cs))))).setChords
      ((d.chords.zipIdx.filter fun a =>
        decide (a.2 ∉ (List.range d.chords.length).filter fun c => !decide (c ∉ cs))).map
          Prod.fst) := by
  have hm : ((d.setStrands (d.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), s.2.2))).setLoops
      (d.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).marks =
      d.marks.filter (Mark.survives cs) := by
    simp [marks, words, setStrands, setLoops, strands, loops, mk, List.filter_flatten,
      Function.comp_def]
    rfl
  have hun : ((List.range d.chords.length).filter fun c =>
      decide (Mark.over c ∉ d.marks.filter (Mark.survives cs) ∧
        Mark.under c ∉ d.marks.filter (Mark.survives cs))) =
      (List.range d.chords.length).filter fun c => !decide (c ∉ cs) := by
    refine List.filter_congr fun c hc => ?_
    have hin : Mark.over c ∈ d.marks :=
      (List.mem_filter.1 (hd.2.mem_iff.2 (mem_flatMap_over.2 hc))).1
    by_cases h : c ∈ cs <;> simp [h, hin]
  unfold removeChords compact
  simp only [hm]
  rw [show ((d.setStrands (d.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), s.2.2))).setLoops
      (d.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).chords =
      d.chords from rfl, hun]
  unfold Diagram.mapWords mapMarks setChords setStrands setLoops Mark.restrict
  simp only [mk, strands, loops, ends, vertices, caps, chords, List.map_map]
  rfl

/-- The attribute of a chord that stays. -/
theorem getElem?_filter_zipIdx {α : Type} (l : List α) (q : ℕ → Bool) {c : ℕ} (hc : c < l.length)
    (hq : q c = true) :
    ((l.zipIdx.filter fun a => q a.2).map Prod.fst)[((List.range c).filter q).length]? =
      l[c]? := by
  have hl : l = l.take c ++ l[c] :: l.drop (c + 1) := by
    rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  have hA : ((l.take c).zipIdx.filter fun a => q a.2).length = ((List.range c).filter q).length := by
    rw [length_filter_zipIdx, List.length_take, Nat.min_eq_left hc.le]
  have key : ∀ (A B : List α) (x : α), A.length = c →
      ((A.zipIdx.filter fun a => q a.2).length = ((List.range c).filter q).length) →
      (((A ++ x :: B).zipIdx.filter fun a => q a.2).map
        Prod.fst)[((List.range c).filter q).length]? = some x := by
    intro A B x hAl hA
    rw [List.zipIdx_append, List.filter_append, List.map_append, List.zipIdx_cons,
      List.filter_cons, if_pos (by simp [hAl, hq]), List.map_cons,
      List.getElem?_append_right (by simp [hA])]
    simp [hA]
  rw [List.getElem?_eq_getElem hc]
  conv_lhs => rw [hl]
  exact key _ _ _ (by simp; omega) hA

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {σ : Type}

/-- Frames that are equal as diagrams on a skeleton receive a series with the same result. -/
theorem fillSeries_same {n : ℕ} {F F' : Diagram Unit} (hF : F.IsFrame n) (hF' : F'.IsFrame n)
    (h : Same F F') (X : Series K n) : fillSeries K o F X = fillSeries K o F' X := by
  funext d
  refine LinearMap.congr_fun ?_ _
  refine ArrowAlgebra.hom_ext fun D => ?_
  rw [fill_of K o hF, fill_of K o hF']
  exact of_eq_of_same K o (StrandDiagram.valid_fillIn hF D) (StrandDiagram.valid_fillIn hF' D)
    (h.reword_flatMap _ _)

/-- The value does not depend on how edges and closed components are listed. -/
theorem value_same (X : BoxValues K) {d d' : Diagram Bool} (hd : d.Valid) (hd' : d'.Valid)
    (h : Same d d') : value K o X d = value K o X d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨n, vs, k, ss, ls, cs⟩ := d
  obtain ⟨n', vs', k', ss', ls', cs'⟩ := d'
  simp only [ends, vertices, caps, chords] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  have hS : Same ((n', vs', k', ss, ls, cs') : Diagram Bool) (n', vs', k', ss', ls', cs') :=
    ⟨rfl, rfl, rfl, rfl, h5, h6⟩
  have h₂ : BoxValues.two X ((n', vs', k', ss', ls', cs') : Diagram Bool) =
      BoxValues.two X (n', vs', k', ss, ls, cs') := by
    funext i
    rcases i with c | v
    · rfl
    · change X.vertex _ _ (!Diagram.isOut _ _) (!Diagram.isOut _ _) = _
      rw [hS.isOut_eq, hS.isOut_eq]
      rfl
  have h₁ : BoxValues.one X ((n', vs', k', ss', ls', cs') : Diagram Bool) =
      BoxValues.one X (n', vs', k', ss, ls, cs') :=
    funext fun i => congrArg X.cap (hS.isOut_eq _)
  unfold value boxEval
  rw [h₂, h₁]
  exact fillSeries_same K o (hd.isLabelling_slotAt.map _).isFrame
    (hd'.isLabelling_slotAt.map _).isFrame (hS.frameWith _) _

/-- Renaming the marks moves the slots. -/
theorem value_mapMarks (X : BoxValues K) {f : Mark → Mark} (hf : f Mark.wen = Mark.wen)
    (hne : ∀ x, x ≠ Mark.wen → f x ≠ Mark.wen) (d : Diagram Bool) :
    value K o X (d.mapMarks f) =
      boxEval K o (X.two d) (X.one d) (fun x => d.slotAt (Sum.map f id x)) d := by
  have ho : ∀ ε, (d.mapMarks f).isOut ε = d.isOut ε := fun ε => by
    rw [mapMarks_eq_reword, isOut_reword]
  have h₂ : X.two (d.mapMarks f) = X.two d := by
    funext i
    rcases i with c | v
    · rfl
    · change X.vertex _ _ (!(d.mapMarks f).isOut _) (!(d.mapMarks f).isOut _) = _
      rw [ho, ho]
      rfl
  have h₁ : X.one (d.mapMarks f) = X.one d := funext fun i => congrArg X.cap (ho _)
  unfold value
  rw [h₂, h₁]
  refine boxEval_congr K o _ _ fun e => ?_
  have he : (d.mapMarks f).frameWith (fun x => ((d.mapMarks f).slotAt x).map e) =
      (d.bindMarks fun x => [f x]).frameWith (fun x => (d.slotAt x).map e) :=
    congrArg (fun u : Diagram Bool => u.frameWith fun x => (d.slotAt x).map e)
      (mapMarks_eq_bindMarks f d)
  refine he.trans ?_
  rw [frameWith_bindMarks (by simp [hf]) fun x hx => by
    simpa using (hne x hx).symm]
  refine congrArg (fun u => d.frameWith u) (funext fun x => ?_)
  rcases x with m | ε
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Sum.map_inl]
  · rfl

/-- The value does not depend on the numbers of the crossings. -/
theorem value_renumber (X : BoxValues K) {d d' : Diagram Bool} (hd : d.Valid)
    (h : Renumber d d') : value K o X d' = value K o X d := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  rw [crossings, List.mem_range] at ha hb
  set n := d.chords.length
  have hτ : ∀ i : ℕ, Equiv.swap a b i = if i = a then b else if i = b then a else i :=
    fun i => Equiv.swap_apply_def a b i
  have hlt : ∀ i, i < n → Equiv.swap a b i < n := fun i hi => by
    rw [hτ]; split_ifs <;> omega
  have hcs : (d.swapChords a b).chords = (List.range n).map fun i => d.chords.getD
      (Equiv.swap a b i) true := by
    change (List.range n).filterMap _ = _
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    have := hlt i (List.mem_range.1 hi)
    rw [← hτ, List.getElem?_eq_getElem this, Function.comp_apply,
      List.getD_eq_getElem _ _ this]
  have hn : (d.swapChords a b).chords.length = n := by rw [hcs]; simp
  let π : Fin n ≃ Fin (d.swapChords a b).chords.length :=
    { toFun := fun i => ⟨Equiv.swap a b i, hn.symm ▸ hlt i i.2⟩
      invFun := fun i => ⟨Equiv.swap a b i, hlt i (hn ▸ i.2)⟩
      left_inv := fun i => Fin.ext (Equiv.swap_apply_self a b i)
      right_inv := fun i => Fin.ext (Equiv.swap_apply_self a b i) }
  have ho : ∀ ε, (d.swapChords a b).isOut ε = d.isOut ε := fun ε => by
    change (d.reword (fun w => w.map (Mark.map fun c => if c = a then b else if c = b then a
      else c)) (d.swapChords a b).chords).isOut ε = _
    rw [isOut_reword]
  refine value_eq_boxEval K o X (Equiv.sumCongr π (Equiv.refl _)) (Equiv.refl _)
    hd.isLabelling_slotAt ?_ ?_ ?_
  · rintro (c | v)
    · change X.crossing ((d.swapChords a b).chords[Equiv.swap a b c.1]'_) = X.crossing _
      simp only [hcs, List.getElem_map, List.getElem_range, Equiv.swap_apply_self]
      exact congrArg X.crossing (List.getD_eq_getElem _ _ c.2)
    · change X.vertex _ _ (!(d.swapChords a b).isOut _) (!(d.swapChords a b).isOut _) = _
      rw [ho, ho]
      rfl
  · exact fun i => congrArg X.cap (ho _)
  · intro m f
    symm
    change (d.mapMarks _).frameWith _ = _
    rw [mapMarks_eq_bindMarks, frameWith_bindMarks (by rfl)
      (fun x hx => by rcases x with (c | c) | u <;> simp [Mark.map] <;>
        first | (intro h; cases h) | exact absurd rfl hx)]
    refine frameWith_congr fun x _ => ?_
    have key : ∀ c, ((if c = a then b else if c = b then a else c) <
        (d.swapChords a b).chords.length) ↔ c < n := fun c => by
      rw [hn]; split_ifs <;> omega
    rcases x with ((c | c) | ⟨⟩) | (i | ⟨u, l⟩ | k)
    case inl.inl.inl | inl.inl.inr =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Mark.map, slotAt]
      by_cases hc : c < n
      · rw [dif_pos ((key c).2 hc), dif_pos hc]
        simp [π, hτ]
        rfl
      · rw [dif_neg (mt (key c).1 hc), dif_neg hc]
        rfl
    all_goals
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Mark.map, slotAt,
        show (d.swapChords a b).vertices = d.vertices from rfl,
        show (d.swapChords a b).caps = d.caps from rfl]
      first | rfl | (split_ifs <;> rfl)

open Classical in
/-- Removing crossings is putting the series `1` on them. -/
theorem value_removeChords (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) (cs : List ℕ) :
    value K o X (removeChords cs d) = boxEval K o
      (Sum.elim (fun c => if c.1 ∈ cs then 1 else X.two d (Sum.inl c))
        fun v => X.two d (Sum.inr v))
      (X.one d) d.slotAt d := by
  set n := d.chords.length with hn
  set q : ℕ → Bool := fun c => decide (c ∉ cs) with hq
  set U := (List.range n).filter fun c => !q c with hU
  have hmemU : ∀ c, c < n → (decide (c ∉ U) = q c) := fun c hc => by
    simp [hU, hq, hc]
  set cs' := (d.chords.zipIdx.filter fun a => decide (a.2 ∉ U)).map Prod.fst with hcs'
  have hd' : removeChords cs d =
      (d.mapWords (Mark.restrict cs (shiftDown U))).setChords cs' :=
    hd.removeChords_eq_restrict cs
  have hrank : ∀ c, c < n → shiftDown U c = ((List.range c).filter q).length := fun c hc =>
    shiftDown_filter_not q hc.le
  have hget : ∀ c, c < n → q c = true → cs'[shiftDown U c]? = d.chords[c]? := fun c hc hqc => by
    rw [hrank c hc, ← getElem?_filter_zipIdx d.chords q hc hqc, hcs']
    congr 2
    refine List.filter_congr fun a ha => ?_
    have := List.snd_lt_of_mem_zipIdx ha
    exact hmemU _ (by simpa using this)
  have hlen : cs'.length = ((List.range n).filter q).length := by
    rw [hcs', List.length_map, length_filter_zipIdx d.chords fun c => decide (c ∉ U)]
    exact congrArg List.length (List.filter_congr fun c hc => hmemU c (List.mem_range.1 hc))
  have hcimg : ∀ c, c < n → q c = true → shiftDown U c < cs'.length := fun c hc hqc => by
    have := hget c hc hqc
    rw [List.getElem?_eq_getElem hc] at this
    exact (List.getElem?_eq_some_iff.1 this).1
  rw [hd']
  set d' := (d.mapWords (Mark.restrict cs (shiftDown U))).setChords cs' with hd''
  have hmap := map_shiftDown_filter q n
  let r : {c : Fin n // ¬ c.1 ∈ cs} → Fin d'.chords.length := fun c =>
    ⟨shiftDown U c.1.1, hcimg _ c.1.2 (decide_eq_true c.2)⟩
  have hrb : Function.Bijective r := by
    refine ⟨fun x y h => ?_, fun i => ?_⟩
    · refine Subtype.ext (Fin.ext ?_)
      have hnd : (((List.range n).filter q).map (shiftDown U)).Nodup :=
        hmap ▸ List.nodup_range
      exact List.inj_on_of_nodup_map hnd
        (List.mem_filter.2 ⟨List.mem_range.2 x.1.2, decide_eq_true x.2⟩)
        (List.mem_filter.2 ⟨List.mem_range.2 y.1.2, decide_eq_true y.2⟩) (congrArg Fin.val h)
    · have hi : i.1 ∈ ((List.range n).filter q).map (shiftDown U) := by
        rw [hmap, List.mem_range, ← hlen]
        exact i.2
      obtain ⟨c, hc, hci⟩ := List.mem_map.1 hi
      rw [List.mem_filter, List.mem_range] at hc
      exact ⟨⟨⟨c, hc.1⟩, of_decide_eq_true hc.2⟩, Fin.ext hci⟩
  let e₂ : {c : Fin n // c.1 ∈ cs} ⊕ ({c : Fin n // ¬ c.1 ∈ cs} ⊕ Fin d.vertices.length) ≃
      Fin n ⊕ Fin d.vertices.length :=
    (Equiv.sumAssoc _ _ _).symm.trans
      (Equiv.sumCongr (Equiv.sumCompl fun c : Fin n => c.1 ∈ cs) (Equiv.refl _))
  let e₁ : Empty ⊕ Fin d.caps ≃ Fin d.caps := Equiv.emptySum Empty _
  set χ : Site → List (BoxSlot ({c : Fin n // ¬ c.1 ∈ cs} ⊕ Fin d.vertices.length)
      (Fin d.caps)) := fun x => (d.slotAt x).filterMap fun s => match
      (Equiv.sumCongr (e₂.prodCongr (Equiv.refl (Fin 2))) e₁).symm s with
      | Sum.inl (Sum.inr i, j) => some (Sum.inl (i, j))
      | Sum.inr (Sum.inr i) => some (Sum.inr i)
      | _ => none with hχdef
  rw [boxEval_erase K o e₂ e₁ (fun c => by simp [e₂, c.2]) (fun i => i.elim)
    hd.isLabelling_slotAt (χ := χ) fun x => by
      rw [hχdef]
      refine List.filterMap_congr fun z _ => ?_
      obtain ⟨t, rfl⟩ := (Equiv.sumCongr (e₂.prodCongr (Equiv.refl (Fin 2))) e₁).surjective z
      simp only [Equiv.symm_apply_apply]
      rcases t with ⟨a | a, j⟩ | a | a <;> rfl]
  have ho : ∀ ε, d'.isOut ε = d.isOut ε := fun ε => isOut_reword _ _ d ε
  -- the kept slots at a mark
  have hχmark : ∀ (c : ℕ) (m : Mark) (j : Fin 2),
      (d.slotAt (Sum.inl m) = if h : c < n then [Sum.inl (Sum.inl ⟨c, h⟩, j)] else []) →
      χ (Sum.inl m) = if h : c < n then (if h' : c ∈ cs then []
        else [Sum.inl (Sum.inl ⟨⟨c, h⟩, h'⟩, j)]) else [] := by
    intro c m j hm
    simp only [hχdef, hm]
    split_ifs with h h'
    · simp [e₂, Equiv.sumCompl, h']
    · simp [e₂, Equiv.sumCompl, h']
    · rfl
  have hlab : d.IsLabelling χ := by
    refine ⟨hd.1, ?_⟩
    rw [hχdef, ← List.filterMap_flatMap]
    rw [← Multiset.filterMap_coe, hd.isLabelling_slotAt.2]
    refine (Multiset.Nodup.ext (Multiset.Nodup.filterMap _ ?_ Finset.univ.nodup)
      Finset.univ.nodup).2 fun z => ?_
    · intro a a' b hb hb'
      apply (Equiv.sumCongr (e₂.prodCongr (Equiv.refl (Fin 2))) e₁).symm.injective
      revert hb hb'
      rcases (Equiv.sumCongr (e₂.prodCongr (Equiv.refl (Fin 2))) e₁).symm a with
        ⟨a | a, j⟩ | a | a <;>
      rcases (Equiv.sumCongr (e₂.prodCongr (Equiv.refl (Fin 2))) e₁).symm a' with
        ⟨a' | a', j'⟩ | a' | a' <;>
        intro hb hb' <;>
        simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hb' <;>
        subst hb <;> cases hb' <;> rfl
    · simp only [Finset.mem_val, Finset.mem_univ, iff_true, Multiset.mem_filterMap, true_and]
      rcases z with ⟨i, j⟩ | i
      · exact ⟨(Equiv.sumCongr (e₂.prodCongr (Equiv.refl (Fin 2))) e₁) (Sum.inl (Sum.inr i, j)),
          by simp⟩
      · exact ⟨(Equiv.sumCongr (e₂.prodCongr (Equiv.refl (Fin 2))) e₁) (Sum.inr (Sum.inr i)),
          by simp⟩
  refine value_eq_boxEval K o X (Equiv.sumCongr (Equiv.ofBijective r hrb) (Equiv.refl _))
    (Equiv.refl _) (e := d) ?_ ?_ ?_ ?_
  · exact hlab
  · rintro (c | v)
    · have h1 := hget c.1.1 c.1.2 (decide_eq_true c.2)
      rw [List.getElem?_eq_getElem c.1.2,
        List.getElem?_eq_getElem (hcimg _ c.1.2 (decide_eq_true c.2))] at h1
      refine Eq.trans ?_ (Eq.symm (?_ : _ = X.crossing d.chords[c.1.1]))
      · exact congrArg X.crossing (Option.some.inj h1)
      · exact if_neg c.2
    · change X.vertex _ _ (!d'.isOut _) (!d'.isOut _) = _
      rw [ho, ho]
      simp [e₂, BoxValues.two]
      rfl
  · intro i
    simp only [e₁, Equiv.emptySum, Equiv.refl_apply, BoxValues.one]
    exact congrArg X.cap (ho _)
  · intro m f
    symm
    have hbind : Diagram.mapWords (Mark.restrict cs (shiftDown U)) d = d.bindMarks fun x =>
        if Mark.survives cs x then [Mark.map (shiftDown U) x] else [] := by
      have hw : ∀ w : List Mark, Mark.restrict cs (shiftDown U) w = w.flatMap fun x =>
          if Mark.survives cs x then [Mark.map (shiftDown U) x] else [] := fun w => by
        unfold Mark.restrict
        induction w with
        | nil => rfl
        | cons x w ih => by_cases hx : Mark.survives cs x <;> simp [hx, ih]
      rw [funext hw]
      rfl
    refine (congrArg (fun u : Diagram Bool => u.frameWith fun x => (d'.slotAt x).map f)
      hbind).trans ?_
    rw [frameWith_bindMarks (by simp [Mark.map]) (fun x hx => by
      rcases x with (c | c) | u
      · split_ifs <;> simp [Mark.map]
        intro h
        cases h
      · split_ifs <;> simp [Mark.map]
        intro h
        cases h
      · exact absurd rfl hx)]
    refine frameWith_congr fun x hx => ?_
    have hmark : ∀ (c : ℕ) (mk' : ℕ → Mark) (j : Fin 2), (∀ k, Mark.map (shiftDown U) (mk' k) =
        mk' (shiftDown U k)) → (Mark.survives cs (mk' c) = decide (c ∉ cs)) →
        (∀ k, d.slotAt (Sum.inl (mk' k)) =
          if h : k < n then [Sum.inl (Sum.inl ⟨k, h⟩, j)] else []) →
        (∀ k, d'.slotAt (Sum.inl (mk' k)) =
          if h : k < d'.chords.length then [Sum.inl (Sum.inl ⟨k, h⟩, j)] else []) →
        mk' c ∈ d.marks → (mk' c).chord = some c →
        (((if Mark.survives cs (mk' c) then [Mark.map (shiftDown U) (mk' c)] else []).flatMap
          fun m' => (d'.slotAt (Sum.inl m')).map f) =
          ((χ (Sum.inl (mk' c))).map (Equiv.sumCongr ((Equiv.sumCongr (Equiv.ofBijective r hrb)
            (Equiv.refl _)).prodCongr (Equiv.refl _)) (Equiv.refl _))).map f) := by
      intro c mk' j h1 h2 h3 h4 h5 h6
      have hc : c < n := hd.chord_lt h5 h6
      rw [hχmark c _ j (h3 c), dif_pos hc, h2]
      by_cases h' : c ∈ cs
      · simp [h']
        rfl
      · simp only [h', not_false_eq_true, decide_true, if_true, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, h1, h4]
        exact congrArg (List.map f) ((dif_pos (hcimg c hc (decide_eq_true h'))).trans rfl)
    rcases x with m | ε
    · have hm : m ∈ d.marks ∧ m ≠ Mark.wen := by
        have := hd.sites_perm.mem_iff.1 hx
        simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
          and_false] at this
        have := List.mem_filter.1 (hd.2.mem_iff.2 (this.resolve_left fun ⟨_, h⟩ => h))
        exact ⟨this.1, of_decide_eq_true this.2⟩
      rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · exact hmark c Mark.over 0 (fun _ => rfl) (Mark.survives_over cs c) (fun _ => rfl)
          (fun _ => rfl) hm.1 rfl
      · exact hmark c Mark.under 1 (fun _ => rfl) (Mark.survives_under cs c) (fun _ => rfl)
          (fun _ => rfl) hm.1 rfl
      · exact absurd rfl hm.2
    · rcases ε with i | ⟨u, l⟩ | k
      · rfl
      · change ((d'.slotAt (Sum.inr (End.leg u l))).map f) = _
        unfold slotAt
        simp only [hχdef, slotAt]
        change (if h : u < d.vertices.length then _ else []).map f = _
        split_ifs <;> rfl
      · change ((d'.slotAt (Sum.inr (End.cap k))).map f) = _
        unfold slotAt
        simp only [hχdef, slotAt]
        change (if h : k < d.caps then _ else []).map f = _
        split_ifs <;> rfl

end ArrowSpace

end WFoamB
