import Canon.Lemmas.WFoam.RelSpan.Juxt

/-!
# The span of the relations of arrow diagrams: switch, deletion and wenjugation

The orientation switch of an edge, the deletion of a long strand and wenjugation, as operations
on formal combinations of arrow diagrams on foam skeleta, send every relation of arrow diagrams
into the linear span of the relations (`WFoamB.ArrowSpace.auxLin_switch_mem_span_arrowRel`,
`WFoamB.ArrowSpace.auxLin_delete_mem_span_arrowRel`,
`WFoamB.ArrowSpace.auxLin_wenjugate_mem_span_arrowRel`).

For the orientation switch, the diagram with a strand reversed is described strand by strand
(`WFoamB.Diagram.switch_eq_map`), so that the switch commutes with the changes of a diagram by
which the relations are stated. The sign of the switch counts the arrow ends on the reversed
strand; the terms of a relation carry the same sign, except for the relations in which an arrow
end is moved from one strand to another one, or to the other side of another arrow end, where
the signs combine to the signs of the same relation for the reversed strand.

For the deletion, the terms of a relation have a long strand with an arrow end at the given end
all together (`WFoamB.Diagram.Dead`), and are then sent to zero; otherwise the deletion removes
the long strand from each term (`WFoamB.Diagram.cutT`), and the images are the terms of the same
relation for a diagram without the long strand.
-/

namespace WFoamB

open Diagram

namespace Diagram

/-! ### Reversing the strand at an end, strand by strand -/

/-- The strand `t` reversed if it starts or stops at the end `ε`. -/
def revAt (ε : End) (t : Strand) : Strand :=
  if t.1 = ε ∨ t.2.2 = ε then (t.2.2, t.2.1.reverse, t.1) else t

/-- The strand `t` without the mark nearest to the end `ε`, if `ε` is an end of `t`. -/
def drS (ε : End) (t : Strand) : Strand :=
  if t.1 = ε then (t.1, t.2.1.tail, t.2.2)
  else if t.2.2 = ε then (t.1, t.2.1.dropLast, t.2.2) else t

/-- The word of the strand that starts or stops at the end `ε`, empty if there is none. -/
def wordAt {σ : Type} (ε : End) (d : Diagram σ) : List Mark :=
  match d.strandAt ε with
  | none => []
  | some s => s.2.1

/-- Removing a mark from a strand keeps the end where the strand starts. -/
theorem drS_fst (ε : End) (t : Strand) : (drS ε t).1 = t.1 := by
  unfold drS
  split_ifs <;> rfl

/-- Removing a mark from a strand keeps the end where the strand stops. -/
theorem drS_snd (ε : End) (t : Strand) : (drS ε t).2.2 = t.2.2 := by
  unfold drS
  split_ifs <;> rfl

/-- The strand at an end of a list of strands changed by a map that keeps the ends. -/
theorem find?_map_of_ends (g : Strand → Strand) (hg : ∀ t, (g t).1 = t.1 ∧ (g t).2.2 = t.2.2)
    (l : List Strand) (ε : End) :
    (l.map g).find? (fun s => decide (s.1 = ε ∨ s.2.2 = ε)) =
      (l.find? fun s => decide (s.1 = ε ∨ s.2.2 = ε)).map g := by
  rw [List.find?_map]
  congr 2
  funext t
  simp only [Function.comp_apply, (hg t).1, (hg t).2]

/-- The strand at an end, after a mark is put next to an end. -/
theorem strandAt_insertAt {σ : Type} (e : End) (m : Mark) (d : Diagram σ) (ε : End) :
    (insertAt e m d).strandAt ε = (d.strandAt ε).map (ArrowFlow.insS e m) :=
  find?_map_of_ends _ (fun t => ⟨ArrowFlow.insS_fst e m t, ArrowFlow.insS_snd e m t⟩) _ ε

/-- The strand at an end, after the mark next to an end is removed. -/
theorem strandAt_dropAt {σ : Type} (e : End) (d : Diagram σ) (ε : End) :
    (dropAt e d).strandAt ε = (d.strandAt ε).map (drS e) :=
  find?_map_of_ends _ (fun t => ⟨drS_fst e t, drS_snd e t⟩) _ ε

/-- The word at an end, after the words are changed. -/
theorem wordAt_reword {σ τ : Type} {φ : List Mark → List Mark} (hφ : φ [] = []) (cs : List τ)
    (d : Diagram σ) (ε : End) : wordAt ε (d.reword φ cs) = φ (wordAt ε d) := by
  unfold wordAt
  rw [strandAt_reword]
  cases d.strandAt ε with
  | none => exact hφ.symm
  | some s => rfl

/-- In a diagram whose strands have different ends, the word of a strand at an end. -/
theorem wordAt_eq {σ : Type} {d : Diagram σ} (hnd : d.strandEnds.Nodup) {t : Strand}
    (ht : t ∈ d.strands) {ε : End} (h : t.1 = ε ∨ t.2.2 = ε) : wordAt ε d = t.2.1 := by
  unfold wordAt
  cases hs : d.strandAt ε with
  | none =>
    have := List.find?_eq_none.1 hs t ht
    simp [h] at this
  | some s =>
    have hs' := ArrowFlow.strandAt_some hs
    rw [eq_of_common_end hnd ht hs'.1 h hs'.2]

/-- In a diagram with no strand at the end `ε`, no strand starts or stops there. -/
theorem not_end_of_strandAt_eq_none {σ : Type} {d : Diagram σ} {ε : End}
    (hs : d.strandAt ε = none) {t : Strand} (ht : t ∈ d.strands) : ¬ (t.1 = ε ∨ t.2.2 = ε) := by
  have := List.find?_eq_none.1 hs t ht
  simpa using this

/-- The orientation switch of a diagram whose strands have different ends reverses every
strand at the end. -/
theorem switch_eq_map {d : Diagram Unit} (hnd : d.strandEnds.Nodup) (ε : End) :
    d.switch id ε = d.setStrands (d.strands.map (revAt ε)) := by
  cases hs : d.strandAt ε with
  | none =>
    rw [ArrowFlow.switch_of_none ε hs]
    have h : d.strands.map (revAt ε) = d.strands := by
      conv_rhs => rw [← List.map_id d.strands]
      refine List.map_congr_left fun t ht => ?_
      unfold revAt
      rw [if_neg (not_end_of_strandAt_eq_none hs ht)]
      rfl
    rw [h]
    rfl
  | some s =>
    rw [ArrowFlow.switch_of_some ε hs]
    have hs' := ArrowFlow.strandAt_some hs
    have h : (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t) =
        d.strands.map (revAt ε) := by
      refine List.map_congr_left fun t ht => ?_
      unfold revAt
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, if_pos hs'.2]
      · rw [if_neg hts, if_neg fun h => hts (eq_of_common_end hnd ht hs'.1 h hs'.2)]
    rw [h]
    exact congrArg (fun cs => (d.setStrands (d.strands.map (revAt ε))).setChords cs)
      (eq_of_length_eq_unit (by simp))

/-- The orientation switch of a diagram obtained from a diagram whose strands have different
ends by a change of its strands that keeps their ends. -/
theorem switch_mk_map {d : Diagram Unit} (hnd : d.strandEnds.Nodup) (ε : End)
    (g g' : Strand → Strand) (hg : ∀ t, (g t).1 = t.1 ∧ (g t).2.2 = t.2.2)
    (h : ∀ t ∈ d.strands, revAt ε (g t) = g' (revAt ε t)) (n : ℕ) (vs : List Bool) (c : ℕ)
    (L : List (List Mark)) (cs : List Unit) :
    (mk n vs c (d.strands.map g) L cs).switch id ε =
      mk n vs c ((d.strands.map (revAt ε)).map g') L cs := by
  have hnd' : (mk n vs c (d.strands.map g) L cs).strandEnds.Nodup := by
    have e : (mk n vs c (d.strands.map g) L cs).strandEnds = d.strandEnds := by
      change List.flatMap _ (List.map g _) = List.flatMap _ _
      rw [List.flatMap_map]
      exact List.flatMap_congr fun t _ => by rw [(hg t).1, (hg t).2]
    rw [e]
    exact hnd
  rw [switch_eq_map hnd']
  change mk n vs c ((d.strands.map g).map (revAt ε)) L cs = _
  rw [List.map_map, List.map_map]
  exact congrArg (fun S => mk n vs c S L cs) (List.map_congr_left fun t ht => h t ht)

/-- Reversing a strand commutes with putting a mark next to one of its ends. -/
theorem revAt_insS (ε e : End) (m : Mark) {t : Strand} (ht : t.1 ≠ t.2.2) :
    revAt ε (ArrowFlow.insS e m t) = ArrowFlow.insS e m (revAt ε t) := by
  by_cases hε : t.1 = ε ∨ t.2.2 = ε
  · have h1 : revAt ε t = (t.2.2, t.2.1.reverse, t.1) := if_pos hε
    have h2 : revAt ε (ArrowFlow.insS e m t) = ((ArrowFlow.insS e m t).2.2,
        (ArrowFlow.insS e m t).2.1.reverse, (ArrowFlow.insS e m t).1) :=
      if_pos (by rw [ArrowFlow.insS_fst, ArrowFlow.insS_snd]; exact hε)
    rw [h1, h2]
    unfold ArrowFlow.insS
    by_cases he1 : t.1 = e
    · have he2 : ¬ t.2.2 = e := fun h => ht (he1.trans h.symm)
      simp [he1, he2]
    · by_cases he2 : t.2.2 = e
      · simp [he1, he2]
      · simp [he1, he2]
  · have h1 : revAt ε t = t := if_neg hε
    have h2 : revAt ε (ArrowFlow.insS e m t) = ArrowFlow.insS e m t :=
      if_neg (by rw [ArrowFlow.insS_fst, ArrowFlow.insS_snd]; exact hε)
    rw [h1, h2]

/-- Reversing a strand commutes with removing the mark next to one of its ends. -/
theorem revAt_drS (ε e : End) {t : Strand} (ht : t.1 ≠ t.2.2) :
    revAt ε (drS e t) = drS e (revAt ε t) := by
  by_cases hε : t.1 = ε ∨ t.2.2 = ε
  · have h1 : revAt ε t = (t.2.2, t.2.1.reverse, t.1) := if_pos hε
    have h2 : revAt ε (drS e t) = ((drS e t).2.2, (drS e t).2.1.reverse, (drS e t).1) :=
      if_pos (by rw [drS_fst, drS_snd]; exact hε)
    rw [h1, h2]
    unfold drS
    by_cases he1 : t.1 = e
    · have he2 : ¬ t.2.2 = e := fun h => ht (he1.trans h.symm)
      simp [he1, he2]
    · by_cases he2 : t.2.2 = e
      · simp [he1, he2]
      · simp [he1, he2]
  · have h1 : revAt ε t = t := if_neg hε
    have h2 : revAt ε (drS e t) = drS e t := if_neg (by rw [drS_fst, drS_snd]; exact hε)
    rw [h1, h2]

/-- The orientation switch commutes with putting a mark next to an end. -/
theorem switch_insertAt {d : Diagram Unit} (hnd : d.strandEnds.Nodup) (e : End) (m : Mark)
    (ε : End) : (insertAt e m d).switch id ε = insertAt e m (d.switch id ε) := by
  rw [switch_eq_map hnd]
  exact switch_mk_map hnd ε (ArrowFlow.insS e m) (ArrowFlow.insS e m)
    (fun t => ⟨ArrowFlow.insS_fst e m t, ArrowFlow.insS_snd e m t⟩)
    (fun t ht => revAt_insS ε e m (ends_ne_of_nodup hnd ht)) d.ends d.vertices d.caps d.loops
    d.chords

/-- The orientation switch commutes with removing the mark next to an end. -/
theorem switch_dropAt {d : Diagram Unit} (hnd : d.strandEnds.Nodup) (e : End) (ε : End) :
    (dropAt e d).switch id ε = dropAt e (d.switch id ε) := by
  rw [switch_eq_map hnd]
  exact switch_mk_map hnd ε (drS e) (drS e) (fun t => ⟨drS_fst e t, drS_snd e t⟩)
    (fun t ht => revAt_drS ε e (ends_ne_of_nodup hnd ht)) d.ends d.vertices d.caps d.loops
    d.chords

/-- The orientation switch of a diagram whose words are changed by `φ` is the orientation
switch of the diagram with its words changed by `ψ`, when `ψ` on the reversed word of a strand
at the end is the reverse of `φ` on the word, and `ψ` agrees with `φ` on the other words. -/
theorem switch_reword_of {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {ε : End}
    {φ ψ : List Mark → List Mark}
    (h1 : ∀ t ∈ d.strands, (t.1 = ε ∨ t.2.2 = ε) → ψ t.2.1.reverse = (φ t.2.1).reverse)
    (h2 : ∀ t ∈ d.strands, ¬ (t.1 = ε ∨ t.2.2 = ε) → ψ t.2.1 = φ t.2.1)
    (h3 : ∀ u ∈ d.loops, ψ u = φ u) (cs : List Unit) :
    (d.reword φ cs).switch id ε = (d.switch id ε).reword ψ cs := by
  rw [switch_eq_map hnd]
  have hl : d.loops.map φ = d.loops.map ψ := List.map_congr_left fun u hu => (h3 u hu).symm
  refine (switch_mk_map hnd ε (fun t => (t.1, φ t.2.1, t.2.2)) (fun t => (t.1, ψ t.2.1, t.2.2))
    (fun t => ⟨rfl, rfl⟩) (fun t ht => ?_) d.ends d.vertices d.caps (d.loops.map φ) cs).trans ?_
  · by_cases hε : t.1 = ε ∨ t.2.2 = ε
    · have e1 : revAt ε t = (t.2.2, t.2.1.reverse, t.1) := if_pos hε
      have e2 : revAt ε (t.1, φ t.2.1, t.2.2) = (t.2.2, (φ t.2.1).reverse, t.1) := if_pos hε
      rw [e1, e2, h1 t ht hε]
    · have e1 : revAt ε t = t := if_neg hε
      have e2 : revAt ε (t.1, φ t.2.1, t.2.2) = (t.1, φ t.2.1, t.2.2) := if_neg hε
      rw [e1, e2, h2 t ht hε]
  · rw [hl]
    rfl

/-- The orientation switch keeps the chords of an arrow diagram. -/
theorem chords_switch (d : Diagram Unit) (ε : End) : (d.switch id ε).chords = d.chords := by
  cases hs : d.strandAt ε with
  | none => rw [ArrowFlow.switch_of_none ε hs]
  | some s =>
    rw [ArrowFlow.switch_of_some ε hs]
    exact eq_of_length_eq_unit (by simp)

/-- A reversed strand has the ends of the strand. -/
theorem revAt_end_iff (ε e : End) (t : Strand) :
    ((revAt ε t).1 = e ∨ (revAt ε t).2.2 = e) ↔ (t.1 = e ∨ t.2.2 = e) := by
  unfold revAt
  split_ifs
  · exact or_comm
  · exact Iff.rfl

/-- The direction of an end of a strand after the orientation switch: it changes exactly when
the strand is reversed. -/
theorem isOut_switch {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {t₀ : Strand}
    (ht₀ : t₀ ∈ d.strands) {e : End} (he : t₀.1 = e ∨ t₀.2.2 = e) (ε : End) :
    (d.switch id ε).isOut e = if t₀.1 = ε ∨ t₀.2.2 = ε then !d.isOut e else d.isOut e := by
  have key : ∀ g : Strand → Strand,
      (∀ t, ((g t).1 = e ∨ (g t).2.2 = e) ↔ (t.1 = e ∨ t.2.2 = e)) →
      ((d.setStrands (d.strands.map g)).isOut e = true ↔ (g t₀).2.2 = e) := by
    intro g hg
    change ((d.strands.map g).find? fun s => decide (s.2.2 = e)).isSome = true ↔ _
    rw [List.find?_isSome]
    constructor
    · rintro ⟨x, hx, hxe⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have hte : t.1 = e ∨ t.2.2 = e := (hg t).1 (Or.inr (by simpa using hxe))
      rw [← eq_of_common_end hnd ht ht₀ hte he]
      simpa using hxe
    · intro h
      exact ⟨g t₀, List.mem_map_of_mem ht₀, by simpa using h⟩
  have k1 : d.isOut e = true ↔ t₀.2.2 = e := by
    have := key id fun t => Iff.rfl
    rwa [List.map_id] at this
  have k2 := key (revAt ε) (revAt_end_iff ε e)
  rw [← switch_eq_map hnd] at k2
  have hne := ends_ne_of_nodup hnd ht₀
  by_cases hε : t₀.1 = ε ∨ t₀.2.2 = ε
  · rw [if_pos hε]
    have e1 : revAt ε t₀ = (t₀.2.2, t₀.2.1.reverse, t₀.1) := if_pos hε
    rw [e1] at k2
    by_cases h : t₀.1 = e
    · have h' : d.isOut e = false := Bool.eq_false_iff.2 fun hh => hne (h.trans (k1.1 hh).symm)
      rw [k2.2 h, h']
      rfl
    · have h2 : t₀.2.2 = e := he.resolve_left h
      have h' : (d.switch id ε).isOut e = false := Bool.eq_false_iff.2 fun hh => h (k2.1 hh)
      rw [h', k1.2 h2]
      rfl
  · rw [if_neg hε]
    have e1 : revAt ε t₀ = t₀ := if_neg hε
    rw [e1] at k2
    exact Bool.eq_iff_iff.2 (k2.trans k1.symm)

/-- A mark next to an end is next to this end after the orientation switch. -/
theorem nextTo_switch {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {x : Mark} {e : End}
    (h : NextTo x e d) (ε : End) : NextTo x e (d.switch id ε) := by
  rw [switch_eq_map hnd]
  obtain ⟨s, hs, h'⟩ := h
  refine ⟨revAt ε s, List.mem_map_of_mem hs, ?_⟩
  unfold revAt
  split_ifs with hε
  · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by rw [List.getLast?_reverse]; exact h2⟩
    · exact Or.inl ⟨h1, by rw [List.head?_reverse]; exact h2⟩
  · exact h'

/-- Two diagrams that are equal as diagrams on a skeleton stay so after the orientation
switch. -/
theorem Same.switch {d d' : Diagram Unit} (hnd : d.strandEnds.Nodup)
    (hnd' : d'.strandEnds.Nodup) (h : Same d d') (ε : End) :
    Same (d.switch id ε) (d'.switch id ε) := by
  rw [switch_eq_map hnd, switch_eq_map hnd']
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

/-- The word at an end with no strand is empty. -/
theorem wordAt_eq_nil {σ : Type} {d : Diagram σ} {ε : End}
    (h : ∀ t ∈ d.strands, ¬ (t.1 = ε ∨ t.2.2 = ε)) : wordAt ε d = [] := by
  have hs : d.strandAt ε = none := List.find?_eq_none.2 fun t ht => by simpa using h t ht
  unfold wordAt
  rw [hs]

/-- Two diagrams that are equal as diagrams on a skeleton have the same word at every end. -/
theorem Same.wordAt_eq {d d' : Diagram Unit} (hnd : d.strandEnds.Nodup)
    (hnd' : d'.strandEnds.Nodup) (h : Same d d') (ε : End) : wordAt ε d' = wordAt ε d := by
  by_cases hex : ∃ t ∈ d.strands, t.1 = ε ∨ t.2.2 = ε
  · obtain ⟨t, ht, hε⟩ := hex
    rw [Diagram.wordAt_eq hnd ht hε, Diagram.wordAt_eq hnd' (h.2.2.2.2.1.mem_iff.2 ht) hε]
  · rw [wordAt_eq_nil fun t ht hε => hex ⟨t, ht, hε⟩,
      wordAt_eq_nil fun t ht hε => hex ⟨t, h.2.2.2.2.1.mem_iff.1 ht, hε⟩]

/-- The word at an end is empty, or the word of a strand at this end. -/
theorem wordAt_cases {σ : Type} (ε : End) (d : Diagram σ) :
    (d.strandAt ε = none ∧ (∀ t ∈ d.strands, ¬ (t.1 = ε ∨ t.2.2 = ε)) ∧ wordAt ε d = []) ∨
      ∃ s, d.strandAt ε = some s ∧ s ∈ d.strands ∧ (s.1 = ε ∨ s.2.2 = ε) ∧
        wordAt ε d = s.2.1 := by
  cases hs : d.strandAt ε with
  | none =>
    exact Or.inl ⟨rfl, fun t ht => not_end_of_strandAt_eq_none hs ht, by unfold wordAt; rw [hs]⟩
  | some s =>
    exact Or.inr ⟨s, rfl, (ArrowFlow.strandAt_some hs).1, (ArrowFlow.strandAt_some hs).2,
      by unfold wordAt; rw [hs]⟩

/-- In a valid diagram an arrow end on the strand at an end lies on no other strand and on no
closed component. -/
theorem Valid.not_mem_of_mem_wordAt {d : Diagram Unit} (hd : d.Valid) {x : Mark}
    (hx : x ≠ Mark.wen) {ε : End} (h : x ∈ wordAt ε d) :
    (∀ t ∈ d.strands, ¬ (t.1 = ε ∨ t.2.2 = ε) → x ∉ t.2.1) ∧ ∀ u ∈ d.loops, x ∉ u := by
  rcases wordAt_cases ε d with ⟨-, -, e⟩ | ⟨s, -, hs, hε, e⟩
  · rw [e] at h
    exact absurd h List.not_mem_nil
  · rw [e] at h
    have hp : d.marks.Perm (s.2.1 ++ marksOf (d.strands.erase s) d.loops) :=
      marksOf_perm (List.perm_cons_erase hs) d.loops
    have hc := ArrowFlow.count_marks_of_valid hd hx (hp.symm.subset (List.mem_append_left _ h))
    rw [hp.count_eq, List.count_append] at hc
    have h0 : x ∉ marksOf (d.strands.erase s) d.loops := by
      intro hm
      have h1 := List.count_pos_iff.2 h
      have h2 := List.count_pos_iff.2 hm
      omega
    refine ⟨fun t ht hnε hxt => h0 ?_, fun u hu hxu => h0 ?_⟩
    · have hts : t ≠ s := fun e' => hnε (e' ▸ hε)
      exact List.mem_flatten.2 ⟨t.2.1, List.mem_append_left _
        (List.mem_map_of_mem ((List.mem_erase_of_ne hts).2 ht)), hxt⟩
    · exact List.mem_flatten.2 ⟨u, List.mem_append_right _ hu, hxu⟩

/-- In a valid diagram an arrow end occurs at most once on the strand at an end. -/
theorem Valid.count_wordAt_le_one {d : Diagram Unit} (hd : d.Valid) {x : Mark}
    (hx : x ≠ Mark.wen) (ε : End) : (wordAt ε d).count x ≤ 1 := by
  rcases wordAt_cases ε d with ⟨-, -, e⟩ | ⟨s, -, hs, -, e⟩
  · rw [e]
    exact Nat.zero_le _
  · rw [e]
    exact hd.count_le_one (List.mem_append_left _ (List.mem_map_of_mem hs)) hx

/-- The orientation switch of a diagram whose words are changed by `φ`, with its words then
changed by `χ`, is the orientation switch of the diagram with its words changed by `ψ`, when
`χ` on the reverse of `φ` of the word of a strand at the end is `ψ` on the reversed word, and
`χ` after `φ` agrees with `ψ` on the other words. -/
theorem reword_switch_reword {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {ε : End}
    {φ χ ψ : List Mark → List Mark}
    (h1 : ∀ t ∈ d.strands, (t.1 = ε ∨ t.2.2 = ε) → χ (φ t.2.1).reverse = ψ t.2.1.reverse)
    (h2 : ∀ t ∈ d.strands, ¬ (t.1 = ε ∨ t.2.2 = ε) → χ (φ t.2.1) = ψ t.2.1)
    (h3 : ∀ u ∈ d.loops, χ (φ u) = ψ u) (cs cs' : List Unit) :
    ((d.reword φ cs).switch id ε).reword χ cs' = (d.switch id ε).reword ψ cs' := by
  rw [switch_eq_map hnd, switch_eq_map (d := d.reword φ cs) (by rw [strandEnds_reword]; exact hnd)]
  have hl : (d.loops.map φ).map χ = d.loops.map ψ := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu => h3 u hu
  have hst : (((d.strands.map fun t : Strand => (t.1, φ t.2.1, t.2.2)).map (revAt ε)).map
      fun t : Strand => (t.1, χ t.2.1, t.2.2)) =
      (d.strands.map (revAt ε)).map fun t : Strand => (t.1, ψ t.2.1, t.2.2) := by
    rw [List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply]
    by_cases hε : t.1 = ε ∨ t.2.2 = ε
    · have e1 : revAt ε t = (t.2.2, t.2.1.reverse, t.1) := if_pos hε
      have e2 : revAt ε (t.1, φ t.2.1, t.2.2) = (t.2.2, (φ t.2.1).reverse, t.1) := if_pos hε
      rw [e1, e2, h1 t ht hε]
    · have e1 : revAt ε t = t := if_neg hε
      have e2 : revAt ε (t.1, φ t.2.1, t.2.2) = (t.1, φ t.2.1, t.2.2) := if_neg hε
      rw [e1, e2, h2 t ht hε]
  change mk d.ends d.vertices d.caps (((d.strands.map fun t : Strand =>
    (t.1, φ t.2.1, t.2.2)).map (revAt ε)).map fun t : Strand => (t.1, χ t.2.1, t.2.2))
    ((d.loops.map φ).map χ) cs' = mk d.ends d.vertices d.caps ((d.strands.map (revAt ε)).map
      fun t : Strand => (t.1, ψ t.2.1, t.2.2)) (d.loops.map ψ) cs'
  rw [hl, hst]

/-- The reversed word of a strand at the end is a word of the diagram after the orientation
switch. -/
theorem reverse_mem_words_switch {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {t : Strand}
    (ht : t ∈ d.strands) {ε : End} (hε : t.1 = ε ∨ t.2.2 = ε) :
    t.2.1.reverse ∈ (d.switch id ε).words := by
  rw [switch_eq_map hnd]
  refine List.mem_append_left _ (List.mem_map.2 ⟨revAt ε t, List.mem_map_of_mem ht, ?_⟩)
  have e1 : revAt ε t = (t.2.2, t.2.1.reverse, t.1) := if_pos hε
  rw [e1]

/-- The word of a strand that is not at the end is a word of the diagram after the orientation
switch. -/
theorem mem_words_switch {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {t : Strand}
    (ht : t ∈ d.strands) {ε : End} (hε : ¬ (t.1 = ε ∨ t.2.2 = ε)) :
    t.2.1 ∈ (d.switch id ε).words := by
  rw [switch_eq_map hnd]
  refine List.mem_append_left _ (List.mem_map.2 ⟨revAt ε t, List.mem_map_of_mem ht, ?_⟩)
  have e1 : revAt ε t = t := if_neg hε
  rw [e1]

/-- A closed component is a word of the diagram after the orientation switch. -/
theorem mem_words_switch_of_mem_loops {d : Diagram Unit} (hnd : d.strandEnds.Nodup)
    {u : List Mark} (hu : u ∈ d.loops) (ε : End) : u ∈ (d.switch id ε).words := by
  rw [switch_eq_map hnd]
  exact List.mem_append_right _ hu

/-- The orientation switch keeps the vertices. -/
theorem vertices_switch {d : Diagram Unit} (hnd : d.strandEnds.Nodup) (ε : End) :
    (d.switch id ε).vertices = d.vertices := by
  rw [switch_eq_map hnd]
  rfl

/-- The orientation switch keeps the caps. -/
theorem caps_switch {d : Diagram Unit} (hnd : d.strandEnds.Nodup) (ε : End) :
    (d.switch id ε).caps = d.caps := by
  rw [switch_eq_map hnd]
  rfl

/-- An arrow end of a valid diagram is a mark of every valid diagram with as many arrows. -/
theorem mem_marks_of_valid {d D : Diagram Unit} (hd : d.Valid) (hD : D.Valid)
    (hn : D.chords.length = d.chords.length) {m : Mark} (hm : m ∈ d.marks)
    (hw : m ≠ Mark.wen) : m ∈ D.marks := by
  rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · exact ArrowFlow.over_mem_marks hD (hn ▸ hd.chord_lt hm rfl)
  · exact ArrowFlow.under_mem_marks hD (hn ▸ hd.chord_lt hm rfl)
  · exact absurd rfl hw

/-! ### Words and the orientation switch -/

/-- The letters that replace a mark when an arrow end is moved before another one, reversed,
are those that replace it when the arrow end is moved after the other one. -/
theorem reverse_reF (m m' : Mark) (b : Bool) (x : Mark) :
    (ArrowFlow.reF m m' b x).reverse = ArrowFlow.reF m m' (!b) x := by
  unfold ArrowFlow.reF
  by_cases h1 : x = m
  · simp [h1]
  · by_cases h2 : x = m'
    · subst h2
      cases b <;> simp [h1]
    · simp [h1, h2]

/-- Moving an arrow end before another one and reversing the word moves it after the other
one in the reversed word. -/
theorem reverse_flatMap_reF (m m' : Mark) (b : Bool) (w : List Mark) :
    (w.flatMap (ArrowFlow.reF m m' b)).reverse = w.reverse.flatMap (ArrowFlow.reF m m' (!b)) := by
  rw [List.reverse_flatMap]
  exact List.flatMap_congr fun x _ => reverse_reF m m' b x

/-- On a word without the mark `m'`, moving an arrow end before `m'` or after it gives the
same word. -/
theorem flatMap_reF_congr {m m' : Mark} {w : List Mark} (h : m' ∉ w) (b b' : Bool) :
    w.flatMap (ArrowFlow.reF m m' b) = w.flatMap (ArrowFlow.reF m m' b') := by
  refine List.flatMap_congr fun x hx => ?_
  have hne : x ≠ m' := fun e => h (e ▸ hx)
  unfold ArrowFlow.reF
  rw [if_neg hne, if_neg hne]

/-- The number of arrow ends of a word in which an arrow end is moved next to another one. -/
theorem countP_flatMap_reF {m m' : Mark} (hne : m ≠ m') (hm : m ≠ Mark.wen)
    (hm' : m' ≠ Mark.wen) (b : Bool) (w : List Mark) :
    (w.flatMap (ArrowFlow.reF m m' b)).countP ArrowOp.isArrowEnd =
      (w.flatMap (ArrowFlow.rmF m)).countP ArrowOp.isArrowEnd + w.count m' := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append, ih,
      List.count_cons]
    have hx : (ArrowFlow.reF m m' b x).countP ArrowOp.isArrowEnd =
        (ArrowFlow.rmF m x).countP ArrowOp.isArrowEnd + if x == m' then 1 else 0 := by
      unfold ArrowFlow.reF ArrowFlow.rmF
      by_cases h1 : x = m
      · simp [h1, hne]
      · by_cases h2 : x = m'
        · subst h2
          cases b <;> simp [h1, ArrowOp.isArrowEnd, hm, hm']
        · simp [h1, h2]
    omega

/-- Removing a mark from a word commutes with reversing the word. -/
theorem flatMap_rmF_reverse (m : Mark) (w : List Mark) :
    w.reverse.flatMap (ArrowFlow.rmF m) = (w.flatMap (ArrowFlow.rmF m)).reverse := by
  rw [ArrowFlow.flatMap_rmF, ArrowFlow.flatMap_rmF, List.filter_reverse]

/-- The orientation switch of a valid diagram in which an arrow end is moved next to another
one: the arrow end is moved to the other side of the other one when this one lies on the
reversed strand. -/
theorem switch_reattach {d : Diagram Unit} (hd : d.Valid) (m : Mark) {m' : Mark}
    (hm' : m' ≠ Mark.wen) (b : Bool) (ε : End) :
    (ArrowRel.reattach d m m' b).switch id ε =
      ArrowRel.reattach (d.switch id ε) m m' (if m' ∈ wordAt ε d then !b else b) := by
  have hnd := HasSkeleton.nodup_strandEnds hd.1
  rw [ArrowFlow.reattach_eq, ArrowFlow.reattach_eq, bindMarks_eq_reword, bindMarks_eq_reword,
    chords_switch]
  refine switch_reword_of hnd (fun t ht hε => ?_) (fun t ht hε => ?_) (fun u hu => ?_) d.chords
  · have hw := wordAt_eq hnd ht hε
    rw [reverse_flatMap_reF]
    split_ifs with hmem
    · rfl
    · exact flatMap_reF_congr (by rw [hw] at hmem; simpa using hmem) _ _
  · split_ifs with hmem
    · exact flatMap_reF_congr ((hd.not_mem_of_mem_wordAt hm' hmem).1 t ht hε) _ _
    · rfl
  · split_ifs with hmem
    · exact flatMap_reF_congr ((hd.not_mem_of_mem_wordAt hm' hmem).2 u hu) _ _
    · rfl

/-- The orientation switch commutes with taking an arrow end from its place and putting it
next to an end of the skeleton. -/
theorem switch_insertAt_rmF {d : Diagram Unit} (hd : d.Valid) (e : End) (m : Mark) (ε : End) :
    (insertAt e m (d.bindMarks (ArrowFlow.rmF m))).switch id ε =
      insertAt e m ((d.switch id ε).bindMarks (ArrowFlow.rmF m)) := by
  have hnd : (d.bindMarks (ArrowFlow.rmF m)).strandEnds.Nodup := by
    rw [strandEnds_bindMarks]
    exact HasSkeleton.nodup_strandEnds hd.1
  rw [switch_insertAt hnd, bindMarks_eq_reword, bindMarks_eq_reword, chords_switch,
    switch_reword hd.1 _ (flatMap_rmF_reverse m) d.chords ε]

/-- The number of arrow ends of a strand on which an arrow end is put next to one of its
ends. -/
theorem countP_insS {e : End} {m : Mark} (hm : m ≠ Mark.wen) {s : Strand}
    (h : s.1 = e ∨ s.2.2 = e) :
    (ArrowFlow.insS e m s).2.1.countP ArrowOp.isArrowEnd =
      s.2.1.countP ArrowOp.isArrowEnd + 1 := by
  rw [(ArrowFlow.insS_perm m h).countP_eq,
    List.countP_cons_of_pos (by simpa [ArrowOp.isArrowEnd] using hm)]

/-- The number of arrow ends on the strand at an end, after an arrow end is put next to an end
`e` of the skeleton: one more if the two ends are the ends of one strand. -/
theorem countP_wordAt_insertAt {X : Diagram Unit} (hnd : X.strandEnds.Nodup) {e : End}
    {t₀ : Strand} (ht₀ : t₀ ∈ X.strands) (he : t₀.1 = e ∨ t₀.2.2 = e) {m : Mark}
    (hm : m ≠ Mark.wen) (ε : End) :
    (wordAt ε (insertAt e m X)).countP ArrowOp.isArrowEnd =
      (wordAt ε X).countP ArrowOp.isArrowEnd + if t₀.1 = ε ∨ t₀.2.2 = ε then 1 else 0 := by
  rcases wordAt_cases ε X with ⟨hs, hno, e0⟩ | ⟨s, hs, hsm, hsε, e0⟩
  · have e1 : wordAt ε (insertAt e m X) = [] := by
      unfold wordAt
      rw [strandAt_insertAt, hs]
      rfl
    rw [e1, e0, if_neg (hno t₀ ht₀)]
    rfl
  · have e1 : wordAt ε (insertAt e m X) = (ArrowFlow.insS e m s).2.1 := by
      unfold wordAt
      rw [strandAt_insertAt, hs]
      rfl
    rw [e1, e0]
    by_cases hε : t₀.1 = ε ∨ t₀.2.2 = ε
    · rw [if_pos hε, eq_of_common_end hnd hsm ht₀ hsε hε, countP_insS hm he]
    · have hse : ¬ (s.1 = e ∨ s.2.2 = e) := fun h =>
        hε (eq_of_common_end hnd hsm ht₀ h he ▸ hsε)
      rw [if_neg hε, ArrowFlow.insS_of_ne m (fun h => hse (Or.inl h)) fun h => hse (Or.inr h)]
      rfl

/-- The number of arrow ends on the strand at an end does not change when a wen next to an
end of the skeleton is removed. -/
theorem countP_wordAt_dropAt {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {e : End}
    (h : NextTo Mark.wen e d) (ε : End) :
    (wordAt ε (dropAt e d)).countP ArrowOp.isArrowEnd =
      (wordAt ε d).countP ArrowOp.isArrowEnd := by
  obtain ⟨s₀, hs₀, h'⟩ := h
  rcases wordAt_cases ε d with ⟨hs, -, e0⟩ | ⟨s, hs, hsm, hsε, e0⟩
  · have e1 : wordAt ε (dropAt e d) = [] := by
      unfold wordAt
      rw [strandAt_dropAt, hs]
      rfl
    rw [e1, e0]
  · have e1 : wordAt ε (dropAt e d) = (drS e s).2.1 := by
      unfold wordAt
      rw [strandAt_dropAt, hs]
      rfl
    rw [e1, e0]
    by_cases hse : s.1 = e ∨ s.2.2 = e
    · have hss : s = s₀ := eq_of_common_end hnd hsm hs₀ hse (h'.imp And.left And.left)
      subst hss
      have hne := ends_ne_of_nodup hnd hsm
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e2 : drS e s = (s.1, s.2.1.tail, s.2.2) := if_pos h1
        rw [e2]
        cases hw : s.2.1 with
        | nil => rw [hw] at h2; simp at h2
        | cons x w' =>
          rw [hw] at h2
          simp only [List.head?_cons, Option.some.injEq] at h2
          rw [h2]
          rfl
      · have e2 : drS e s = (s.1, s.2.1.dropLast, s.2.2) := by
          unfold drS
          rw [if_neg fun h => hne (h.trans h1.symm), if_pos h1]
        rw [e2]
        obtain ⟨w', hw'⟩ := Mark.exists_eq_append_wen h2
        rw [hw', List.dropLast_concat, List.countP_append]
        rfl
    · have e2 : drS e s = s := by
        unfold drS
        rw [if_neg fun h => hse (Or.inl h), if_neg fun h => hse (Or.inr h)]
      rw [e2]

/-- The orientation switch commutes with a change of the marks. -/
theorem switch_mapMarks {d : Diagram Unit} (hd : d.Valid) (g : Mark → Mark) (ε : End) :
    (d.mapMarks g).switch id ε = (d.switch id ε).mapMarks g := by
  rw [mapMarks_eq_reword, mapMarks_eq_reword, chords_switch]
  exact switch_reword hd.1 _ (fun _ => List.map_reverse) d.chords ε

/-- The orientation switch commutes with a change of the types of the vertices. -/
theorem switch_setVertices (d : Diagram Unit) (vs : List Bool) (ε : End) :
    (d.setVertices vs).switch id ε = (d.switch id ε).setVertices vs := by
  cases hs : d.strandAt ε with
  | none =>
    rw [ArrowFlow.switch_of_none ε hs, ArrowFlow.switch_of_none ε (d := d.setVertices vs) hs]
  | some s =>
    rw [ArrowFlow.switch_of_some ε hs, ArrowFlow.switch_of_some ε (d := d.setVertices vs) hs]
    rfl

/-- Removing the first two neighbouring wens of a word does not change the reversed word with
its wens cancelled. -/
theorem _root_.WFoamB.Mark.cancelWens_reverse_dropWens (w : List Mark) :
    Mark.cancelWens (dropWens w).reverse = Mark.cancelWens w.reverse := by
  rcases OneArrow.dropWens_cases w with e | ⟨p, r, hw, e⟩
  · rw [e]
  · have e1 : (p ++ Mark.wen :: Mark.wen :: r).reverse =
        r.reverse ++ Mark.wen :: Mark.wen :: p.reverse := by simp
    rw [e, hw, e1, List.reverse_append]
    exact (Mark.cancelWensAux_append_wen_wen r.reverse false p.reverse).symm

/-- The orientation switch of a valid diagram in which a wen stands immediately before an
arrow end `y`, and of the diagram with the wen moved after `y`: after the switch the wen stands
immediately before `y` in one of the two diagrams, and the other one is this diagram with the
wen moved after `y`. -/
theorem switch_swapAdj {d : Diagram Unit} (hd : d.Valid) {y : Mark} (hy : y ≠ Mark.wen)
    (hb : Before Mark.wen y d) (ε : End) :
    (Before Mark.wen y (d.switch id ε) ∧ (d.mapWords (swapAdj Mark.wen y)).switch id ε =
        (d.switch id ε).mapWords (swapAdj Mark.wen y)) ∨
      (Before Mark.wen y ((d.mapWords (swapAdj Mark.wen y)).switch id ε) ∧
        ((d.mapWords (swapAdj Mark.wen y)).switch id ε).mapWords (swapAdj Mark.wen y) =
          d.switch id ε) := by
  have hnd := HasSkeleton.nodup_strandEnds hd.1
  obtain ⟨u, hu, hin⟩ := hb
  have hyu : y ∈ u := hin.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  by_cases hyw : y ∈ wordAt ε d
  · right
    have hnot := hd.not_mem_of_mem_wordAt hy hyw
    rcases wordAt_cases ε d with ⟨-, -, e0⟩ | ⟨s, -, hsm, hsε, e0⟩
    · rw [e0] at hyw
      exact absurd hyw List.not_mem_nil
    · rw [e0] at hyw
      have hsw : s.2.1 ∈ d.words :=
        List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Strand => t.2.1) hsm)
      have hus : u = s.2.1 := hd.eq_of_mem_words hu hsw hy hyu hyw
      obtain ⟨p, r, hpr⟩ := hin
      have hw : s.2.1 = p ++ Mark.wen :: y :: r := by
        rw [← hus, ← hpr]
        simp
      have hc := hd.count_le_one hsw hy
      rw [hw, List.count_append, List.count_cons_of_ne (Ne.symm hy), List.count_cons_self]
        at hc
      have hyp : y ∉ p := fun h => by
        have := List.count_pos_iff.2 h
        omega
      have hyr : y ∉ r := fun h => by
        have := List.count_pos_iff.2 h
        omega
      have hsa : swapAdj Mark.wen y s.2.1 = p ++ y :: Mark.wen :: r := by
        rw [hw]
        exact Mark.swapAdj_append_of_not_mem p hyp r
      have hrev : (p ++ y :: Mark.wen :: r).reverse = r.reverse ++ Mark.wen :: y :: p.reverse := by
        simp
      refine ⟨⟨(swapAdj Mark.wen y s.2.1).reverse, ?_, ?_⟩, ?_⟩
      · exact reverse_mem_words_switch (d := d.mapWords (swapAdj Mark.wen y))
          (by rw [mapWords_eq_reword, strandEnds_reword]; exact hnd)
          (t := (s.1, swapAdj Mark.wen y s.2.1, s.2.2))
          (List.mem_map_of_mem (f := fun t : Strand => (t.1, swapAdj Mark.wen y t.2.1, t.2.2)) hsm)
          hsε
      · rw [hsa, hrev]
        exact ⟨r.reverse, p.reverse, by simp⟩
      · rw [mapWords_eq_reword, mapWords_eq_reword, chords_switch]
        change ((d.reword (swapAdj Mark.wen y) d.chords).switch id ε).reword
          (swapAdj Mark.wen y) d.chords = _
        rw [reword_switch_reword hnd (ψ := id) ?_ ?_ ?_ d.chords d.chords]
        · rw [← chords_switch d ε, ← mapWords_eq_reword]
          exact mapWords_eq_self fun _ _ => rfl
        · intro t ht hε
          have hts : t = s := eq_of_common_end hnd ht hsm hε hsε
          subst hts
          rw [hsa, hrev, Mark.swapAdj_append_of_not_mem _ (by simpa using hyr), hw]
          simp
        · intro t ht hε
          have := hnot.1 t ht hε
          rw [ArrowFlow.swapAdj_of_not_mem _ _ _ this, ArrowFlow.swapAdj_of_not_mem _ _ _ this]
          rfl
        · intro u' hu'
          have := hnot.2 u' hu'
          rw [ArrowFlow.swapAdj_of_not_mem _ _ _ this, ArrowFlow.swapAdj_of_not_mem _ _ _ this]
          rfl
  · left
    refine ⟨⟨u, ?_, hin⟩, ?_⟩
    · rcases List.mem_append.1 hu with hu' | hu'
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu'
        refine mem_words_switch hnd ht fun hε => hyw ?_
        rw [wordAt_eq hnd ht hε]
        exact hyu
      · exact mem_words_switch_of_mem_loops hnd hu' ε
    · rw [mapWords_eq_reword, mapWords_eq_reword, chords_switch]
      refine switch_reword_of hnd (fun t ht hε => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl) d.chords
      have hyt : y ∉ t.2.1 := by
        rw [← wordAt_eq hnd ht hε]
        exact hyw
      rw [ArrowFlow.swapAdj_of_not_mem _ _ _ hyt,
        ArrowFlow.swapAdj_of_not_mem _ _ _ (by simpa using hyt)]

/-- Moving a wen across a neighbouring mark does not change the number of arrow ends on the
strand at an end. -/
theorem countP_wordAt_swapAdj (d : Diagram Unit) (x y : Mark) (ε : End) :
    (wordAt ε (d.mapWords (swapAdj x y))).countP ArrowOp.isArrowEnd =
      (wordAt ε d).countP ArrowOp.isArrowEnd := by
  rw [mapWords_eq_reword, wordAt_reword rfl]
  exact (swapAdj_perm x y _).countP_eq _

/-! ### Removing the long strand at an end, strand by strand -/

/-- The numbers of the two tangle ends of an edge that starts and stops at tangle ends. -/
def longEnds : End → End → Option (ℕ × ℕ)
  | End.tangle i, End.tangle j => some (i, j)
  | _, _ => none

/-- The numbers of the tangle ends where the strand at the end `ε` starts and stops, when it
is a long strand. -/
def longAt {σ : Type} (ε : End) (d : Diagram σ) : Option (ℕ × ℕ) :=
  (d.strandAt ε).bind fun s => longEnds s.1 s.2.2

/-- The diagram without its strands at the end `ε`, the tangle ends being renumbered as after
the removal of the tangle ends `i` and `j`. -/
def cutAt {σ : Type} (ε : End) (i j : ℕ) (d : Diagram σ) : Diagram σ :=
  ((d.setStrands (d.strands.filter fun t => ¬ (t.1 = ε ∨ t.2.2 = ε))).mapEnds
    (ArrowFlow.cSh i j)).setEnds (d.ends - 2)

/-- The diagram without its strand at the end `ε` when this is a long strand, and the diagram
itself otherwise. -/
def cutT {σ : Type} (ε : End) (d : Diagram σ) : Diagram σ :=
  match longAt ε d with
  | none => d
  | some p => cutAt ε p.1 p.2 d

/-- The strand at an end with a long strand. -/
theorem strandAt_of_longAt {σ : Type} {ε : End} {d : Diagram σ} {i j : ℕ}
    (h : longAt ε d = some (i, j)) :
    ∃ w, d.strandAt ε = some (End.tangle i, w, End.tangle j) := by
  unfold longAt at h
  cases hs : d.strandAt ε with
  | none =>
    rw [hs] at h
    cases h
  | some s =>
    obtain ⟨a, w, b⟩ := s
    rw [hs] at h
    rcases a with i' | a <;> rcases b with j' | b
    · cases h
      exact ⟨w, rfl⟩
    · cases h
    · cases h
    · cases h

/-- A diagram with a strand from a tangle end to a tangle end at the end `ε` has a long strand
there. -/
theorem longAt_of_strandAt {σ : Type} {ε : End} {d : Diagram σ} {i j : ℕ} {w : List Mark}
    (h : d.strandAt ε = some (End.tangle i, w, End.tangle j)) : longAt ε d = some (i, j) := by
  unfold longAt
  rw [h]
  rfl

/-- The long strand at an end depends only on the ends of the strand there. -/
theorem longAt_congr {σ τ : Type} {ε : End} {d : Diagram σ} {d' : Diagram τ} (g : Strand → Strand)
    (hg : ∀ t, (g t).1 = t.1 ∧ (g t).2.2 = t.2.2) (h : d'.strandAt ε = (d.strandAt ε).map g) :
    longAt ε d' = longAt ε d := by
  unfold longAt
  rw [h]
  cases d.strandAt ε with
  | none => rfl
  | some s =>
    change longEnds (g s).1 (g s).2.2 = longEnds s.1 s.2.2
    rw [(hg s).1, (hg s).2]

/-- The long strand at an end, after the words are changed. -/
theorem longAt_reword {σ τ : Type} (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ)
    (ε : End) : longAt ε (d.reword φ cs) = longAt ε d :=
  longAt_congr (fun t => (t.1, φ t.2.1, t.2.2)) (fun _ => ⟨rfl, rfl⟩) (strandAt_reword φ cs d ε)

/-- The long strand at an end, after a mark is put next to an end. -/
theorem longAt_insertAt {σ : Type} (e : End) (m : Mark) (d : Diagram σ) (ε : End) :
    longAt ε (insertAt e m d) = longAt ε d :=
  longAt_congr _ (fun t => ⟨ArrowFlow.insS_fst e m t, ArrowFlow.insS_snd e m t⟩)
    (strandAt_insertAt e m d ε)

/-- The long strand at an end, after the mark next to an end is removed. -/
theorem longAt_dropAt {σ : Type} (e : End) (d : Diagram σ) (ε : End) :
    longAt ε (dropAt e d) = longAt ε d :=
  longAt_congr _ (fun t => ⟨drS_fst e t, drS_snd e t⟩) (strandAt_dropAt e d ε)

/-- The renumbering of the tangle ends fixes the legs of the vertices and the caps, and sends
no tangle end to one of them. -/
theorem cSh_eq_iff (i j : ℕ) {e : End} (he : ∀ k, e ≠ End.tangle k) (x : End) :
    ArrowFlow.cSh i j x = e ↔ x = e := by
  rcases x with k | (⟨v, l⟩ | c)
  · exact ⟨fun h => absurd h.symm (he _), fun h => absurd h.symm (he _)⟩
  · exact Iff.rfl
  · exact Iff.rfl

/-- The legs of the vertices are not tangle ends. -/
theorem leg_ne_tangle (v : ℕ) (l : Leg) (k : ℕ) : End.leg v l ≠ End.tangle k :=
  Sum.inr_ne_inl

/-- The caps are not tangle ends. -/
theorem cap_ne_tangle (c k : ℕ) : End.cap c ≠ End.tangle k :=
  Sum.inr_ne_inl

/-- The removal of the strands at an end from a diagram obtained from another one by a change
of its strands that keeps their ends. -/
theorem cutAt_mk_map {σ τ : Type} (d : Diagram σ) (ε : End) (i j : ℕ) (g g' : Strand → Strand)
    (hg : ∀ t, (g t).1 = t.1 ∧ (g t).2.2 = t.2.2)
    (h : ∀ t ∈ d.strands, ¬ (t.1 = ε ∨ t.2.2 = ε) →
      (ArrowFlow.cSh i j (g t).1, (g t).2.1, ArrowFlow.cSh i j (g t).2.2) =
        g' (ArrowFlow.cSh i j t.1, t.2.1, ArrowFlow.cSh i j t.2.2))
    (n : ℕ) (vs : List Bool) (c : ℕ) (L : List (List Mark)) (cs : List τ) :
    cutAt ε i j (mk n vs c (d.strands.map g) L cs) =
      mk (n - 2) vs c (((d.strands.filter fun t => ¬ (t.1 = ε ∨ t.2.2 = ε)).map
        fun t => (ArrowFlow.cSh i j t.1, t.2.1, ArrowFlow.cSh i j t.2.2)).map g') L cs := by
  have hf : ((d.strands.map g).filter fun t => decide (¬ (t.1 = ε ∨ t.2.2 = ε))) =
      (d.strands.filter fun t => decide (¬ (t.1 = ε ∨ t.2.2 = ε))).map g := by
    rw [List.filter_map]
    congr 2
    funext t
    simp only [Function.comp_apply, (hg t).1, (hg t).2]
  change mk (n - 2) vs c (((d.strands.map g).filter fun t =>
    decide (¬ (t.1 = ε ∨ t.2.2 = ε))).map
      fun t => (ArrowFlow.cSh i j t.1, t.2.1, ArrowFlow.cSh i j t.2.2)) L cs = _
  rw [hf, List.map_map, List.map_map]
  refine congrArg (fun S => mk (n - 2) vs c S L cs) (List.map_congr_left fun t ht => ?_)
  have ht' := List.mem_filter.1 ht
  exact h t ht'.1 (by simpa using ht'.2)

/-- The removal of the long strand at an end commutes with a change of the words. -/
theorem cutT_reword {σ τ : Type} (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ)
    (ε : End) : cutT ε (d.reword φ cs) = (cutT ε d).reword φ cs := by
  unfold cutT
  rw [longAt_reword]
  cases longAt ε d with
  | none => rfl
  | some p =>
    exact cutAt_mk_map d ε p.1 p.2 (fun t => (t.1, φ t.2.1, t.2.2)) (fun t => (t.1, φ t.2.1, t.2.2))
      (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl) d.ends d.vertices d.caps (d.loops.map φ) cs

/-- The removal of the long strand at an end commutes with putting a mark next to a leg of a
vertex or a cap. -/
theorem cutT_insertAt {σ : Type} {e : End} (he : ∀ k, e ≠ End.tangle k) (m : Mark)
    (d : Diagram σ) (ε : End) : cutT ε (insertAt e m d) = insertAt e m (cutT ε d) := by
  unfold cutT
  rw [longAt_insertAt]
  cases longAt ε d with
  | none => rfl
  | some p =>
    refine cutAt_mk_map d ε p.1 p.2 (ArrowFlow.insS e m) (ArrowFlow.insS e m)
      (fun t => ⟨ArrowFlow.insS_fst e m t, ArrowFlow.insS_snd e m t⟩) (fun t _ _ => ?_)
      d.ends d.vertices d.caps d.loops d.chords
    unfold ArrowFlow.insS
    simp only [cSh_eq_iff p.1 p.2 he]
    split_ifs <;> rfl

/-- The removal of the long strand at an end commutes with removing the mark next to a leg of
a vertex or a cap. -/
theorem cutT_dropAt {σ : Type} {e : End} (he : ∀ k, e ≠ End.tangle k) (d : Diagram σ)
    (ε : End) : cutT ε (dropAt e d) = dropAt e (cutT ε d) := by
  unfold cutT
  rw [longAt_dropAt]
  cases longAt ε d with
  | none => rfl
  | some p =>
    refine cutAt_mk_map d ε p.1 p.2 (drS e) (drS e) (fun t => ⟨drS_fst e t, drS_snd e t⟩)
      (fun t _ _ => ?_) d.ends d.vertices d.caps d.loops d.chords
    unfold drS
    simp only [cSh_eq_iff p.1 p.2 he]
    split_ifs <;> rfl

/-- The removal of the long strand at an end commutes with a change of the types of the
vertices. -/
theorem cutT_setVertices {σ : Type} (d : Diagram σ) (vs : List Bool) (ε : End) :
    cutT ε (d.setVertices vs) = (cutT ε d).setVertices vs := by
  unfold cutT
  change (match longAt ε d with
    | none => d.setVertices vs
    | some p => cutAt ε p.1 p.2 (d.setVertices vs)) = _
  cases longAt ε d with
  | none => rfl
  | some p => rfl

/-- The removal of the long strand at an end keeps the chords. -/
theorem chords_cutT {σ : Type} (d : Diagram σ) (ε : End) : (cutT ε d).chords = d.chords := by
  unfold cutT
  cases longAt ε d with
  | none => rfl
  | some p => rfl

/-- The removal of the long strand at an end keeps the vertices. -/
theorem vertices_cutT {σ : Type} (d : Diagram σ) (ε : End) :
    (cutT ε d).vertices = d.vertices := by
  unfold cutT
  cases longAt ε d with
  | none => rfl
  | some p => rfl

/-- The removal of the long strand at an end keeps the caps. -/
theorem caps_cutT {σ : Type} (d : Diagram σ) (ε : End) : (cutT ε d).caps = d.caps := by
  unfold cutT
  cases longAt ε d with
  | none => rfl
  | some p => rfl

/-- The strands of a diagram without its long strand at an end. -/
theorem strands_cutAt {σ : Type} (ε : End) (i j : ℕ) (d : Diagram σ) :
    (cutAt ε i j d).strands = (d.strands.filter fun t => ¬ (t.1 = ε ∨ t.2.2 = ε)).map
      fun t => (ArrowFlow.cSh i j t.1, t.2.1, ArrowFlow.cSh i j t.2.2) := rfl

/-- In a diagram whose strands have different ends and which has a long strand at the end
`ε`, a strand that starts or stops at a leg of a vertex or at a cap is not at `ε`. -/
theorem not_at_of_longAt {σ : Type} {d : Diagram σ} (hnd : d.strandEnds.Nodup) {ε : End}
    {p : ℕ × ℕ} (hl : longAt ε d = some p) {e : End} (he : ∀ k, e ≠ End.tangle k) {t : Strand}
    (ht : t ∈ d.strands) (hte : t.1 = e ∨ t.2.2 = e) : ¬ (t.1 = ε ∨ t.2.2 = ε) := by
  intro htε
  obtain ⟨w, hs⟩ := strandAt_of_longAt (i := p.1) (j := p.2) hl
  have hs' := ArrowFlow.strandAt_some hs
  rw [eq_of_common_end hnd ht hs'.1 htε hs'.2] at hte
  rcases hte with h | h
  · exact he _ h.symm
  · exact he _ h.symm

/-- The removal of the long strand at an end keeps the directions of the legs of the vertices
and of the caps. -/
theorem isOut_cutT {σ : Type} {d : Diagram σ} (hnd : d.strandEnds.Nodup) (ε : End) {e : End}
    (he : ∀ k, e ≠ End.tangle k) : (cutT ε d).isOut e = d.isOut e := by
  unfold cutT
  cases hl : longAt ε d with
  | none => rfl
  | some p =>
    refine Bool.eq_iff_iff.2 ?_
    change ((cutAt ε p.1 p.2 d).strands.find? fun s => decide (s.2.2 = e)).isSome = true ↔
      (d.strands.find? fun s => decide (s.2.2 = e)).isSome = true
    rw [strands_cutAt, List.find?_isSome, List.find?_isSome]
    constructor
    · rintro ⟨x, hx, hxe⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact ⟨t, (List.mem_filter.1 ht).1,
        by simpa using (cSh_eq_iff p.1 p.2 he t.2.2).1 (by simpa using hxe)⟩
    · rintro ⟨t, ht, hte⟩
      have hte' : t.2.2 = e := by simpa using hte
      refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨ht, ?_⟩), ?_⟩
      · simpa using not_at_of_longAt hnd hl he ht (Or.inr hte')
      · simpa using (cSh_eq_iff p.1 p.2 he t.2.2).2 hte'

/-- A mark next to a leg of a vertex or to a cap is next to it after the removal of the long
strand at an end. -/
theorem nextTo_cutT {σ : Type} {d : Diagram σ} (hnd : d.strandEnds.Nodup) (ε : End) {e : End}
    (he : ∀ k, e ≠ End.tangle k) {x : Mark} (h : NextTo x e d) : NextTo x e (cutT ε d) := by
  unfold cutT
  cases hl : longAt ε d with
  | none => exact h
  | some p =>
    obtain ⟨s, hs, h'⟩ := h
    refine ⟨(ArrowFlow.cSh p.1 p.2 s.1, s.2.1, ArrowFlow.cSh p.1 p.2 s.2.2), ?_, ?_⟩
    · rw [strands_cutAt]
      refine List.mem_map_of_mem (List.mem_filter.2 ⟨hs, ?_⟩)
      simpa using not_at_of_longAt hnd hl he hs (h'.imp And.left And.left)
    · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(cSh_eq_iff p.1 p.2 he s.1).2 h1, h2⟩
      · exact Or.inr ⟨(cSh_eq_iff p.1 p.2 he s.2.2).2 h1, h2⟩

/-- The edge at the end `ε` of an arrow diagram is a long strand that carries an arrow end. -/
def Dead (ε : End) (d : Diagram Unit) : Prop :=
  (longAt ε d).isSome ∧ (wordAt ε d).countP ArrowOp.isArrowEnd ≠ 0

/-- Two diagrams with the same long strand at an end and as many arrow ends on it. -/
theorem dead_congr {ε : End} {d d' : Diagram Unit} (hl : longAt ε d' = longAt ε d)
    (hc : (wordAt ε d').countP ArrowOp.isArrowEnd = (wordAt ε d).countP ArrowOp.isArrowEnd) :
    Dead ε d' ↔ Dead ε d := by
  unfold Dead
  rw [hl, hc]

/-- A wen immediately before an arrow end stands immediately before it after the removal of a
long strand without arrow ends. -/
theorem before_cutT {d : Diagram Unit} (hnd : d.strandEnds.Nodup) {ε : End} {y : Mark}
    (hy : y ≠ Mark.wen) (h0 : ¬ Dead ε d) (h : Before Mark.wen y d) :
    Before Mark.wen y (cutT ε d) := by
  unfold cutT
  cases hl : longAt ε d with
  | none => exact h
  | some p =>
    obtain ⟨u, hu, hin⟩ := h
    refine ⟨u, ?_, hin⟩
    rcases List.mem_append.1 hu with hu' | hu'
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu'
      refine List.mem_append_left _ (List.mem_map.2
        ⟨(ArrowFlow.cSh p.1 p.2 t.1, t.2.1, ArrowFlow.cSh p.1 p.2 t.2.2), ?_, rfl⟩)
      rw [strands_cutAt]
      refine List.mem_map_of_mem (List.mem_filter.2 ⟨ht, ?_⟩)
      have hnot : ¬ (t.1 = ε ∨ t.2.2 = ε) := by
        intro htε
        refine h0 ⟨by rw [hl]; rfl, fun hc => ?_⟩
        rw [wordAt_eq hnd ht htε] at hc
        exact List.countP_eq_zero.1 hc y (hin.subset (List.mem_cons_of_mem _ List.mem_cons_self))
          (by simpa [ArrowOp.isArrowEnd] using hy)
      simpa using hnot
    · exact List.mem_append_right _ hu'

/-- Two diagrams that are equal as diagrams on a skeleton, the second one valid, have the same
strand at every end. -/
theorem Same.strandAt_eq {d d' : Diagram Unit} (hd' : d'.Valid) (h : Same d d') (ε : End) :
    d'.strandAt ε = d.strandAt ε := by
  cases hs : d.strandAt ε with
  | none =>
    cases hs' : d'.strandAt ε with
    | none => rfl
    | some s' =>
      have h1 := ArrowFlow.strandAt_some hs'
      exact absurd h1.2 (not_end_of_strandAt_eq_none hs (h.2.2.2.2.1.mem_iff.1 h1.1))
  | some s =>
    have h1 := ArrowFlow.strandAt_some hs
    exact ArrowFlow.strandAt_eq_some hd' (h.2.2.2.2.1.mem_iff.2 h1.1) h1.2

/-- Two diagrams that are equal as diagrams on a skeleton, the second one valid, stay so after
the removal of the long strand at an end. -/
theorem Same.cutT {d d' : Diagram Unit} (hd' : d'.Valid) (h : Same d d') (ε : End) :
    Same (cutT ε d) (cutT ε d') := by
  have hl : longAt ε d' = longAt ε d := by
    unfold longAt
    rw [h.strandAt_eq hd' ε]
  unfold Diagram.cutT
  rw [hl]
  cases longAt ε d with
  | none => exact h
  | some p =>
    exact ⟨congrArg (· - 2) h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      (h.2.2.2.2.1.filter _).map _, h.2.2.2.2.2⟩

/-- Putting a mark next to a leg of a vertex or to a cap does not change the word of a long
strand. -/
theorem wordAt_insertAt_of_longAt {σ : Type} {d : Diagram σ} {ε : End} {p : ℕ × ℕ}
    (hl : longAt ε d = some p) {e : End} (he : ∀ k, e ≠ End.tangle k) (m : Mark) :
    wordAt ε (insertAt e m d) = wordAt ε d := by
  obtain ⟨w, hs⟩ := strandAt_of_longAt (i := p.1) (j := p.2) hl
  unfold wordAt
  rw [strandAt_insertAt, hs, Option.map_some,
    ArrowFlow.insS_of_ne m (fun h => he _ h.symm) (fun h => he _ h.symm)]

/-- The deletion of the strand at an end of a valid arrow diagram, when this is no long strand
or a long strand without arrow ends, removes the long strand. -/
theorem delete_eq_cutT {d : Diagram Unit} (hd : d.Valid) (ε : End)
    (h : (longAt ε d).isSome → (wordAt ε d).countP ArrowOp.isArrowEnd = 0) :
    d.delete ε = cutT ε d := by
  unfold cutT
  cases hl : longAt ε d with
  | none =>
    unfold Diagram.delete
    cases hs : d.strandAt ε with
    | none => rfl
    | some s =>
      obtain ⟨a, w, b⟩ := s
      rcases a with i | a
      · rcases b with j | b
        · rw [longAt_of_strandAt hs] at hl
          cases hl
        · rfl
      · rfl
  | some p =>
    obtain ⟨w, hs⟩ := strandAt_of_longAt (i := p.1) (j := p.2) hl
    have hs' := ArrowFlow.strandAt_some hs
    have hw : w.length = wenCount w := by
      have h0 := h (by rw [hl]; rfl)
      have e : wordAt ε d = w := by
        unfold wordAt
        rw [hs]
      rw [e, ← ArrowOp.length_sub_wenCount] at h0
      have hle : wenCount w ≤ w.length := List.count_le_length
      omega
    rw [delete_of_wens hd hs hw]
    have he : d.strands.erase (End.tangle p.1, w, End.tangle p.2) =
        d.strands.filter fun t => ¬ (t.1 = ε ∨ t.2.2 = ε) := by
      rw [(ArrowFlow.nodup_strands_of_valid hd).erase_eq_filter]
      refine List.filter_congr fun t ht => ?_
      by_cases hts : t = (End.tangle p.1, w, End.tangle p.2)
      · subst hts
        simp [hs'.2]
      · have hnot : ¬ (t.1 = ε ∨ t.2.2 = ε) := fun htε =>
          hts (eq_of_common_end (HasSkeleton.nodup_strandEnds hd.1) ht hs'.1 htε hs'.2)
        simp [hts, hnot]
    rw [he]
    rfl


/-- The diagram with an arrow end moved next to another one has a long strand with an arrow
end at the end `ε` exactly when the diagram without the moved arrow end has one. -/
theorem dead_reattach_iff {ε : End} {d : Diagram Unit} {m m' : Mark} (hne : m ≠ m')
    (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (b : Bool) :
    Dead ε (ArrowRel.reattach d m m' b) ↔ Dead ε (d.bindMarks (ArrowFlow.rmF m)) := by
  unfold Dead
  rw [ArrowFlow.reattach_eq, bindMarks_eq_reword, bindMarks_eq_reword, longAt_reword,
    longAt_reword, wordAt_reword rfl, wordAt_reword rfl, countP_flatMap_reF hne hm hm']
  refine and_congr_right fun _ => not_congr ⟨fun h => by omega, fun h => ?_⟩
  have h0 : (wordAt ε d).count m' = 0 := List.count_eq_zero.2 fun hmem =>
    List.countP_eq_zero.1 h m'
      (List.mem_flatMap.2 ⟨m', hmem, by simp [ArrowFlow.rmF, Ne.symm hne]⟩)
      (by simpa [ArrowOp.isArrowEnd] using hm')
  omega

/-- Putting a mark next to a leg of a vertex or to a cap does not change whether the edge at
the end `ε` is a long strand with an arrow end. -/
theorem dead_insertAt_iff {ε : End} {d : Diagram Unit} {e : End} (he : ∀ k, e ≠ End.tangle k)
    (m : Mark) : Dead ε (insertAt e m d) ↔ Dead ε d := by
  unfold Dead
  rw [longAt_insertAt]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h1
    rw [wordAt_insertAt_of_longAt hp he m] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h1
    refine ⟨h1, ?_⟩
    rw [wordAt_insertAt_of_longAt hp he m]
    exact h2

/-- Moving an arrow end next to a mark, after it has been moved next to another mark, moves it
next to the mark. -/
theorem flatMap_reF_reF {m m₁ : Mark} (hne : m ≠ m₁) (b₁ : Bool) (m' : Mark) (b : Bool)
    (w : List Mark) :
    (w.flatMap (ArrowFlow.reF m m₁ b₁)).flatMap (ArrowFlow.reF m m' b) =
      w.flatMap (ArrowFlow.reF m m' b) := by
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun x _ => ?_
  have em : ArrowFlow.reF m m' b m = [] := by simp [ArrowFlow.reF]
  by_cases h1 : x = m
  · subst h1
    simp [ArrowFlow.reF]
  · by_cases h2 : x = m₁
    · subst h2
      have e : ArrowFlow.reF m x b₁ x = if b₁ then [m, x] else [x, m] := by
        simp [ArrowFlow.reF, h1]
      rw [e]
      cases b₁ <;> simp [em]
    · have e : ArrowFlow.reF m m₁ b₁ x = [x] := by simp [ArrowFlow.reF, h1, h2]
      rw [e]
      simp

/-- The removal of the long strand at an end of a diagram with an arrow end moved next to
another one moves the arrow end in the diagram obtained in this way for any fixed place. -/
theorem cutT_reattach (ε : End) (d : Diagram Unit) {m m₁ : Mark} (hne : m ≠ m₁) (m' : Mark)
    (b : Bool) :
    cutT ε (ArrowRel.reattach d m m' b) =
      ArrowRel.reattach (cutT ε (ArrowRel.reattach d m m₁ true)) m m' b := by
  rw [ArrowFlow.reattach_eq, ArrowFlow.reattach_eq, ArrowFlow.reattach_eq, bindMarks_eq_reword,
    bindMarks_eq_reword, bindMarks_eq_reword, cutT_reword, cutT_reword, reword_reword,
    chords_reword]
  exact reword_congr (fun w _ => (flatMap_reF_reF hne true m' b w).symm) d.chords

/-- Putting a mark next to an end does not change the directions of the ends. -/
theorem isOut_insertAt {σ : Type} (e' : End) (m : Mark) (d : Diagram σ) (e : End) :
    (insertAt e' m d).isOut e = d.isOut e := by
  have h : ((d.strands.map (ArrowFlow.insS e' m)).find? fun s => decide (s.2.2 = e)) =
      (d.strands.find? fun s => decide (s.2.2 = e)).map (ArrowFlow.insS e' m) := by
    rw [List.find?_map]
    congr 2
    funext t
    simp only [Function.comp_apply, ArrowFlow.insS_snd]
  change ((d.strands.map (ArrowFlow.insS e' m)).find? fun s => decide (s.2.2 = e)).isSome = _
  rw [h, Option.isSome_map]
  rfl

/-- The removal of the long strand at an end of a diagram in which an arrow end is taken from
its place and put next to a leg of a vertex or to a cap: the arrow end is put there in the
diagram obtained in this way for any fixed leg or cap. -/
theorem cutT_insertAt_rmF (ε : End) (d : Diagram Unit) {e e₀ : End}
    (he : ∀ k, e ≠ End.tangle k) (he₀ : ∀ k, e₀ ≠ End.tangle k) (m : Mark) :
    cutT ε (insertAt e m (d.bindMarks (ArrowFlow.rmF m))) =
      insertAt e m ((cutT ε (insertAt e₀ m (d.bindMarks (ArrowFlow.rmF m)))).bindMarks
        (ArrowFlow.rmF m)) := by
  have h1 : ∀ w : List Mark, (m :: w).flatMap (ArrowFlow.rmF m) = w.flatMap (ArrowFlow.rmF m) := by
    intro w
    simp [ArrowFlow.rmF]
  have h2 : ∀ w : List Mark,
      (w ++ [m]).flatMap (ArrowFlow.rmF m) = w.flatMap (ArrowFlow.rmF m) := by
    intro w
    simp [ArrowFlow.rmF]
  have h3 : ∀ w : List Mark, (w.flatMap (ArrowFlow.rmF m)).flatMap (ArrowFlow.rmF m) =
      w.flatMap (ArrowFlow.rmF m) := by
    intro w
    rw [ArrowFlow.flatMap_rmF, ArrowFlow.flatMap_rmF, List.filter_filter]
    simp only [Bool.and_self]
  rw [cutT_insertAt he, cutT_insertAt he₀]
  refine congrArg (insertAt e m) ?_
  rw [bindMarks_eq_reword (d := insertAt e₀ m _), insertAt_reword_of_forget h1 h2,
    bindMarks_eq_reword, cutT_reword, reword_reword]
  exact reword_congr (fun w _ => (h3 w).symm) _

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-! ### Operations with one term on formal combinations -/

/-- An auxiliary operation on a combination of valid diagrams, each of which it sends to one
diagram with a sign. -/
theorem auxLin_formalSum_of_aux_eq {ι : Type*} (i : (End ⊕ End ⊕ End) ⊕ Unit) (L : List ι)
    (c c' : ι → ℤ) (T T' : ι → Diagram Unit) (σ : ℤ) (hT : ∀ l ∈ L, (T l).Valid)
    (h : ∀ l ∈ L, ∃ τ : ℤ, ArrowOp.aux i (T l) = [(τ, T' l)] ∧ c l * τ = σ * c' l) :
    auxLin K i (ArrowRel.formalSum K (L.map fun l => (c l, T l))) =
      (σ : K) • ArrowRel.formalSum K (L.map fun l => (c' l, T' l)) := by
  induction L with
  | nil => simp [ArrowFlow.formalSum_nil]
  | cons l L ih =>
    obtain ⟨τ, hτ, hc⟩ := h l List.mem_cons_self
    rw [List.map_cons, List.map_cons, formalSum_cons, formalSum_cons, map_add, smul_add,
      ih (fun l' hl' => hT l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')),
      auxLin_single_of_valid K i (hT l List.mem_cons_self), hτ, formalSum_singleton,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
    congr 2
    exact_mod_cast congrArg (Int.cast : ℤ → K) hc

/-- An auxiliary operation on a valid diagram that it sends to zero. -/
theorem auxLin_single_eq_zero {i : (End ⊕ End ⊕ End) ⊕ Unit} {d : Diagram Unit} (hd : d.Valid)
    (h : ArrowOp.aux i d = []) (c : K) : auxLin K i (Finsupp.single d c) = 0 := by
  rw [auxLin_single_of_valid K i hd, h, ArrowFlow.formalSum_nil, smul_zero]

/-- An auxiliary operation on a combination of valid diagrams, each of which it sends to
zero. -/
theorem auxLin_formalSum_eq_zero (i : (End ⊕ End ⊕ End) ⊕ Unit) (ts : List (ℤ × Diagram Unit))
    (hT : ∀ t ∈ ts, t.2.Valid) (h : ∀ t ∈ ts, ArrowOp.aux i t.2 = []) :
    auxLin K i (ArrowRel.formalSum K ts) = 0 := by
  induction ts with
  | nil => simp [ArrowFlow.formalSum_nil]
  | cons t ts ih =>
    rw [formalSum_cons, map_add, ih (fun t' ht' => hT t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      auxLin_single_eq_zero K (hT t List.mem_cons_self) (h t List.mem_cons_self), add_zero]

/-- The difference of two diagrams as a formal combination. -/
theorem single_sub_single_eq_formalSum (d d' : Diagram Unit) :
    Finsupp.single d (1 : K) - Finsupp.single d' 1 = ArrowRel.formalSum K [(1, d), (-1, d')] := by
  rw [formalSum_cons, formalSum_singleton]
  simp [sub_eq_add_neg]

/-- The formal combination of a list followed by another one. -/
theorem formalSum_append (ts ts' : List (ℤ × Diagram Unit)) :
    ArrowRel.formalSum K (ts ++ ts') = ArrowRel.formalSum K ts + ArrowRel.formalSum K ts' := by
  simp [ArrowRel.formalSum]

/-- A difference of two diagrams with the same coefficient. -/
theorem single_sub_single_eq_smul (e e' : Diagram Unit) (c : K) :
    Finsupp.single e c - Finsupp.single e' c =
      c • (Finsupp.single e (1 : K) - Finsupp.single e' 1) := by
  rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- An auxiliary operation on the difference of two valid diagrams, each of which it sends to
one diagram with a sign. -/
theorem auxLin_sub_eq {i : (End ⊕ End ⊕ End) ⊕ Unit} {d d' e e' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) {σ σ' : ℤ} (h : ArrowOp.aux i d = [(σ, e)])
    (h' : ArrowOp.aux i d' = [(σ', e')]) :
    auxLin K i (Finsupp.single d 1 - Finsupp.single d' 1) =
      Finsupp.single e (σ : K) - Finsupp.single e' (σ' : K) := by
  rw [map_sub, auxLin_single_of_valid K i hd, auxLin_single_of_valid K i hd', h, h',
    formalSum_singleton, formalSum_singleton, one_smul, one_smul]

/-- An auxiliary operation that sends two valid diagrams to two diagrams with the same sign
sends their difference into the span of the relations when the difference of the two images
lies in it. -/
theorem auxLin_sub_mem_span {i : (End ⊕ End ⊕ End) ⊕ Unit} {d d' e e' : Diagram Unit}
    (hd : d.Valid) (hd' : d'.Valid) {σ : ℤ} (h : ArrowOp.aux i d = [(σ, e)])
    (h' : ArrowOp.aux i d' = [(σ, e')])
    (hmem : Finsupp.single e (1 : K) - Finsupp.single e' 1 ∈ Submodule.span K (ArrowRel K o)) :
    auxLin K i (Finsupp.single d 1 - Finsupp.single d' 1) ∈ Submodule.span K (ArrowRel K o) := by
  rw [auxLin_sub_eq K hd hd' h h', single_sub_single_eq_smul]
  exact Submodule.smul_mem _ _ hmem

/-- An auxiliary operation that sends two valid diagrams to two diagrams with the same sign
sends their sum into the span of the relations when the sum of the two images lies in it. -/
theorem auxLin_add_mem_span {i : (End ⊕ End ⊕ End) ⊕ Unit} {d d' e e' : Diagram Unit}
    (hd : d.Valid) (hd' : d'.Valid) {σ : ℤ} (h : ArrowOp.aux i d = [(σ, e)])
    (h' : ArrowOp.aux i d' = [(σ, e')])
    (hmem : Finsupp.single e (1 : K) + Finsupp.single e' 1 ∈ Submodule.span K (ArrowRel K o)) :
    auxLin K i (Finsupp.single d 1 + Finsupp.single d' 1) ∈ Submodule.span K (ArrowRel K o) := by
  rw [map_add, auxLin_single_of_valid K i hd, auxLin_single_of_valid K i hd', h, h',
    formalSum_singleton, formalSum_singleton, one_smul, one_smul]
  have e : Finsupp.single e (σ : K) + Finsupp.single e' (σ : K) =
      (σ : K) • (Finsupp.single e (1 : K) + Finsupp.single e' 1) := by
    rw [smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Submodule.smul_mem _ _ hmem

/-- The tails of two different arrows are different marks. -/
theorem over_ne_over {a b : ℕ} (h : a ≠ b) : Mark.over a ≠ Mark.over b := fun e =>
  h (over_inj.1 e)

/-- The heads of two different arrows are different marks. -/
theorem under_ne_under {a b : ℕ} (h : a ≠ b) : Mark.under a ≠ Mark.under b := fun e =>
  h (Sum.inr.inj (Sum.inl.inj e))

/-- The two terms of a TC relation. -/
theorem formalSum_tcTerms (d : Diagram Unit) (a b : ℕ) :
    ArrowRel.formalSum K (ArrowRel.tcTerms d a b) =
      Finsupp.single (ArrowRel.reattach d (Mark.over a) (Mark.over b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.over a) (Mark.over b) false) 1 :=
  (single_sub_single_eq_formalSum K _ _).symm

/-- The four terms of a 4T relation. -/
theorem formalSum_fourTTerms (d : Diagram Unit) (a b : ℕ) :
    ArrowRel.formalSum K (ArrowRel.fourTTerms d a b) =
      (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) false) 1) +
      (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) false) 1) := by
  rw [single_sub_single_eq_formalSum, single_sub_single_eq_formalSum, ← formalSum_append]
  rfl

/-- The two terms of an RI relation. -/
theorem formalSum_riTerms (d : Diagram Unit) (a : ℕ) :
    ArrowRel.formalSum K (ArrowRel.riTerms d a) =
      Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over a) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over a) false) 1 :=
  (single_sub_single_eq_formalSum K _ _).symm

/-- The relations TC, 4T and RI are sent into the span of the relations by an auxiliary
operation that sends every difference of two diagrams, with an arrow end immediately before
and immediately after another one, to a multiple of such a difference, the multiple and the
new diagram being the same for all places of the arrow end. -/
theorem auxLin_pairs_mem_span (i : (End ⊕ End ⊕ End) ⊕ Unit)
    (hpair : ∀ (d : Diagram Unit) (m m₁ : Mark), d.Valid → m ∈ d.marks → m ≠ Mark.wen →
      m₁ ∈ d.marks → m₁ ≠ Mark.wen → m₁ ≠ m →
      ∃ (c : K) (D : Diagram Unit), D.Valid ∧ D.chords.length = d.chords.length ∧
        ∀ m' ∈ d.marks, m' ≠ Mark.wen → m' ≠ m →
          auxLin K i (Finsupp.single (ArrowRel.reattach d m m' true) 1 -
              Finsupp.single (ArrowRel.reattach d m m' false) 1) =
            c • (Finsupp.single (ArrowRel.reattach D m m' true) (1 : K) -
              Finsupp.single (ArrowRel.reattach D m m' false) 1)) :
    (∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length → b < d.chords.length →
      a ≠ b → auxLin K i (ArrowRel.formalSum K (ArrowRel.tcTerms d a b)) ∈
        Submodule.span K (ArrowRel K o)) ∧
    (∀ (d : Diagram Unit) (a b : ℕ), d.Valid → a < d.chords.length → b < d.chords.length →
      a ≠ b → auxLin K i (ArrowRel.formalSum K (ArrowRel.fourTTerms d a b)) ∈
        Submodule.span K (ArrowRel K o)) ∧
    ∀ (d : Diagram Unit) (a : ℕ), d.Valid → a < d.chords.length →
      auxLin K i (ArrowRel.formalSum K (ArrowRel.riTerms d a)) ∈
        Submodule.span K (ArrowRel K o) := by
  refine ⟨fun d a b hd ha hb hab => ?_, fun d a b hd ha hb hab => ?_, fun d a hd ha => ?_⟩
  · obtain ⟨c, D, hD, hn, h⟩ := hpair d (Mark.over a) (Mark.over b) hd
      (ArrowFlow.over_mem_marks hd ha) (over_ne_wen _)
      (ArrowFlow.over_mem_marks hd hb) (over_ne_wen _) (over_ne_over hab.symm)
    rw [formalSum_tcTerms, h (Mark.over b) (ArrowFlow.over_mem_marks hd hb) (over_ne_wen _)
      (over_ne_over hab.symm), ← formalSum_tcTerms]
    exact Submodule.smul_mem _ _ (formalSum_tcTerms_mem_span K o hD (hn ▸ ha) (hn ▸ hb) hab)
  · obtain ⟨c, D, hD, hn, h⟩ := hpair d (Mark.under a) (Mark.over b) hd
      (ArrowFlow.under_mem_marks hd ha) (under_ne_wen _)
      (ArrowFlow.over_mem_marks hd hb) (over_ne_wen _) (ArrowFlow.over_ne_under b a)
    rw [formalSum_fourTTerms, map_add,
      h (Mark.over b) (ArrowFlow.over_mem_marks hd hb) (over_ne_wen _)
        (ArrowFlow.over_ne_under b a),
      h (Mark.under b) (ArrowFlow.under_mem_marks hd hb) (under_ne_wen _)
        (under_ne_under hab.symm), ← smul_add, ← formalSum_fourTTerms]
    exact Submodule.smul_mem _ _ (formalSum_fourTTerms_mem_span K o hD (hn ▸ ha) (hn ▸ hb) hab)
  · obtain ⟨c, D, hD, hn, h⟩ := hpair d (Mark.under a) (Mark.over a) hd
      (ArrowFlow.under_mem_marks hd ha) (under_ne_wen _)
      (ArrowFlow.over_mem_marks hd ha) (over_ne_wen _) (ArrowFlow.over_ne_under a a)
    rw [formalSum_riTerms, h (Mark.over a) (ArrowFlow.over_mem_marks hd ha) (over_ne_wen _)
      (ArrowFlow.over_ne_under a a), ← formalSum_riTerms]
    exact Submodule.smul_mem _ _ (formalSum_riTerms_mem_span K o hD (hn ▸ ha))

/-- An auxiliary operation that sends a valid diagram to one diagram with a sign sends it into
the span of the relations when the image lies in it. -/
theorem auxLin_single_mem_span {i : (End ⊕ End ⊕ End) ⊕ Unit} {d e : Diagram Unit}
    (hd : d.Valid) {σ : ℤ} (h : ArrowOp.aux i d = [(σ, e)])
    (hmem : Finsupp.single e (1 : K) ∈ Submodule.span K (ArrowRel K o)) :
    auxLin K i (Finsupp.single d 1) ∈ Submodule.span K (ArrowRel K o) := by
  rw [auxLin_single_of_valid K i hd, h, formalSum_singleton, one_smul]
  have e : Finsupp.single e (σ : K) = (σ : K) • Finsupp.single e (1 : K) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Submodule.smul_mem _ _ hmem

/-- In a valid diagram every leg of a vertex is an end of a strand. -/
theorem exists_strand_leg {d : Diagram Unit} (hd : d.Valid) {v : ℕ}
    (hv : v < d.vertices.length) (l : Leg) :
    ∃ s ∈ d.strands, s.1 = End.leg v l ∨ s.2.2 = End.leg v l :=
  ArrowFlow.mem_strandEnds.1 (hd.1.symm.subset (mem_skeletonEnds_leg hv l))

/-- In a valid diagram every cap is an end of a strand. -/
theorem exists_strand_cap {d : Diagram Unit} (hd : d.Valid) {k : ℕ} (hk : k < d.caps) :
    ∃ s ∈ d.strands, s.1 = End.cap k ∨ s.2.2 = End.cap k :=
  ArrowFlow.mem_strandEnds.1 (hd.1.symm.subset (mem_skeletonEnds_cap hk))

/-- The diagrams of a VI relation are valid. -/
theorem valid_viTerm {d : Diagram Unit} {v : ℕ} {m : Mark} (hd : d.Valid)
    (hv : v < d.vertices.length) (hm : m ∈ d.marks) (hw : m ≠ Mark.wen) (l : Leg) :
    (insertAt (End.leg v l) m (d.bindMarks (ArrowFlow.rmF m))).Valid :=
  ArrowFlow.valid_insertAt_rmF hd hw hm (exists_strand_leg hd hv l)

/-- The diagram of a CP relation is valid. -/
theorem valid_cpTerm {d : Diagram Unit} {k a : ℕ} (hd : d.Valid) (hk : k < d.caps)
    (ha : a < d.chords.length) : (ArrowRel.cpTerm d k a).Valid :=
  ArrowFlow.valid_insertAt_rmF hd (under_ne_wen a) (ArrowFlow.under_mem_marks hd ha)
    (exists_strand_cap hd hk)

/-- An auxiliary operation on a VI relation, when it sends each of the three diagrams to the
corresponding diagram of a VI relation of a diagram `D`, with signs that agree with the
directions of the three edges in `D`. -/
theorem auxLin_viTerms_eq (i : (End ⊕ End ⊕ End) ⊕ Unit) {d D : Diagram Unit} {v : ℕ} {m : Mark}
    (σ : ℤ) (hd : d.Valid) (hv : v < d.vertices.length) (hm : m ∈ d.marks) (hw : m ≠ Mark.wen)
    (h : ∀ l : Leg, ∃ τ : ℤ,
      ArrowOp.aux i (insertAt (End.leg v l) m (d.bindMarks (ArrowFlow.rmF m))) =
        [(τ, insertAt (End.leg v l) m (D.bindMarks (ArrowFlow.rmF m)))] ∧
      (if d.isOut (End.leg v l) then 1 else -1) * τ =
        σ * (if D.isOut (End.leg v l) then 1 else -1)) :
    auxLin K i (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) =
      (σ : K) • ArrowRel.formalSum K (ArrowRel.viTerms D v m) :=
  auxLin_formalSum_of_aux_eq K i (List.finRange 3) _ _ _ _ σ
    (fun l _ => valid_viTerm hd hv hm hw l) (fun l _ => h l)

/-! ### Wenjugation -/

/-- Among the ends of `n` arrows there are `n` tails. -/
theorem countP_isTail_passages (n : ℕ) :
    ((List.range n).flatMap fun c => [Mark.over c, Mark.under c]).countP ArrowOp.isTail = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, ih]
    rfl

/-- Wenjugation of a valid arrow diagram with `n` arrows: the sign is `-1` for every arrow. -/
theorem aux_wenjugate {d : Diagram Unit} (hd : d.Valid) {n : ℕ} (hn : d.chords.length = n) :
    ArrowOp.aux (Sum.inr ()) d = [((-1) ^ n, d.setVertices (d.vertices.map not))] := by
  have h : d.marks.countP ArrowOp.isTail = n := by
    rw [← ArrowOp.countP_isTail_filter, hd.2.countP_eq, countP_isTail_passages, hn]
  change [((-1 : ℤ) ^ d.marks.countP ArrowOp.isTail, _)] = _
  rw [h]

/-- Changing the types of all vertices keeps a diagram valid. -/
theorem valid_map_not {d : Diagram Unit} (hd : d.Valid) :
    (d.setVertices (d.vertices.map not)).Valid :=
  (valid_setVertices d (d.vertices.map not) (List.length_map _)).2 hd

/-- Changing the type of one vertex and then of all vertices, in the other order. -/
theorem map_not_modify (l : List Bool) (v : ℕ) :
    (l.modify v not).map not = (l.map not).modify v not := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_modify, List.getElem?_modify, List.getElem?_map]
  cases l[j]? with
  | none => rfl
  | some b => by_cases h : v = j <;> simp [h]

/-- Wenjugation sends every relation of arrow diagrams into the span of the relations. -/
theorem auxLin_wenjugate_mem_span_arrowRel {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K o) :
    auxLin K (Sum.inr ()) r ∈ Submodule.span K (ArrowRel K o) := by
  obtain ⟨htc, hfourT, hri⟩ := auxLin_pairs_mem_span K o (Sum.inr ())
    fun d m m₁ hd hm hmw _ _ _ => ⟨(((-1 : ℤ) ^ d.chords.length : ℤ) : K),
      d.setVertices (d.vertices.map not), valid_map_not hd, rfl, fun m' hm' hmw' hne => by
        have h1 := ArrowFlow.valid_reattach hd hne.symm hmw hmw' hm hm' true
        have h2 := ArrowFlow.valid_reattach hd hne.symm hmw hmw' hm hm' false
        rw [auxLin_sub_eq K h1 h2 (aux_wenjugate h1 (n := d.chords.length) rfl)
          (aux_wenjugate h2 (n := d.chords.length) rfl), single_sub_single_eq_smul]
        rfl⟩
  refine forall_mem_arrowRel K o
    (P := fun r => auxLin K (Sum.inr ()) r ∈ Submodule.span K (ArrowRel K o))
    ?same ?rename htc hfourT hri ?vi ?cp ?frHead ?w2 ?cw ?tv ?frTail hr
  case same =>
    intro d d' hd hd' h
    exact auxLin_sub_mem_span K o hd hd' (aux_wenjugate hd rfl)
      (aux_wenjugate hd' (congrArg List.length h.2.2.2.1))
      (single_sub_single_mem_span_of_same K o (valid_map_not hd) (valid_map_not hd')
        ⟨h.1, congrArg (List.map not) h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
  case rename =>
    intro d σ hd hd'
    exact auxLin_sub_mem_span K o hd hd' (aux_wenjugate hd rfl) (aux_wenjugate hd' rfl)
      (single_sub_single_mem_span_of_rename K o (valid_map_not hd) σ (valid_map_not hd'))
  case vi =>
    intro d v m hd hv hm hw
    rw [auxLin_viTerms_eq K (Sum.inr ()) (D := d.setVertices (d.vertices.map not))
      ((-1) ^ d.chords.length) hd hv hm hw fun l =>
        ⟨(-1) ^ d.chords.length, aux_wenjugate (valid_viTerm hd hv hm hw l) rfl, mul_comm _ _⟩]
    exact Submodule.smul_mem _ _ (formalSum_viTerms_mem_span K o (valid_map_not hd)
      (by rw [show (d.setVertices (d.vertices.map not)).vertices = d.vertices.map not from rfl,
        List.length_map]; exact hv) hm hw)
  case cp =>
    intro d k a hd hk ha
    have e : ArrowOp.aux (Sum.inr ()) (ArrowRel.cpTerm d k a) = [((-1) ^ d.chords.length,
        ArrowRel.cpTerm (d.setVertices (d.vertices.map not)) k a)] :=
      aux_wenjugate (valid_cpTerm hd hk ha) rfl
    exact auxLin_single_mem_span K o (valid_cpTerm hd hk ha) e
      (single_cpTerm_mem_span K o (valid_map_not hd) hk ha)
  case frHead =>
    intro ho d c hd hc hd'
    subst ho
    exact auxLin_sub_mem_span K false hd hd' (aux_wenjugate hd rfl) (aux_wenjugate hd' rfl)
      (single_sub_single_swapAdj_under_mem_span K (valid_map_not hd) hc)
  case w2 =>
    intro ho d hd hd'
    subst ho
    exact auxLin_sub_mem_span K false hd hd' (aux_wenjugate hd rfl) (aux_wenjugate hd' rfl)
      (single_sub_single_dropWens_mem_span K (valid_map_not hd))
  case cw =>
    intro ho d k hd hk hnext hd'
    subst ho
    exact auxLin_sub_mem_span K false hd hd' (aux_wenjugate hd rfl) (aux_wenjugate hd' rfl)
      (single_sub_single_dropAt_cap_mem_span K (valid_map_not hd) hk hnext (valid_map_not hd'))
  case tv =>
    intro ho d v hd hv h0 h1 h2 hd'
    subst ho
    have hv' := valid_map_not hd'
    have hlen : v < (d.setVertices (d.vertices.map not)).vertices.length := by
      rw [show (d.setVertices (d.vertices.map not)).vertices = d.vertices.map not from rfl,
        List.length_map]
      exact hv
    refine auxLin_sub_mem_span K false hd hd' (aux_wenjugate hd rfl) (aux_wenjugate hd' rfl) ?_
    change Finsupp.single (d.setVertices (d.vertices.map not)) (1 : K) - Finsupp.single
      ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        ((d.vertices.modify v not).map not)) 1 ∈ _
    change ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        ((d.vertices.modify v not).map not)).Valid at hv'
    rw [map_not_modify] at hv' ⊢
    exact single_sub_single_dropAt_legs_mem_span K (valid_map_not hd) hlen h0 h1 h2 hv'
  case frTail =>
    intro ho d c hd hc hb
    subst ho
    have hd' := ArrowFlow.valid_mapWords_swapAdj hd Mark.wen (Mark.over c)
    exact auxLin_add_mem_span K false hd hd' (aux_wenjugate hd rfl) (aux_wenjugate hd' rfl)
      (single_add_single_swapAdj_over_mem_span K (valid_map_not hd) hc hb)

/-! ### The orientation switch -/

/-- The orientation switch of an arrow diagram: the sign is `-1` for every arrow end on the
strand at the end. -/
theorem aux_switch (ε : End) (d : Diagram Unit) :
    ArrowOp.aux (Sum.inl (Sum.inl ε)) d =
      [((-1) ^ (wordAt ε d).countP ArrowOp.isArrowEnd, d.switch id ε)] := by
  change ArrowOp.switch ε d = _
  unfold ArrowOp.switch wordAt
  cases hs : d.strandAt ε with
  | none =>
    rw [ArrowFlow.switch_of_none ε hs]
    rfl
  | some s =>
    simp only []
    rw [ArrowOp.length_sub_wenCount]

/-- The orientation switch on the difference of two diagrams with an arrow end immediately
before and immediately after another one: the same difference for the diagram with the strand
reversed, up to the sign that counts the other arrow ends on the strand. -/
theorem auxLin_switch_pair (ε : End) {d : Diagram Unit} (hd : d.Valid) {m m' : Mark}
    (hm : m ∈ d.marks) (hmw : m ≠ Mark.wen) (hm' : m' ∈ d.marks) (hmw' : m' ≠ Mark.wen)
    (hne : m' ≠ m) :
    auxLin K (Sum.inl (Sum.inl ε)) (Finsupp.single (ArrowRel.reattach d m m' true) 1 -
        Finsupp.single (ArrowRel.reattach d m m' false) 1) =
      (((-1 : ℤ) ^ ((wordAt ε d).flatMap (ArrowFlow.rmF m)).countP ArrowOp.isArrowEnd : ℤ) : K) •
        (Finsupp.single (ArrowRel.reattach (d.switch id ε) m m' true) (1 : K) -
          Finsupp.single (ArrowRel.reattach (d.switch id ε) m m' false) 1) := by
  have h1 := ArrowFlow.valid_reattach hd hne.symm hmw hmw' hm hm' true
  have h2 := ArrowFlow.valid_reattach hd hne.symm hmw hmw' hm hm' false
  have a : ∀ b, ArrowOp.aux (Sum.inl (Sum.inl ε)) (ArrowRel.reattach d m m' b) =
      [((-1) ^ (((wordAt ε d).flatMap (ArrowFlow.rmF m)).countP ArrowOp.isArrowEnd +
          (wordAt ε d).count m'),
        ArrowRel.reattach (d.switch id ε) m m' (if m' ∈ wordAt ε d then !b else b))] := by
    intro b
    have hexp : (wordAt ε (ArrowRel.reattach d m m' b)).countP ArrowOp.isArrowEnd =
        ((wordAt ε d).flatMap (ArrowFlow.rmF m)).countP ArrowOp.isArrowEnd +
          (wordAt ε d).count m' := by
      rw [ArrowFlow.reattach_eq, bindMarks_eq_reword, wordAt_reword rfl,
        countP_flatMap_reF hne.symm hmw hmw']
    rw [aux_switch, switch_reattach hd m hmw' b ε, hexp]
  rw [auxLin_sub_eq K h1 h2 (a true) (a false)]
  by_cases hmem : m' ∈ wordAt ε d
  · have hc : (wordAt ε d).count m' = 1 :=
      le_antisymm (hd.count_wordAt_le_one hmw' ε) (List.count_pos_iff.2 hmem)
    rw [if_pos hmem, if_pos hmem, hc, Bool.not_true, Bool.not_false, single_sub_single_eq_smul,
      ← neg_sub (Finsupp.single (ArrowRel.reattach (d.switch id ε) m m' true) (1 : K)),
      smul_neg, ← neg_smul]
    congr 1
    push_cast
    ring
  · have hc : (wordAt ε d).count m' = 0 := List.count_eq_zero.2 hmem
    rw [if_neg hmem, if_neg hmem, hc, add_zero, single_sub_single_eq_smul]

/-- The orientation switch on a diagram of a VI relation: the corresponding diagram of the VI
relation of the diagram with the strand reversed, with a sign that agrees with the directions
of the three edges after the switch. -/
theorem aux_switch_viTerm (ε : End) {d : Diagram Unit} (hd : d.Valid) {v : ℕ}
    (hv : v < d.vertices.length) {m : Mark} (hw : m ≠ Mark.wen) (l : Leg) :
    ∃ τ : ℤ, ArrowOp.aux (Sum.inl (Sum.inl ε))
        (insertAt (End.leg v l) m (d.bindMarks (ArrowFlow.rmF m))) =
        [(τ, insertAt (End.leg v l) m ((d.switch id ε).bindMarks (ArrowFlow.rmF m)))] ∧
      (if d.isOut (End.leg v l) then 1 else -1) * τ =
        (-1) ^ ((wordAt ε d).flatMap (ArrowFlow.rmF m)).countP ArrowOp.isArrowEnd *
          (if (d.switch id ε).isOut (End.leg v l) then 1 else -1) := by
  have hnd := HasSkeleton.nodup_strandEnds hd.1
  obtain ⟨t₀, ht₀, he⟩ := exists_strand_leg hd hv l
  have hndX : (d.bindMarks (ArrowFlow.rmF m)).strandEnds.Nodup := by
    rw [strandEnds_bindMarks]
    exact hnd
  have ht₀X : ArrowFlow.rmS m t₀ ∈ (d.bindMarks (ArrowFlow.rmF m)).strands :=
    List.mem_map_of_mem ht₀
  have hcount : (wordAt ε (insertAt (End.leg v l) m (d.bindMarks (ArrowFlow.rmF m)))).countP
      ArrowOp.isArrowEnd = (wordAt ε (d.bindMarks (ArrowFlow.rmF m))).countP ArrowOp.isArrowEnd +
        if t₀.1 = ε ∨ t₀.2.2 = ε then 1 else 0 :=
    countP_wordAt_insertAt hndX ht₀X he hw ε
  have hwX : wordAt ε (d.bindMarks (ArrowFlow.rmF m)) =
      (wordAt ε d).flatMap (ArrowFlow.rmF m) := by
    rw [bindMarks_eq_reword, wordAt_reword rfl]
  rw [hwX] at hcount
  refine ⟨(-1) ^ (wordAt ε (insertAt (End.leg v l) m
    (d.bindMarks (ArrowFlow.rmF m)))).countP ArrowOp.isArrowEnd, ?_, ?_⟩
  · rw [aux_switch, switch_insertAt_rmF hd]
  · rw [hcount, isOut_switch hnd ht₀ he ε]
    by_cases hε : t₀.1 = ε ∨ t₀.2.2 = ε
    · rw [if_pos hε, if_pos hε]
      cases d.isOut (End.leg v l) <;> simp [pow_succ]
    · rw [if_neg hε, if_neg hε, add_zero, mul_comm]

/-- The orientation switch sends every relation of arrow diagrams into the span of the
relations. -/
theorem auxLin_switch_mem_span_arrowRel (ε : End) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) :
    auxLin K (Sum.inl (Sum.inl ε)) r ∈ Submodule.span K (ArrowRel K o) := by
  have vsw : ∀ {d : Diagram Unit}, d.Valid → (d.switch id ε).Valid :=
    fun {d} hd => (valid_switch id ε d).2 hd
  obtain ⟨htc, hfourT, hri⟩ := auxLin_pairs_mem_span K o (Sum.inl (Sum.inl ε))
    fun d m m₁ hd hm hmw _ _ _ => ⟨_, d.switch id ε, vsw hd,
      congrArg List.length (chords_switch d ε),
      fun m' hm' hmw' hne => auxLin_switch_pair K ε hd hm hmw hm' hmw' hne⟩
  refine forall_mem_arrowRel K o
    (P := fun r => auxLin K (Sum.inl (Sum.inl ε)) r ∈ Submodule.span K (ArrowRel K o))
    ?same ?rename htc hfourT hri ?vi ?cp ?frHead ?w2 ?cw ?tv ?frTail hr
  case same =>
    intro d d' hd hd' h
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have hnd' := HasSkeleton.nodup_strandEnds hd'.1
    refine auxLin_sub_mem_span K o hd hd' (aux_switch ε d) ?_
      (single_sub_single_mem_span_of_same K o (vsw hd) (vsw hd') (h.switch hnd hnd' ε))
    rw [aux_switch, h.wordAt_eq hnd hnd' ε]
  case rename =>
    intro d σ hd hd'
    have e1 := switch_mapMarks hd (Mark.map σ) ε
    have e2 : (wordAt ε (d.mapMarks (Mark.map σ))).countP ArrowOp.isArrowEnd =
        (wordAt ε d).countP ArrowOp.isArrowEnd := by
      rw [mapMarks_eq_reword, wordAt_reword rfl, List.countP_map]
      exact congrArg (fun p => List.countP p (wordAt ε d))
        (funext fun x => by rcases x with (c | c) | u <;> rfl)
    exact auxLin_sub_mem_span K o hd hd' (aux_switch ε d) (by rw [aux_switch, e1, e2])
      (single_sub_single_mem_span_of_rename K o (vsw hd) σ (by rw [← e1]; exact vsw hd'))
  case vi =>
    intro d v m hd hv hm hw
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    rw [auxLin_viTerms_eq K (Sum.inl (Sum.inl ε)) (D := d.switch id ε) _ hd hv hm hw
      (aux_switch_viTerm ε hd hv hw)]
    exact Submodule.smul_mem _ _ (formalSum_viTerms_mem_span K o (vsw hd)
      (by rw [vertices_switch hnd]; exact hv)
      (mem_marks_of_valid hd (vsw hd) (congrArg List.length (chords_switch d ε)) hm hw) hw)
  case cp =>
    intro d k a hd hk ha
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have e : ArrowOp.aux (Sum.inl (Sum.inl ε)) (ArrowRel.cpTerm d k a) =
        [((-1) ^ (wordAt ε (ArrowRel.cpTerm d k a)).countP ArrowOp.isArrowEnd,
          ArrowRel.cpTerm (d.switch id ε) k a)] := by
      rw [aux_switch]
      exact congrArg (fun X => [(_, X)]) (switch_insertAt_rmF hd (End.cap k) (Mark.under a) ε)
    exact auxLin_single_mem_span K o (valid_cpTerm hd hk ha) e
      (single_cpTerm_mem_span K o (vsw hd) (by rw [caps_switch hnd]; exact hk)
        (by rw [chords_switch]; exact ha))
  case frHead =>
    intro ho d c hd hc hd'
    subst ho
    by_cases hb : Before Mark.wen (Mark.under c) d
    · have hsign := countP_wordAt_swapAdj d Mark.wen (Mark.under c) ε
      rcases switch_swapAdj hd (under_ne_wen c) hb ε with ⟨-, e⟩ | ⟨-, e⟩
      · exact auxLin_sub_mem_span K false hd hd' (aux_switch ε d)
          (by rw [aux_switch, hsign, e])
          (single_sub_single_swapAdj_under_mem_span K (vsw hd) (by rw [chords_switch]; exact hc))
      · have hmem := single_sub_single_swapAdj_under_mem_span K (vsw hd') (c := c)
          (by rw [chords_switch]; exact hc)
        rw [e] at hmem
        refine auxLin_sub_mem_span K false hd hd' (aux_switch ε d)
          (by rw [aux_switch, hsign]) ?_
        rw [← neg_sub]
        exact Submodule.neg_mem _ hmem
    · have e : d.mapWords (swapAdj Mark.wen (Mark.under c)) = d := mapWords_eq_self fun w hw => by
        rcases OneArrow.swapAdj_cases Mark.wen (Mark.under c) w with ⟨-, e⟩ | ⟨p, r, hw', -⟩
        · exact e
        · exact absurd ⟨w, hw, p, r, by rw [hw']; simp⟩ hb
      rw [e, sub_self, map_zero]
      exact Submodule.zero_mem _
  case w2 =>
    intro ho d hd hd'
    subst ho
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have hsign : (wordAt ε (d.mapWords dropWens)).countP ArrowOp.isArrowEnd =
        (wordAt ε d).countP ArrowOp.isArrowEnd := by
      rw [mapWords_eq_reword, wordAt_reword rfl, List.countP_eq_length_filter,
        List.countP_eq_length_filter]
      exact congrArg List.length (filter_dropWens _)
    refine auxLin_sub_mem_span K false hd hd' (aux_switch ε d) (by rw [aux_switch, hsign])
      (single_sub_single_mem_span_of_cancelWens_eq K (vsw hd) (vsw hd') ?_)
    rw [mapWords_eq_reword, mapWords_eq_reword, chords_switch, chords_switch]
    exact (reword_switch_reword hnd (φ := dropWens) (χ := Mark.cancelWens)
      (ψ := Mark.cancelWens) (fun t _ _ => Mark.cancelWens_reverse_dropWens t.2.1)
      (fun t _ _ => Mark.cancelWens_dropWens t.2.1) (fun u _ => Mark.cancelWens_dropWens u)
      d.chords d.chords).symm
  case cw =>
    intro ho d k hd hk hnext hd'
    subst ho
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have e := switch_dropAt hnd (End.cap k) ε
    exact auxLin_sub_mem_span K false hd hd' (aux_switch ε d)
      (by rw [aux_switch, countP_wordAt_dropAt hnd hnext ε, e])
      (single_sub_single_dropAt_cap_mem_span K (vsw hd) (by rw [caps_switch hnd]; exact hk)
        (nextTo_switch hnd hnext ε) (by rw [← e]; exact vsw hd'))
  case tv =>
    intro ho d v hd hv h0 h1 h2 hd'
    subst ho
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have hnd0 : (dropAt (End.leg v 0) d).strandEnds.Nodup := by
      rw [strandEnds_dropAt]
      exact hnd
    have hnd1 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).strandEnds.Nodup := by
      rw [strandEnds_dropAt]
      exact hnd0
    have e0 := switch_dropAt hnd (End.leg v 0) ε
    have e1 := switch_dropAt hnd0 (End.leg v 1) ε
    have e2 := switch_dropAt hnd1 (End.leg v 2) ε
    have e : ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
        (d.vertices.modify v not)).switch id ε =
        (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0)
          (d.switch id ε)))).setVertices ((d.switch id ε).vertices.modify v not) := by
      rw [switch_setVertices, e2, e1, e0, vertices_switch hnd]
    have hsign : (wordAt ε ((dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not))).countP
        ArrowOp.isArrowEnd = (wordAt ε d).countP ArrowOp.isArrowEnd := by
      change (wordAt ε (dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d)))).countP ArrowOp.isArrowEnd = _
      rw [countP_wordAt_dropAt hnd1 h2 ε, countP_wordAt_dropAt hnd0 h1 ε,
        countP_wordAt_dropAt hnd h0 ε]
    exact auxLin_sub_mem_span K false hd hd' (aux_switch ε d) (by rw [aux_switch, hsign, e])
      (single_sub_single_dropAt_legs_mem_span K (vsw hd) (by rw [vertices_switch hnd]; exact hv)
        (nextTo_switch hnd h0 ε) (by rw [← e0]; exact nextTo_switch hnd0 h1 ε)
        (by rw [← e0, ← e1]; exact nextTo_switch hnd1 h2 ε) (by rw [← e]; exact vsw hd'))
  case frTail =>
    intro ho d c hd hc hb
    subst ho
    have hd' := ArrowFlow.valid_mapWords_swapAdj hd Mark.wen (Mark.over c)
    have hsign := countP_wordAt_swapAdj d Mark.wen (Mark.over c) ε
    rcases switch_swapAdj hd (over_ne_wen c) hb ε with ⟨hb', e⟩ | ⟨hb', e⟩
    · exact auxLin_add_mem_span K false hd hd' (aux_switch ε d) (by rw [aux_switch, hsign, e])
        (single_add_single_swapAdj_over_mem_span K (vsw hd) (by rw [chords_switch]; exact hc)
          hb')
    · have hmem := single_add_single_swapAdj_over_mem_span K (vsw hd') (c := c)
        (by rw [chords_switch]; exact hc) hb'
      rw [e] at hmem
      refine auxLin_add_mem_span K false hd hd' (aux_switch ε d)
        (by rw [aux_switch, hsign]) ?_
      rw [add_comm]
      exact hmem

/-! ### The deletion of a long strand -/

/-- The deletion of a long strand that carries an arrow end gives zero. -/
theorem aux_delete_of_dead {ε : End} {d : Diagram Unit} (h : Dead ε d) :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr ε))) d = [] := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨w, hs⟩ := strandAt_of_longAt (i := p.1) (j := p.2) hp
  have e : wordAt ε d = w := by
    unfold wordAt
    rw [hs]
  rw [e, ← ArrowOp.length_sub_wenCount] at h2
  change ArrowOp.delete ε d = []
  rw [ArrowFlow.arrowDelete_long ε hs, if_neg fun hw => h2 (by omega)]

/-- The deletion of the edge at an end of a valid arrow diagram, when this is no long strand
with an arrow end, removes the long strand and gives a valid diagram. -/
theorem aux_delete_of_not_dead {ε : End} {d : Diagram Unit} (hd : d.Valid) (h : ¬ Dead ε d) :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr ε))) d = [(1, cutT ε d)] ∧ (cutT ε d).Valid := by
  have h0 : (longAt ε d).isSome → (wordAt ε d).countP ArrowOp.isArrowEnd = 0 := fun hl => by
    by_contra hc
    exact h ⟨hl, hc⟩
  have e := delete_eq_cutT hd ε h0
  refine ⟨?_, e ▸ hd.delete ε⟩
  change ArrowOp.delete ε d = _
  rw [← e]
  cases hl : longAt ε d with
  | none =>
    have e' : d.delete ε = d := by
      rw [e]
      unfold cutT
      rw [hl]
    rw [e']
    unfold ArrowOp.delete
    cases hs : d.strandAt ε with
    | none => rfl
    | some s =>
      obtain ⟨a, w, b⟩ := s
      rcases a with i | a
      · rcases b with j | b
        · rw [longAt_of_strandAt hs] at hl
          cases hl
        · rfl
      · rfl
  | some p =>
    obtain ⟨w, hs⟩ := strandAt_of_longAt (i := p.1) (j := p.2) hl
    have ew : wordAt ε d = w := by
      unfold wordAt
      rw [hs]
    have hw : w.length = wenCount w := by
      have h1 := h0 (by rw [hl]; rfl)
      rw [ew, ← ArrowOp.length_sub_wenCount] at h1
      have hle : wenCount w ≤ w.length := List.count_le_length
      omega
    rw [ArrowFlow.arrowDelete_long ε hs, if_pos hw]

/-- The deletion of a long strand sends the difference of two valid diagrams into the span of
the relations when the two have a long strand with an arrow end at the end together, and the
difference of the two diagrams without the long strand lies in the span otherwise. -/
theorem auxLin_delete_sub_mem_span (ε : End) {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (hiff : Dead ε d' ↔ Dead ε d)
    (hmem : ¬ Dead ε d → (cutT ε d).Valid → (cutT ε d').Valid →
      Finsupp.single (cutT ε d) (1 : K) - Finsupp.single (cutT ε d') 1 ∈
        Submodule.span K (ArrowRel K o)) :
    auxLin K (Sum.inl (Sum.inr (Sum.inr ε))) (Finsupp.single d 1 - Finsupp.single d' 1) ∈
      Submodule.span K (ArrowRel K o) := by
  by_cases hdead : Dead ε d
  · rw [map_sub, auxLin_single_eq_zero K hd (aux_delete_of_dead hdead),
      auxLin_single_eq_zero K hd' (aux_delete_of_dead (hiff.2 hdead)), sub_zero]
    exact Submodule.zero_mem _
  · have h1 := aux_delete_of_not_dead hd hdead
    have h2 := aux_delete_of_not_dead hd' (mt hiff.1 hdead)
    exact auxLin_sub_mem_span K o hd hd' h1.1 h2.1 (hmem hdead h1.2 h2.2)

/-- The deletion of a long strand sends the sum of two valid diagrams into the span of the
relations when the two have a long strand with an arrow end at the end together, and the sum
of the two diagrams without the long strand lies in the span otherwise. -/
theorem auxLin_delete_add_mem_span (ε : End) {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (hiff : Dead ε d' ↔ Dead ε d)
    (hmem : ¬ Dead ε d → (cutT ε d).Valid → (cutT ε d').Valid →
      Finsupp.single (cutT ε d) (1 : K) + Finsupp.single (cutT ε d') 1 ∈
        Submodule.span K (ArrowRel K o)) :
    auxLin K (Sum.inl (Sum.inr (Sum.inr ε))) (Finsupp.single d 1 + Finsupp.single d' 1) ∈
      Submodule.span K (ArrowRel K o) := by
  by_cases hdead : Dead ε d
  · rw [map_add, auxLin_single_eq_zero K hd (aux_delete_of_dead hdead),
      auxLin_single_eq_zero K hd' (aux_delete_of_dead (hiff.2 hdead)), add_zero]
    exact Submodule.zero_mem _
  · have h1 := aux_delete_of_not_dead hd hdead
    have h2 := aux_delete_of_not_dead hd' (mt hiff.1 hdead)
    exact auxLin_add_mem_span K o hd hd' h1.1 h2.1 (hmem hdead h1.2 h2.2)

/-- The deletion of a long strand on the difference of two diagrams with an arrow end
immediately before and immediately after another one: zero for all places of the arrow end, or
the same difference for one diagram without the long strand. -/
theorem exists_auxLin_delete_pair (ε : End) {d : Diagram Unit} {m m₁ : Mark} (hd : d.Valid)
    (hm : m ∈ d.marks) (hmw : m ≠ Mark.wen) (hm₁ : m₁ ∈ d.marks) (hmw₁ : m₁ ≠ Mark.wen)
    (hne₁ : m₁ ≠ m) :
    ∃ (c : K) (D : Diagram Unit), D.Valid ∧ D.chords.length = d.chords.length ∧
      ∀ m' ∈ d.marks, m' ≠ Mark.wen → m' ≠ m →
        auxLin K (Sum.inl (Sum.inr (Sum.inr ε)))
            (Finsupp.single (ArrowRel.reattach d m m' true) 1 -
              Finsupp.single (ArrowRel.reattach d m m' false) 1) =
          c • (Finsupp.single (ArrowRel.reattach D m m' true) (1 : K) -
            Finsupp.single (ArrowRel.reattach D m m' false) 1) := by
  by_cases hdead : Dead ε (d.bindMarks (ArrowFlow.rmF m))
  · refine ⟨0, d, hd, rfl, fun m' hm' hmw' hne => ?_⟩
    rw [zero_smul, map_sub,
      auxLin_single_eq_zero K (ArrowFlow.valid_reattach hd hne.symm hmw hmw' hm hm' true)
        (aux_delete_of_dead ((dead_reattach_iff hne.symm hmw hmw' true).2 hdead)),
      auxLin_single_eq_zero K (ArrowFlow.valid_reattach hd hne.symm hmw hmw' hm hm' false)
        (aux_delete_of_dead ((dead_reattach_iff hne.symm hmw hmw' false).2 hdead)), sub_zero]
  · have hv₁ := ArrowFlow.valid_reattach hd hne₁.symm hmw hmw₁ hm hm₁ true
    have hD := aux_delete_of_not_dead hv₁ (mt (dead_reattach_iff hne₁.symm hmw hmw₁ true).1 hdead)
    refine ⟨1, cutT ε (ArrowRel.reattach d m m₁ true), hD.2, by rw [chords_cutT]; rfl,
      fun m' hm' hmw' hne => ?_⟩
    have hv : ∀ b, (ArrowRel.reattach d m m' b).Valid :=
      ArrowFlow.valid_reattach hd hne.symm hmw hmw' hm hm'
    have a : ∀ b, ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr ε))) (ArrowRel.reattach d m m' b) =
        [(1, ArrowRel.reattach (cutT ε (ArrowRel.reattach d m m₁ true)) m m' b)] := by
      intro b
      rw [(aux_delete_of_not_dead (hv b)
        (mt (dead_reattach_iff hne.symm hmw hmw' b).1 hdead)).1,
        cutT_reattach ε d hne₁.symm m' b]
    rw [auxLin_sub_eq K (hv true) (hv false) (a true) (a false), Int.cast_one, one_smul]

/-- The deletion of a long strand sends every relation of arrow diagrams into the span of the
relations. -/
theorem auxLin_delete_mem_span_arrowRel (ε : End) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) :
    auxLin K (Sum.inl (Sum.inr (Sum.inr ε))) r ∈ Submodule.span K (ArrowRel K o) := by
  obtain ⟨htc, hfourT, hri⟩ := auxLin_pairs_mem_span K o (Sum.inl (Sum.inr (Sum.inr ε)))
    fun d m m₁ hd hm hmw hm₁ hmw₁ hne₁ => exists_auxLin_delete_pair K ε hd hm hmw hm₁ hmw₁ hne₁
  refine forall_mem_arrowRel K o
    (P := fun r => auxLin K (Sum.inl (Sum.inr (Sum.inr ε))) r ∈ Submodule.span K (ArrowRel K o))
    ?same ?rename htc hfourT hri ?vi ?cp ?frHead ?w2 ?cw ?tv ?frTail hr
  case same =>
    intro d d' hd hd' h
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have hnd' := HasSkeleton.nodup_strandEnds hd'.1
    exact auxLin_delete_sub_mem_span K o ε hd hd'
      (dead_congr (by unfold longAt; rw [h.strandAt_eq hd' ε]) (by rw [h.wordAt_eq hnd hnd' ε]))
      fun _ hv hv' => single_sub_single_mem_span_of_same K o hv hv' (h.cutT hd' ε)
  case rename =>
    intro d σ hd hd'
    refine auxLin_delete_sub_mem_span K o ε hd hd'
      (dead_congr (by rw [mapMarks_eq_reword, longAt_reword]) ?_) fun _ hv hv' => ?_
    · rw [mapMarks_eq_reword, wordAt_reword rfl, List.countP_map]
      exact congrArg (fun p => List.countP p (wordAt ε d))
        (funext fun x => by rcases x with (c | c) | u <;> rfl)
    · have e : cutT ε (d.mapMarks (Mark.map σ)) = (cutT ε d).mapMarks (Mark.map σ) := by
        rw [mapMarks_eq_reword, mapMarks_eq_reword, cutT_reword, chords_cutT]
      rw [e] at hv' ⊢
      exact single_sub_single_mem_span_of_rename K o hv σ hv'
  case vi =>
    intro d v m hd hv hm hw
    by_cases hdead : Dead ε (d.bindMarks (ArrowFlow.rmF m))
    · rw [auxLin_formalSum_eq_zero K _ _ ?_ ?_]
      · exact Submodule.zero_mem _
      · intro t ht
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        exact valid_viTerm hd hv hm hw l
      · intro t ht
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        exact aux_delete_of_dead ((dead_insertAt_iff (leg_ne_tangle v l) m).2 hdead)
    · have alive : ∀ l : Leg,
          ¬ Dead ε (insertAt (End.leg v l) m (d.bindMarks (ArrowFlow.rmF m))) :=
        fun l => mt (dead_insertAt_iff (leg_ne_tangle v l) m).1 hdead
      have hD := aux_delete_of_not_dead (valid_viTerm hd hv hm hw 0) (alive 0)
      have hchords : (cutT ε (insertAt (End.leg v 0) m
          (d.bindMarks (ArrowFlow.rmF m)))).chords.length = d.chords.length := by
        rw [chords_cutT]
        rfl
      have key : ∀ l : Leg, ∃ τ : ℤ,
          ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr ε)))
              (insertAt (End.leg v l) m (d.bindMarks (ArrowFlow.rmF m))) =
            [(τ, insertAt (End.leg v l) m ((cutT ε (insertAt (End.leg v 0) m
              (d.bindMarks (ArrowFlow.rmF m)))).bindMarks (ArrowFlow.rmF m)))] ∧
          (if d.isOut (End.leg v l) then 1 else -1) * τ =
            1 * (if (cutT ε (insertAt (End.leg v 0) m
              (d.bindMarks (ArrowFlow.rmF m)))).isOut (End.leg v l) then 1 else -1) := by
        intro l
        refine ⟨1, ?_, ?_⟩
        · rw [(aux_delete_of_not_dead (valid_viTerm hd hv hm hw l) (alive l)).1,
            cutT_insertAt_rmF ε d (leg_ne_tangle v l) (leg_ne_tangle v 0) m]
        · rw [mul_one, one_mul, isOut_cutT
            (HasSkeleton.nodup_strandEnds (valid_viTerm hd hv hm hw 0).1) ε (leg_ne_tangle v l),
            isOut_insertAt, bindMarks_eq_reword, isOut_reword]
      rw [auxLin_viTerms_eq K _ 1 hd hv hm hw key]
      exact Submodule.smul_mem _ _ (formalSum_viTerms_mem_span K o hD.2
        (by rw [vertices_cutT]; exact hv) (mem_marks_of_valid hd hD.2 hchords hm hw) hw)
  case cp =>
    intro d k a hd hk ha
    have hv := valid_cpTerm hd hk ha
    by_cases hdead : Dead ε (ArrowRel.cpTerm d k a)
    · rw [auxLin_single_eq_zero K hv (aux_delete_of_dead hdead)]
      exact Submodule.zero_mem _
    · have hD := aux_delete_of_not_dead hv hdead
      have e : cutT ε (ArrowRel.cpTerm d k a) =
          ArrowRel.cpTerm (cutT ε (ArrowRel.cpTerm d k a)) k a :=
        cutT_insertAt_rmF ε d (cap_ne_tangle k) (cap_ne_tangle k) (Mark.under a)
      refine auxLin_single_mem_span K o hv hD.1 ?_
      rw [e]
      exact single_cpTerm_mem_span K o hD.2 (by rw [caps_cutT]; exact hk)
        (by rw [chords_cutT]; exact ha)
  case frHead =>
    intro ho d c hd hc hd'
    subst ho
    refine auxLin_delete_sub_mem_span K false ε hd hd'
      (dead_congr (by rw [mapWords_eq_reword, longAt_reword]) (countP_wordAt_swapAdj d _ _ ε))
      fun _ hv _ => ?_
    have e : cutT ε (d.mapWords (swapAdj Mark.wen (Mark.under c))) =
        (cutT ε d).mapWords (swapAdj Mark.wen (Mark.under c)) := by
      rw [mapWords_eq_reword, mapWords_eq_reword, cutT_reword, chords_cutT]
    rw [e]
    exact single_sub_single_swapAdj_under_mem_span K hv (by rw [chords_cutT]; exact hc)
  case w2 =>
    intro ho d hd hd'
    subst ho
    refine auxLin_delete_sub_mem_span K false ε hd hd'
      (dead_congr (by rw [mapWords_eq_reword, longAt_reword]) ?_) fun _ hv _ => ?_
    · rw [mapWords_eq_reword, wordAt_reword rfl, List.countP_eq_length_filter,
        List.countP_eq_length_filter]
      exact congrArg List.length (filter_dropWens _)
    · have e : cutT ε (d.mapWords dropWens) = (cutT ε d).mapWords dropWens := by
        rw [mapWords_eq_reword, mapWords_eq_reword, cutT_reword, chords_cutT]
      rw [e]
      exact single_sub_single_dropWens_mem_span K hv
  case cw =>
    intro ho d k hd hk hnext hd'
    subst ho
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    refine auxLin_delete_sub_mem_span K false ε hd hd'
      (dead_congr (longAt_dropAt _ d ε) (countP_wordAt_dropAt hnd hnext ε)) fun _ hv hv' => ?_
    rw [cutT_dropAt (cap_ne_tangle k)] at hv' ⊢
    exact single_sub_single_dropAt_cap_mem_span K hv (by rw [caps_cutT]; exact hk)
      (nextTo_cutT hnd ε (cap_ne_tangle k) hnext) hv'
  case tv =>
    intro ho d v hd hv h0 h1 h2 hd'
    subst ho
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have hnd0 : (dropAt (End.leg v 0) d).strandEnds.Nodup := by
      rw [strandEnds_dropAt]
      exact hnd
    have hnd1 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).strandEnds.Nodup := by
      rw [strandEnds_dropAt]
      exact hnd0
    have e : cutT ε ((dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not)) =
        (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0)
          (cutT ε d)))).setVertices ((cutT ε d).vertices.modify v not) := by
      rw [cutT_setVertices, cutT_dropAt (leg_ne_tangle v 2), cutT_dropAt (leg_ne_tangle v 1),
        cutT_dropAt (leg_ne_tangle v 0), vertices_cutT]
    refine auxLin_delete_sub_mem_span K false ε hd hd' (dead_congr ?_ ?_) fun _ hv₀ hv' => ?_
    · change longAt ε (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))) = _
      rw [longAt_dropAt, longAt_dropAt, longAt_dropAt]
    · change (wordAt ε (dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d)))).countP ArrowOp.isArrowEnd = _
      rw [countP_wordAt_dropAt hnd1 h2 ε, countP_wordAt_dropAt hnd0 h1 ε,
        countP_wordAt_dropAt hnd h0 ε]
    · rw [e] at hv' ⊢
      exact single_sub_single_dropAt_legs_mem_span K hv₀ (by rw [vertices_cutT]; exact hv)
        (nextTo_cutT hnd ε (leg_ne_tangle v 0) h0)
        (by rw [← cutT_dropAt (leg_ne_tangle v 0)]
            exact nextTo_cutT hnd0 ε (leg_ne_tangle v 1) h1)
        (by rw [← cutT_dropAt (leg_ne_tangle v 0), ← cutT_dropAt (leg_ne_tangle v 1)]
            exact nextTo_cutT hnd1 ε (leg_ne_tangle v 2) h2) hv'
  case frTail =>
    intro ho d c hd hc hb
    subst ho
    have hnd := HasSkeleton.nodup_strandEnds hd.1
    have hd' := ArrowFlow.valid_mapWords_swapAdj hd Mark.wen (Mark.over c)
    refine auxLin_delete_add_mem_span K false ε hd hd'
      (dead_congr (by rw [mapWords_eq_reword, longAt_reword]) (countP_wordAt_swapAdj d _ _ ε))
      fun hdead hv _ => ?_
    have e : cutT ε (d.mapWords (swapAdj Mark.wen (Mark.over c))) =
        (cutT ε d).mapWords (swapAdj Mark.wen (Mark.over c)) := by
      rw [mapWords_eq_reword, mapWords_eq_reword, cutT_reword, chords_cutT]
    rw [e]
    exact single_add_single_swapAdj_over_mem_span K hv (by rw [chords_cutT]; exact hc)
      (before_cutT hnd (over_ne_wen c) hdead hb)

end ArrowSpace

end WFoamB
