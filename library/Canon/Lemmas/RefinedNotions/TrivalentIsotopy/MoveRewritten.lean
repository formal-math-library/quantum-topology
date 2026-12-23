import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Renumbered
import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves

/-!
# The Reidemeister moves on renumbered diagrams

A Reidemeister move applied to two Gauss diagrams that describe the same diagram in the plane gives
two such Gauss diagrams again, when it is applied at the same crossings.

## Main results

* `RefinedNotions.TrivalentIsotopy.isRewritten_of_numbers₂`: two numberings of the crossings of a
  diagram describe the same diagram in the plane.
* `RefinedNotions.TrivalentIsotopy.exists_numbers_swapMarks`,
  `RefinedNotions.TrivalentIsotopy.isRewritten_removeChords`,
  `RefinedNotions.TrivalentIsotopy.isRewritten_slide_of_numbers`.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG

variable {d d' e e' : Diagram Bool} {f f' : ℕ → ℕ} {s : ℕ → Bool}

/-- Two numberings of the crossings of a diagram describe the same diagram in the plane. -/
theorem isRewritten_of_numbers₂ (h : Numbers f s d e) (h' : Numbers f' s d e') :
    IsRewritten e e' := by
  set g : ℕ → ℕ := fun i => f' (Function.invFunOn f (names d) i) with hg
  have hgf : ∀ c ∈ names d, g (f c) = f' c := fun c hc =>
    congrArg f' (h.injOn.leftInvOn_invFunOn hc)
  have hr : e.relabel g e'.chords = e' := by
    conv_lhs => rw [← h.relabel_eq]
    conv_rhs => rw [← h'.relabel_eq]
    unfold Diagram.relabel
    rw [reword_reword]
    refine reword_congr (fun w hw => ?_) _
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    rcases mark_cases (mem_marks_of_mem_words hw hx) with ⟨c, hc, rfl | rfl⟩ | rfl
    · exact congrArg Mark.over (hgf c hc)
    · exact congrArg Mark.under (hgf c hc)
    · rfl
  rw [← hr]
  refine isRewritten_relabel h.valid (hr ▸ h'.valid) fun i hi => ?_
  obtain ⟨c, hc, -, rfl⟩ := h.exists_name hi
  rw [hgf c (Or.inl hc)]
  have h1 := (h.sgn_eq c (Or.inl hc)).trans (h'.sgn_eq c (Or.inl hc)).symm
  unfold sgn at h1
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h'.lt (Or.inl hc))] at h1
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h'.lt (Or.inl hc)), h1]

/-- An exchange of two numbers is undone by the same exchange. -/
theorem renumber_symm (h : Renumber d d') : Renumber d' d := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  have hl : (d.swapChords a b).chords.length = d.chords.length := length_filterMap_swap ha hb
  have h0 : d.relabel id d.chords = d := by
    have h1 : Mark.map id = id := funext fun x => by rcases x with (c | c) | ⟨⟩ <;> rfl
    unfold Diagram.relabel
    rw [reword_eq, h1, mapWords_eq_self fun w _ => List.map_id w]
    rfl
  have e := swapChords_swapChords_relabel (d := d) (f := id) ha hb
  rw [h0] at e
  exact ⟨a, List.mem_range.2 (hl ▸ ha), b, List.mem_range.2 (hl ▸ hb), e.symm⟩

/-- Diagrams that describe the same diagram in the plane do so in either order. -/
theorem IsRewritten.symm (h : IsRewritten d d') : IsRewritten d' d := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (h.imp ChordRel.relisted_symm renumber_symm) ih

/-! ### The moves on relisted diagrams -/

theorem relisted_removeChords (h : Relisted d d') (hd : d.Valid) (hd' : d'.Valid) (cs : List ℕ) :
    Relisted (d.removeChords cs) (d'.removeChords cs) := by
  rw [removeChords_eq_kept hd, removeChords_eq_kept hd', h.2.2.2.1]
  generalize (Finset.range d.chords.length).filter (fun c => c ∉ cs) = S
  have hk : ∀ w : List Mark, Mark.keep S w =
      w.flatMap fun x => if Mark.within S x then [x.map (rank S)] else [] := fun w => by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.flatMap_cons, ← ih, Mark.keep, Mark.keep, List.filter_cons]
      split_ifs <;> rfl
  unfold Diagram.kept
  rw [funext hk, h.2.2.2.1]
  exact relisted_reword h

theorem relisted_insertAt (h : Relisted d d') (ε : End) (x : Mark) :
    Relisted (insertAt ε x d) (insertAt ε x d') :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

theorem relisted_setChords (h : Relisted d d') (cs : List Bool) :
    Relisted (d.setChords cs) (d'.setChords cs) :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2⟩

theorem relisted_slid (h : Relisted d d') (up : Bool) (v : ℕ) (l : Leg) (c c₁ c₂ : ℕ) (q : Bool) :
    Relisted (slid up v l c c₁ c₂ q d) (slid up v l c c₁ c₂ q d') := by
  refine relisted_insertAt (relisted_insertAt ?_ _ _) _ _
  rw [bindMarks_eq_reword, bindMarks_eq_reword, h.2.2.2.1]
  exact relisted_reword h

theorem slide_eq_slid (up : Bool) (v : ℕ) (l : Leg) (c : ℕ) (d : Diagram Bool) :
    slide up v l c d = (slid up v l c c d.chords.length
      ((sgn d c == (d.strandFrom (End.leg v l)).isSome) == up) d).setChords
        (slide up v l c d).chords := by
  unfold slide slid slidMark pair
  simp only [← legMark_def, ← pieceMark_def]
  rfl

theorem relisted_slide (h : Relisted d d') (up : Bool) (v : ℕ) (l : Leg) (c : ℕ) :
    Relisted (slide up v l c d) (slide up v l c d') := by
  have ha : ∀ ε, (d'.strandFrom ε).isSome = (d.strandFrom ε).isSome := fun ε => by
    rw [Bool.eq_iff_iff]
    simp only [strandFrom, List.find?_isSome, h.2.2.2.2.1.mem_iff]
  have hs : sgn d' c = sgn d c := by unfold sgn; rw [h.2.2.2.1]
  have hc : (slide up v l c d').chords = (slide up v l c d).chords := by
    show d'.chords.set c _ ++ [_] = d.chords.set c _ ++ [_]
    simp only [ha, hs, h.2.2.2.1]
  have e := slide_eq_slid up v l c d'
  rw [hc, ha, hs, h.2.2.2.1] at e
  rw [e, slide_eq_slid up v l c d]
  exact relisted_setChords (relisted_slid h up v l c c d.chords.length _) _

/-! ### The moves on renumbered diagrams -/

variable {D : Diagram Bool}

/-- Two marks are exchanged in two diagrams with other numbers of the crossings. -/
theorem exists_numbers_swapMarks {x y : Mark} (hx : x ∈ d.marks) (hy : y ∈ d.marks)
    (h : ∃ D, IsPlain D ∧ Numbers f (sgn d) d D ∧ Relisted D d') :
    ∃ D, IsPlain D ∧ Numbers f (sgn (d.swapMarks x y)) (d.swapMarks x y) D ∧
      Relisted D (d'.swapMarks (x.map f) (y.map f)) := by
  obtain ⟨D, hD, h, hr⟩ := h
  have hm : ∀ z ∈ d.marks, z.map f ∈ D.marks := fun z hz => h.marks_eq ▸ List.mem_map_of_mem hz
  have hD' := hD.swapMarks (hm x hx) (hm y hy)
  exact ⟨_, hD', h.mapMarks (fun z hz => h.swapFun_map hx hy hz) hD'.valid, relisted_mapMarks hr _⟩

/-- Crossings are removed from two diagrams with other numbers of the crossings. -/
theorem isRewritten_removeChords (h : Numbers f (sgn d) d D) (hr : Relisted D d') (hd : d.Valid)
    (hd' : d'.Valid) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < d.chords.length) :
    IsRewritten (d.removeChords cs) (d'.removeChords (cs.map f)) := by
  have hn : ∀ c ∈ cs, c ∈ names d := fun c hc => .inl (hd.mem_marks (hcs c hc)).1
  obtain ⟨f₁, h₁⟩ := (numbers_self hd).without hn
  obtain ⟨f₂, h₂⟩ := h.without hn
  rw [List.map_id] at h₁
  exact (isRewritten_of_numbers₂ h₁ h₂).tail (.inl (relisted_removeChords hr h.valid hd' _))

/-- The fourth move on two diagrams with other numbers of the crossings. -/
theorem isRewritten_slide_of_numbers (h : Numbers f (sgn d) d D) (hr : Relisted D d')
    (hd : IsDiagram d) (hd' : IsDiagram d') {up : Bool} {v c : ℕ} {l : Leg}
    (hv : v < d.vertices.length) (hc : c < d.chords.length)
    (hx : NextTo (legMark up c) (End.leg v l) d) :
    IsRewritten (slide up v l c d) (slide up v l (f c) d') := by
  obtain ⟨s, hs, hs₁, hs₂⟩ : ∃ s : ℕ → Bool, (∀ k < d.chords.length, s k = sgn d k) ∧
      (s d.chords.length = if (d.strandFrom (End.leg v l)).isSome !=
        (d.strandFrom (End.leg v (l + 1))).isSome then s c else !s c) ∧
      (s (d.chords.length + 1) = if (d.strandFrom (End.leg v l)).isSome !=
        (d.strandFrom (End.leg v (l + 2))).isSome then s c else !s c) := by
    refine ⟨fun k => if k < d.chords.length then sgn d k else if k = d.chords.length then
      (if (d.strandFrom (End.leg v l)).isSome != (d.strandFrom (End.leg v (l + 1))).isSome
        then sgn d c else !sgn d c) else
      (if (d.strandFrom (End.leg v l)).isSome != (d.strandFrom (End.leg v (l + 2))).isSome
        then sgn d c else !sgn d c), fun k hk => if_pos hk, ?_, ?_⟩ <;> simp [hc]
  have hn : ∀ k ∈ names d, k < d.chords.length := fun k hk => (numbers_self hd.1).lt hk
  have h₁ : Numbers id s d d := ⟨hd.1, relabel_eq_self hd.1 fun _ _ => rfl, fun _ _ _ _ h => h,
    fun k hk => (hs k (hn k hk)).symm⟩
  have h₂ : Numbers f s d D := ⟨h.valid, h.relabel_eq, h.injOn,
    fun k hk => (h.sgn_eq k hk).trans (hs k (hn k hk)).symm⟩
  have n₁ : d.chords.length ∉ names d := fun h => (hn _ h).false
  have n₂ : d.chords.length + 1 ∉ names d := fun h => by have := hn _ h; omega
  obtain ⟨f₁, -, -, -, h₁⟩ := h₁.exists_slide hd hv hx n₁ n₂ (by omega) (fun _ => rfl) hs₁ hs₂ rfl
  obtain ⟨f₂, -, -, -, h₂⟩ := h₂.exists_slide (hd'.relisted (ChordRel.relisted_symm hr)) hv hx
    n₁ n₂ (by omega) (fun _ => rfl) hs₁ hs₂ rfl
  exact (isRewritten_of_numbers₂ h₁ h₂).tail (.inl (relisted_slide hr up v l (f c)))

end RefinedNotions.TrivalentIsotopy
