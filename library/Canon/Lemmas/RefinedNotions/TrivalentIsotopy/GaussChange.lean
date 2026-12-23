/-
Local changes of a sliced picture and its Gauss diagram.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.FitsWord
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.LinksDetermine
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.MarkColours
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Renumbered

/-!
# Local changes of a picture and its Gauss diagram

The Gauss diagram of a numbered picture is determined by the values that fit the picture. So a local
change of a picture, seen on the values at the rows where it takes place, tells how the Gauss
diagram changes.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `relisted_of_fits`, `relisted_gauss`: a Gauss diagram is that of a picture when values that follow
  it fit the picture.
* `isRewritten_of_change`: a local change with the same crossings does not change the Gauss diagram.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

/-- The signs of the vertices of a numbered picture do not depend on the order in which they are
met. -/
theorem vertices_gauss {t : List (TangleEnd Label)} {w w' : Picture [] t} (hw : IsNumbered w)
    (h : (couponsOf w'.1).Perm (couponsOf w.1)) : (gauss w').vertices = (gauss w).vertices := by
  change (List.range (couponsOf w'.1).length).map _ = (List.range (couponsOf w.1).length).map _
  rw [h.length_eq]
  refine List.map_congr_left fun n hn => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (hw.vertices.mem_iff.2 hn)
  rw [find?_number hw.nodup_numbers hk,
    find?_number ((h.map _).nodup_iff.2 hw.nodup_numbers) (h.mem_iff.2 hk)]

theorem sides_gauss_perm {t : List (TangleEnd Label)} {w w' : Picture [] t}
    (h : (couponsOf w'.1).Perm (couponsOf w.1)) (b : Bool) :
    (sides b (gauss w')).Perm (sides b (gauss w)) :=
  ((hasSides_read w'.2).perm b).trans ((List.Perm.append_left _ (h.flatMap_right _)).trans
    ((hasSides_read w.2).perm b).symm)

/-- A Gauss diagram `D` with the ends, the vertices and the number of closed components of `gauss w`
is that of `w'`, when values that follow it fit `w'`. -/
theorem relisted_of_fits {t : List (TangleEnd Label)} {w w' : Picture [] t} (hw : IsNumbered w)
    (hw' : IsNumbered w') (hv : (couponsOf w'.1).Perm (couponsOf w.1))
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {D : Diagram Bool}
    (hends : D.ends = (gauss w).ends) (hvert : D.vertices = (gauss w).vertices)
    (hcaps : D.caps = (gauss w).caps) (hchords : D.chords = (gauss w').chords)
    (hm : D.marks.Perm (gauss w').marks) (hs : ∀ b, sides b D = sides b (gauss w))
    (hl : D.loops.length = (gauss w).loops.length)
    (hcol : ∀ k (hk : k < D.loops.length), ∀ x ∈ D.loops[k], colour w'.1 x = .loop k)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      Follows ι F E E D → FitsWord ι F E 0 w'.1 [] (topRow E t.length)) :
    Relisted D (gauss w') := by
  have ho := isOpen_of_valid hw.valid hw.wen_notMem
  have ho' := isOpen_of_valid hw'.valid hw'.wen_notMem
  have h1 : (gauss w').ends = (gauss w).ends :=
    (hasSides_read w'.2).ends.trans (hasSides_read w.2).ends.symm
  have h2 : (gauss w').caps = (gauss w).caps :=
    (hasSides_read w'.2).caps.trans (hasSides_read w.2).caps.symm
  have hs₀ : ∀ D : Diagram Bool, D.starts = sides false D ∧ D.stops = sides true D :=
    fun _ => ⟨rfl, rfl⟩
  have hm' : ∀ x, x ∈ (gauss w').marks ↔ x ∈ D.marks := fun x => hm.mem_iff.symm
  have hs₁ : ∀ ε, ε ∈ (gauss w').starts ↔ ε ∈ D.starts := fun ε => by
    rw [(hs₀ _).1, (hs₀ _).1, hs, (sides_gauss_perm hv _).mem_iff]
  have hs₂ : ∀ ε, ε ∈ (gauss w').stops ↔ ε ∈ D.stops := fun ε => by
    rw [(hs₀ _).2, (hs₀ _).2, hs, (sides_gauss_perm hv _).mem_iff]
  have hD : IsOpen D := by
    refine ⟨hm.nodup_iff.2 ho'.marks, List.nodup_iff_count_le_one.2 fun ε => ?_⟩
    have h3 := List.nodup_iff_count_le_one.1 ho.ends ε
    rw [count_strandEnds, (hs₀ _).1, (hs₀ _).2] at h3 ⊢
    rwa [hs, hs]
  have h3 : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α),
      Function.Involutive ι → Follows ι F E E D → Follows ι F E E (gauss w') :=
    fun α ι F E hι hF => (hw'.follows_gauss_iff hι).2 (h α ι F E hι hF)
  refine relisted_of_follows hD ho' (h1.trans hends.symm) ((vertices_gauss hw hv).trans hvert.symm)
    (h2.trans hcaps.symm) hchords.symm hm' hs₁ hs₂ h3 (hlen.trans hl.symm)
    (f := fun x => match colour w'.1 x with | .loop k => k | .edge => 0) (fun k hk x hx => ?_)
    fun k hk x hx => ?_
  · rw [hcol k hk x hx]
  · rw [hw'.colour_of_mem hk hx]

/-- **The frame for the local moves**: the Gauss diagram of `w`, with its marks renamed by `ρ`, is
that of `w'`, when values that fit `w` after the renaming fit `w'`. -/
theorem relisted_gauss {t : List (TangleEnd Label)} {w w' : Picture [] t} (hw : IsNumbered w)
    (hw' : IsNumbered w') (hv : (couponsOf w'.1).Perm (couponsOf w.1))
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {ρ : Mark → Mark}
    (hρ : ((gauss w).marks.map ρ).Perm (gauss w').marks)
    (hcol : ∀ x ∈ (gauss w).marks, colour w'.1 (ρ x) = colour w.1 x)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      FitsWord ι (fun x => F (ρ x)) E 0 w.1 [] (topRow E t.length) →
        FitsWord ι F E 0 w'.1 [] (topRow E t.length)) :
    Relisted (((gauss w).mapMarks ρ).setChords (gauss w').chords) (gauss w') := by
  have key : ∀ (d : Diagram Bool) (cs : List Bool), ((d.mapMarks ρ).setChords cs).ends = d.ends ∧
      ((d.mapMarks ρ).setChords cs).vertices = d.vertices ∧
      ((d.mapMarks ρ).setChords cs).caps = d.caps ∧ ((d.mapMarks ρ).setChords cs).chords = cs ∧
      ((d.mapMarks ρ).setChords cs).marks = d.marks.map ρ ∧
      (∀ b, sides b ((d.mapMarks ρ).setChords cs) = sides b d) ∧
      ((d.mapMarks ρ).setChords cs).loops = d.loops.map (List.map ρ) := fun d cs =>
    ⟨rfl, rfl, rfl, rfl, marks_mapMarks ρ d, fun b => by
      simp [sides, mapMarks, setChords, setStrands, setLoops], rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := key (gauss w) (gauss w').chords
  have h8 : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      Follows ι F E E (((gauss w).mapMarks ρ).setChords (gauss w').chords) →
        FitsWord ι F E 0 w'.1 [] (topRow E t.length) := fun α ι F E hι hF =>
    h α ι F E hι ((hw.follows_gauss_iff hι).1 (follows_mapMarks.1 hF))
  refine relisted_of_fits hw hw' hv hlen h1 h2 h3 h4 (by rwa [h5]) h6 (by rw [h7, List.length_map])
    (fun k hk x hx => ?_) h8
  simp only [h7, List.length_map] at hk
  simp only [h7, List.getElem_map] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [hcol y (mem_marks.2 (Or.inr ⟨_, List.getElem_mem hk, hy⟩)), hw.colour_of_mem hk hy]

/-- The sign of a crossing and the colours of its upper and of its lower strand. -/
def crossingData (x : TangleEnd Label × TangleEnd Label × Bool) : Bool × Label × Label :=
  (crossingSign x, if x.2.2 then (x.1.1, x.2.1.1) else (x.2.1.1, x.1.1))

theorem colour_eq (w : List (SimpleTangle Label Vertex)) (c : ℕ) :
    colour w (Mark.over c) = ((crossed w)[c]?.map crossingData).elim .edge (fun x => x.2.1) ∧
      colour w (Mark.under c) = ((crossed w)[c]?.map crossingData).elim .edge fun x => x.2.2 := by
  simp only [colour]
  rcases (crossed w)[c]? with _ | ⟨a, b, _ | _⟩ <;> exact ⟨rfl, rfl⟩

/-- **Pictures with the same crossings, numbered otherwise, have the same Gauss diagram.** The
crossing number `c` of `w` is the crossing number `f c` of `w'`. -/
theorem isRewritten_gauss {t : List (TangleEnd Label)} {w w' : Picture [] t} (hw : IsNumbered w)
    (hw' : IsNumbered w') (hv : (couponsOf w'.1).Perm (couponsOf w.1))
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {f : ℕ → ℕ}
    (hf : ((List.range (crossed w.1).length).map f).Perm (List.range (crossed w'.1).length))
    (hc : ∀ c < (crossed w.1).length,
      (crossed w'.1)[f c]?.map crossingData = (crossed w.1)[c]?.map crossingData)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      FitsWord ι (fun x => F (x.map f)) E 0 w.1 [] (topRow E t.length) →
        FitsWord ι F E 0 w'.1 [] (topRow E t.length)) : IsRewritten (gauss w) (gauss w') := by
  have h1 : Relisted ((gauss w).relabel f (gauss w').chords) (gauss w') := by
    refine relisted_gauss hw hw' hv hlen (ρ := Mark.map f) ?_ (fun x hx => ?_) h
    · refine (hw.marks_perm.map _).trans (List.Perm.trans ?_ hw'.marks_perm.symm)
      rw [length_chords_gauss, length_chords_gauss]
      exact map_allMarks hf
    · obtain ⟨c, hc', rfl | rfl⟩ := mem_allMarks (hw.marks_perm.subset hx) <;>
        rw [length_chords_gauss] at hc'
      · change colour w'.1 (Mark.over (f c)) = colour w.1 (Mark.over c)
        rw [(colour_eq _ _).1, (colour_eq _ _).1, hc c hc']
      · change colour w'.1 (Mark.under (f c)) = colour w.1 (Mark.under c)
        rw [(colour_eq _ _).2, (colour_eq _ _).2, hc c hc']
  have h2 := valid_of_relisted (ChordRel.relisted_symm h1) hw'.valid
  refine (isRewritten_relabel hw.valid h2 fun c hc' => ?_).tail (Or.inl h1)
  rw [length_chords_gauss] at hc'
  rw [chords_gauss, chords_gauss, List.getElem?_map, List.getElem?_map]
  have h3 := congrArg (Option.map Prod.fst) (hc c hc')
  rw [Option.map_map, Option.map_map] at h3
  exact h3

/-- **A local change with the same crossings**, numbered otherwise, does not change the Gauss
diagram. The crossing number `c` of `M` is the crossing number `g c` of `M'`. -/
theorem isRewritten_of_change {t : List (TangleEnd Label)} {w w' : Picture [] t} (hw : IsNumbered w)
    (hw' : IsNumbered w') (hlen : (gauss w').loops.length = (gauss w).loops.length)
    {B C M M' : List (SimpleTangle Label Vertex)} {p q : List (TangleEnd Label)}
    (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ M'.map (Layer.whisker p q) ++ C) (hM : M ≠ [])
    (hv : (couponsOf M').Perm (couponsOf M)) {g : ℕ → ℕ}
    (hg : ((List.range (crossed M).length).map g).Perm (List.range (crossed M').length))
    (hc : ∀ c < (crossed M).length,
      (crossed M')[g c]?.map crossingData = (crossed M)[c]?.map crossingData)
    (h : ∀ (α : Type) (ι : α → α) (F F' : Mark → Bool → α) (E : End → α) (n : ℕ),
      Function.Involutive ι → (∀ c < (crossed M).length, ∀ o,
        F' (pieceMark o (n + g c)) = F (pieceMark o (n + c))) →
        ∀ u v, FitsWord ι F E n M u v → FitsWord ι F' E n M' u v) :
    IsRewritten (gauss w) (gauss w') := by
  have hm : (crossed M').length = (crossed M).length := by simpa using hg.length_eq.symm
  obtain ⟨n, hn⟩ : ∃ n, (crossed B).length = n := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun c => if n ≤ c ∧ c < n + (crossed M).length then
    n + g (c - n) else c := ⟨_, rfl⟩
  have f₀ : ∀ c < n, f c = c := fun c h => by simp [hf]; omega
  have f₁ : ∀ c < (crossed M).length, f (n + c) = n + g c := fun c h => by simp [hf, h]
  have f₂ : ∀ c, f (n + (crossed M).length + c) = n + (crossed M).length + c := fun c => by
    simp [hf]
  have hw₁ : crossed w.1 = crossed B ++ crossed M ++ crossed C := by
    rw [e, crossed_append, crossed_append, crossed_whisker]
  have hw₂ : crossed w'.1 = crossed B ++ crossed M' ++ crossed C := by
    rw [e', crossed_append, crossed_append, crossed_whisker]
  refine isRewritten_gauss hw hw' ?_ hlen (f := f) ?_ (fun c hc' => ?_) fun α ι F E hι => ?_
  · simpa [e, e'] using (hv.append_left _).append_right _
  · rw [hw₁, hw₂]
    simp only [List.length_append, hm, hn]
    rw [List.range_add, List.range_add, List.map_append, List.map_append, List.map_map,
      List.map_map]
    refine ((List.Perm.of_eq ?_).append ?_).append (List.Perm.of_eq ?_)
    · exact (List.map_congr_left fun c hc => f₀ c (List.mem_range.1 hc)).trans (List.map_id _)
    · have := (hm ▸ hg).map (n + ·)
      rw [List.map_map] at this
      refine (List.Perm.of_eq (List.map_congr_left fun c hc => ?_)).trans this
      exact f₁ c (List.mem_range.1 hc)
    · exact List.map_congr_left fun c _ => f₂ c
  · rw [hw₁, List.length_append, List.length_append, hn] at hc'
    rw [hw₁, hw₂, List.append_assoc, List.append_assoc]
    rcases lt_or_ge c n with h1 | h1
    · rw [f₀ c h1, List.getElem?_append_left (hn ▸ h1), List.getElem?_append_left (hn ▸ h1)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rcases lt_or_ge j (crossed M).length with h2 | h2
    · have h3 : g j < (crossed M').length :=
        List.mem_range.1 (hg.subset (List.mem_map_of_mem (List.mem_range.2 h2)))
      rw [f₁ j h2, ← hn, List.getElem?_append_right (Nat.le_add_right _ _),
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left, List.getElem?_append_left h3, List.getElem?_append_left h2,
        hc j h2]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [← Nat.add_assoc, f₂, Nat.add_assoc, ← hn,
      List.getElem?_append_right (Nat.le_add_right _ _),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_right (hm ▸ Nat.le_add_right _ _),
      List.getElem?_append_right (Nat.le_add_right _ _), hm]
  · rw [e, e']
    refine FitsWord.change hM (fun i hi o => ?_) (fun i hi o => ?_) (fun _ _ _ => rfl) ?_
    · rw [map_pieceMark, f₀ i (hn ▸ hi)]
    · rw [map_pieceMark, hm, hn, f₂]
    · rw [hn]
      exact h α ι _ F E n hι fun c hc o => by rw [map_pieceMark, f₁ c hc]

end RefinedNotions.TrivalentIsotopy
