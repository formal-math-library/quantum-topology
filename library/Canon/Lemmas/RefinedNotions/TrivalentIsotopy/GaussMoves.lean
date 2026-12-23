import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussChange
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.LocalMoves

/-!
# The Reidemeister moves of a picture and its Gauss diagram

A curl on one side of a strand is replaced by the curl on the other side, or a strand is moved
across the crossing of two others. In both cases marks of the Gauss diagram are exchanged.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `relisted_of_change`: a local change of a picture that renames marks.
* `isRewritten_curl`: the two curls of a strand.
* `isRewritten_triangle`, `isRewritten_triangle'`: the third move, from both sides.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {t : List (TangleEnd Label)} {w w' : Picture [] t}
  {B C M M' : List (SimpleTangle Label Vertex)} {p q : List (TangleEnd Label)}

theorem IsNumbered.pieceMark_mem_iff (hw : IsNumbered w) {o : Bool} {c : ℕ} :
    pieceMark o c ∈ (gauss w).marks ↔ c < (crossed w.1).length :=
  length_chords_gauss w ▸ pieceMark_mem_marks_iff hw.valid hw.wen_notMem

theorem colour_append_left {w w' : List (SimpleTangle Label Vertex)} {c : ℕ}
    (hc : c < (crossed w).length) (o : Bool) :
    colour (w ++ w') (pieceMark o c) = colour w (pieceMark o c) := by
  have h : (crossed (w ++ w'))[c]? = (crossed w)[c]? := by
    rw [crossed_append, List.getElem?_append_left hc]
  cases o <;> simp [colour, pieceMark, h]

theorem colour_append_right {w w' : List (SimpleTangle Label Vertex)} (c : ℕ) (o : Bool) :
    colour (w ++ w') (pieceMark o ((crossed w).length + c)) = colour w' (pieceMark o c) := by
  have h : (crossed (w ++ w'))[(crossed w).length + c]? = (crossed w')[c]? := by
    rw [crossed_append, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  cases o <;> simp [colour, pieceMark, h]

/-- **A local change with the same number of crossings**, whose marks are renamed by `ρ`. -/
theorem relisted_of_change (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length)
    (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ M'.map (Layer.whisker p q) ++ C) (hM : M ≠ [])
    (hv : (couponsOf M').Perm (couponsOf M)) (hm : (crossed M').length = (crossed M).length)
    {ρ : Mark → Mark} (hρ : Function.Injective ρ)
    (h₀ : ∀ c, (c < (crossed B).length ∨ (crossed B).length + (crossed M).length ≤ c) → ∀ o,
      ρ (pieceMark o c) = pieceMark o c)
    (h₁ : ∀ c < (crossed M).length, ∀ o, ∃ c' < (crossed M).length, ∃ o',
      ρ (pieceMark o ((crossed B).length + c)) = pieceMark o' ((crossed B).length + c') ∧
        colour M' (pieceMark o' c') = colour M (pieceMark o c))
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α), Function.Involutive ι →
      ∀ u v, FitsWord ι (fun x => F (ρ x)) E (crossed B).length M u v →
        FitsWord ι F E (crossed B).length M' u v) :
    Relisted (((gauss w).mapMarks ρ).setChords (gauss w').chords) (gauss w') := by
  have hw₁ : crossed w.1 = crossed B ++ crossed M ++ crossed C := by
    rw [e, crossed_append, crossed_append, crossed_whisker]
  have hw₂ : crossed w'.1 = crossed B ++ crossed M' ++ crossed C := by
    rw [e', crossed_append, crossed_append, crossed_whisker]
  have hl : (crossed w'.1).length = (crossed w.1).length := by simp [hw₁, hw₂, hm]
  have key : ∀ x ∈ (gauss w).marks, ρ x ∈ (gauss w').marks ∧ colour w'.1 (ρ x) = colour w.1 x := by
    intro x hx
    obtain ⟨o, c, hc, rfl⟩ := exists_pieceMark_of_mem_marks hw.valid hw.wen_notMem hx
    rw [length_chords_gauss, ← hl] at hc
    have hW : ∀ M : List (SimpleTangle Label Vertex),
        colour (M.map (Layer.whisker p q)) = colour M := fun M => by
      funext x
      unfold colour
      rw [crossed_whisker]
    rcases lt_or_ge c (crossed B).length with h1 | h1
    · rw [h₀ c (Or.inl h1)]
      refine ⟨hw'.pieceMark_mem_iff.2 hc, ?_⟩
      rw [e, e', List.append_assoc, List.append_assoc, colour_append_left h1, colour_append_left h1]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rcases lt_or_ge j (crossed M).length with h2 | h2
    · obtain ⟨c', hc', o', h3, h4⟩ := h₁ j h2 o
      rw [h3]
      refine ⟨hw'.pieceMark_mem_iff.2 ?_, ?_⟩
      · rw [hw₂, List.length_append, List.length_append]
        omega
      · rw [e, e', List.append_assoc, List.append_assoc, colour_append_right, colour_append_right,
          colour_append_left (by rwa [crossed_whisker, hm]),
          colour_append_left (by rwa [crossed_whisker]), hW, hW, h4]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [h₀ _ (Or.inr (by omega))]
    refine ⟨hw'.pieceMark_mem_iff.2 hc, ?_⟩
    have h3 : (crossed B).length + ((crossed M).length + i) =
        (crossed (B ++ M.map (Layer.whisker p q))).length + i := by
      rw [crossed_append, crossed_whisker, List.length_append, Nat.add_assoc]
    have h4 : (crossed B).length + ((crossed M).length + i) =
        (crossed (B ++ M'.map (Layer.whisker p q))).length + i := by
      rw [crossed_append, crossed_whisker, List.length_append, Nat.add_assoc, hm]
    conv_lhs => rw [h4, e', colour_append_right]
    rw [h3, e, colour_append_right]
  refine relisted_gauss hw hw' ?_ hlen ?_ (fun x hx => (key x hx).2) fun α ι F E hι => ?_
  · simpa [e, e'] using (hv.append_left _).append_right _
  · refine List.Subperm.perm_of_length_le (List.Nodup.subperm ?_ ?_) ?_
    · exact (isOpen_of_valid hw.valid hw.wen_notMem).marks.map hρ
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (key x hx).1
    · rw [List.length_map, hw.marks_perm.length_eq, hw'.marks_perm.length_eq, length_chords_gauss,
        length_chords_gauss, hl]
  · rw [e, e']
    refine FitsWord.change hM (fun i hi o => ?_) (fun i hi o => ?_) (fun _ _ _ => rfl)
      (h α ι F E hι)
    · rw [h₀ i (Or.inl hi)]
    · rw [hm, h₀ _ (Or.inr (Nat.le_add_right _ _))]

theorem swapFun_injective (x y : Mark) : Function.Injective (swapFun x y) :=
  Function.Involutive.injective fun z => by
    unfold swapFun
    split_ifs <;> simp_all

theorem swapFun_over_under (n c : ℕ) (o : Bool) : swapFun (Mark.over n) (Mark.under n)
    (pieceMark o c) = if c = n then pieceMark (!o) c else pieceMark o c := by
  have h : Mark.over n = pieceMark true n ∧ Mark.under n = pieceMark false n := ⟨rfl, rfl⟩
  rw [h.1, h.2]
  unfold swapFun
  simp only [pieceMark_eq_iff]
  cases o <;> split_ifs <;> simp_all

/-- A curl on the right of a strand becomes the curl on the left. -/
theorem relisted_curl (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([x], Piece.cup x, []), ([], Piece.cross x x o, [x.flip]),
      ([x], Piece.cap x.flip, [])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([], Piece.cup x.flip, [x]), ([x.flip], Piece.cross x x o, []),
      ([], Piece.cap x, [x])].map (Layer.whisker p q) ++ C) :
    Relisted ((gauss w).swapMarks (Mark.over (crossed B).length) (Mark.under (crossed B).length))
      (gauss w') := by
  have h1 : (gauss w').chords = (gauss w).chords := by
    rw [chords_gauss, chords_gauss, e, e']
    simp only [crossed_append, crossed_whisker]
    rfl
  have h2 := relisted_of_change hw hw' hlen e e' (List.cons_ne_nil _ _) (.refl _) rfl
    (swapFun_injective (Mark.over (crossed B).length) (Mark.under (crossed B).length))
    (fun c hc o => ?_) (fun c hc o' => ?_) fun α ι F E hι u v h => ?_
  · rw [h1] at h2
    exact h2
  · change c < (crossed B).length ∨ (crossed B).length + 1 ≤ c at hc
    rw [swapFun_over_under, if_neg (by omega)]
  · obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
    refine ⟨0, Nat.one_pos, !o', (swapFun_over_under _ _ _).trans (if_pos rfl), ?_⟩
    cases o <;> cases o' <;> rfl
  · simpa [fitsWord_curl hι, fitsWord_curl' hι, legMark_eq, swapFun_over_under] using h

/-- **The two curls of a strand**: the passages over and under the crossing are exchanged. -/
theorem isRewritten_curl (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) (hM : IsCurlExchange M M')
    (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ M'.map (Layer.whisker p q) ++ C) {n : ℕ} (hn : (crossed B).length = n) :
    IsRewritten ((gauss w).swapMarks (Mark.over n) (Mark.under n)) (gauss w') := by
  obtain ⟨x, o, rfl, rfl⟩ := hM
  subst hn
  exact .single (Or.inl (relisted_curl hw hw' hlen e e'))

theorem swapFun_piece (o₁ o₂ o : Bool) (a b k : ℕ) :
    swapFun (pieceMark o₁ a) (pieceMark o₂ b) (pieceMark o k) =
      if o = o₁ ∧ k = a then pieceMark o₂ b else if o = o₂ ∧ k = b then pieceMark o₁ a else
        pieceMark o k := by
  simp only [swapFun, pieceMark_eq_iff]

/-- The passages through three crossings that form a triangle, after the third move. The strand at
`pieceMark o a` and `pieceMark o b` is the first one. -/
def triangleFun (o : Bool) (a b c : ℕ) : Mark → Mark :=
  swapFun (pieceMark (!o) b) (pieceMark (!o) c) ∘ swapFun (pieceMark (!o) a) (pieceMark o c) ∘
    swapFun (pieceMark o a) (pieceMark o b)

/-- The marks of a triangle on the other side, where the crossings are met in the other order. -/
def turnFun (o : Bool) (a b c : ℕ) : Mark → Mark :=
  Mark.map (Equiv.swap a c) ∘ triangleFun o a b c

theorem turnFun_apply {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (o : Bool) :
    turnFun o a b c (pieceMark o a) = pieceMark o b ∧
    turnFun o a b c (pieceMark o b) = pieceMark o c ∧
    turnFun o a b c (pieceMark o c) = pieceMark (!o) c ∧
    turnFun o a b c (pieceMark (!o) a) = pieceMark o a ∧
    turnFun o a b c (pieceMark (!o) b) = pieceMark (!o) a ∧
    turnFun o a b c (pieceMark (!o) c) = pieceMark (!o) b := by
  have h : Equiv.swap a c b = b := Equiv.swap_apply_of_ne_of_ne hab.symm hbc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [turnFun, triangleFun, swapFun_piece, map_pieceMark, h, hab, hac, hbc, hab.symm, hac.symm,
      hbc.symm]

theorem turnFun_of_ne {a b c k : ℕ} (ha : k ≠ a) (hb : k ≠ b) (hc : k ≠ c) (o o' : Bool) :
    turnFun o a b c (pieceMark o' k) = pieceMark o' k := by
  simp [turnFun, triangleFun, swapFun_piece, map_pieceMark, ha, hb, hc,
    Equiv.swap_apply_of_ne_of_ne ha hc]

theorem turnFun_injective (o : Bool) (a b c : ℕ) : Function.Injective (turnFun o a b c) :=
  (Mark.map_injective (Equiv.injective _)).comp ((swapFun_injective _ _).comp
    ((swapFun_injective _ _).comp (swapFun_injective _ _)))

/-- **A strand is moved across the crossing of two others.** -/
theorem relisted_triangle (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x y z : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
      ([], Piece.cross y z o, [x])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
      ([z], Piece.cross x y o, [])].map (Layer.whisker p q) ++ C) {n : ℕ}
    (hn : (crossed B).length = n) :
    Relisted (((gauss w).mapMarks (turnFun o n (n + 1) (n + 2))).setChords (gauss w').chords)
      (gauss w') := by
  subst hn
  have h5 := turnFun_apply (a := (crossed B).length) (b := (crossed B).length + 1)
    (c := (crossed B).length + 2) (by omega) (by omega) (by omega) o
  refine relisted_of_change hw hw' hlen e e' (List.cons_ne_nil _ _) (.refl _) rfl
    (turnFun_injective _ _ _ _) (fun c hc o' => ?_) (fun c hc o' => ?_) fun α ι F E hι u v h => ?_
  · change c < (crossed B).length ∨ (crossed B).length + 3 ≤ c at hc
    exact turnFun_of_ne (by omega) (by omega) (by omega) _ _
  · have hc : c < 3 := hc
    obtain rfl | rfl : o' = o ∨ o' = !o := by cases o <;> cases o' <;> simp
    · interval_cases c
      · exact ⟨1, (by decide : 1 < 3), o', h5.1, by cases o' <;> rfl⟩
      · exact ⟨2, (by decide : 2 < 3), o', h5.2.1, by cases o' <;> rfl⟩
      · exact ⟨2, (by decide : 2 < 3), !o', h5.2.2.1, by cases o' <;> rfl⟩
    · interval_cases c
      · exact ⟨0, (by decide : 0 < 3), o, h5.2.2.2.1, by cases o <;> rfl⟩
      · exact ⟨0, (by decide : 0 < 3), !o, h5.2.2.2.2.1, by cases o <;> rfl⟩
      · exact ⟨1, (by decide : 1 < 3), !o, h5.2.2.2.2.2, by cases o <;> rfl⟩
  · rw [fitsWord_triangle] at h
    rw [fitsWord_triangle']
    simp only [legMark_eq, h5] at h ⊢
    tauto

/-- A strand is moved back across the crossing of two others. -/
theorem relisted_triangle' (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x y z : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
      ([z], Piece.cross x y o, [])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
      ([], Piece.cross y z o, [x])].map (Layer.whisker p q) ++ C) {n : ℕ}
    (hn : (crossed B).length = n) :
    Relisted (((gauss w).mapMarks (turnFun o (n + 2) (n + 1) n)).setChords (gauss w').chords)
      (gauss w') := by
  subst hn
  have h5 := turnFun_apply (a := (crossed B).length + 2) (b := (crossed B).length + 1)
    (c := (crossed B).length) (by omega) (by omega) (by omega) o
  refine relisted_of_change hw hw' hlen e e' (List.cons_ne_nil _ _) (.refl _) rfl
    (turnFun_injective _ _ _ _) (fun c hc o' => ?_) (fun c hc o' => ?_) fun α ι F E hι u v h => ?_
  · change c < (crossed B).length ∨ (crossed B).length + 3 ≤ c at hc
    exact turnFun_of_ne (by omega) (by omega) (by omega) _ _
  · have hc : c < 3 := hc
    obtain rfl | rfl : o' = o ∨ o' = !o := by cases o <;> cases o' <;> simp
    · interval_cases c
      · exact ⟨0, (by decide : 0 < 3), !o', h5.2.2.1, by cases o' <;> rfl⟩
      · exact ⟨0, (by decide : 0 < 3), o', h5.2.1, by cases o' <;> rfl⟩
      · exact ⟨1, (by decide : 1 < 3), o', h5.1, by cases o' <;> rfl⟩
    · interval_cases c
      · exact ⟨1, (by decide : 1 < 3), !o, h5.2.2.2.2.2, by cases o <;> rfl⟩
      · exact ⟨2, (by decide : 2 < 3), !o, h5.2.2.2.2.1, by cases o <;> rfl⟩
      · exact ⟨2, (by decide : 2 < 3), o, h5.2.2.2.1, by cases o <;> rfl⟩
  · rw [fitsWord_triangle'] at h
    rw [fitsWord_triangle]
    simp only [legMark_eq, h5] at h ⊢
    tauto

theorem valid_mapMarks {d : Diagram Bool} (hd : d.Valid) {ρ : Mark → Mark}
    (h : (d.marks.map ρ).Perm d.marks) : (d.mapMarks ρ).Valid := by
  refine ⟨?_, ?_⟩
  · have h1 : (d.mapMarks ρ).strandEnds = d.strandEnds := by
      simp [strandEnds, mapMarks, setStrands, setLoops, List.flatMap_map]
    rw [h1]
    exact hd.1
  · rw [marks_mapMarks]
    exact (h.filter _).trans hd.2

theorem relabel_mapMarks (d : Diagram Bool) (ρ : Mark → Mark) (f : ℕ → ℕ) (l : List Bool) :
    (d.mapMarks ρ).relabel f l = (d.mapMarks (Mark.map f ∘ ρ)).setChords l := by
  rw [← mapMarks_mapMarks]
  rfl

/-- A permutation of the marks of a picture. -/
theorem map_marks_perm (hw : IsNumbered w) {ρ : Mark → Mark} (hρ : Function.Injective ρ)
    (h : ∀ x ∈ (gauss w).marks, ρ x ∈ (gauss w).marks) :
    ((gauss w).marks.map ρ).Perm (gauss w).marks := by
  refine List.Subperm.perm_of_length_le (List.Nodup.subperm ?_ fun y hy => ?_) (by simp)
  · exact (isOpen_of_valid hw.valid hw.wen_notMem).marks.map hρ
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx

theorem getElem?_of_block {β : Type*} {X Y Y' Z : List β} {f g : ℕ → ℕ}
    (hm : Y'.length = Y.length) (f₀ : ∀ c < X.length, f c = c)
    (f₁ : ∀ c < Y.length, f (X.length + c) = X.length + g c)
    (f₂ : ∀ c, f (X.length + Y.length + c) = X.length + Y.length + c)
    (hg : ∀ c < Y.length, g c < Y.length) (h : ∀ c < Y.length, Y'[g c]? = Y[c]?) (c : ℕ) :
    (X ++ Y' ++ Z)[f c]? = (X ++ Y ++ Z)[c]? := by
  rw [List.append_assoc, List.append_assoc]
  rcases lt_or_ge c X.length with h1 | h1
  · rw [f₀ c h1, List.getElem?_append_left h1, List.getElem?_append_left h1]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases lt_or_ge j Y.length with h2 | h2
  · rw [f₁ j h2, List.getElem?_append_right (Nat.le_add_right _ _),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left, List.getElem?_append_left (hm ▸ hg j h2),
      List.getElem?_append_left h2, h j h2]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [← Nat.add_assoc, f₂, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_right (hm ▸ Nat.le_add_right _ _),
    List.getElem?_append_right (Nat.le_add_right _ _), hm]

/-- The form in which the third move is used: the crossings of a triangle are numbered otherwise on
its other side. -/
theorem isRewritten_turn (hw : IsNumbered w) (hw' : IsNumbered w') {o : Bool} {a b c : ℕ}
    (ha : a < (crossed w.1).length)
    (hb : b < (crossed w.1).length) (hc : c < (crossed w.1).length)
    (hσ : ∀ k, (gauss w').chords[Equiv.swap a c k]? = (gauss w).chords[k]?)
    (h : Relisted (((gauss w).mapMarks (turnFun o a b c)).setChords (gauss w').chords)
      (gauss w')) :
    IsRewritten ((((gauss w).swapMarks (pieceMark o a) (pieceMark o b)).swapMarks (legMark o a)
      (pieceMark o c)).swapMarks (legMark o b) (legMark o c)) (gauss w') := by
  have e : (((gauss w).swapMarks (pieceMark o a) (pieceMark o b)).swapMarks (legMark o a)
      (pieceMark o c)).swapMarks (legMark o b) (legMark o c) =
        (gauss w).mapMarks (triangleFun o a b c) := by
    simp only [swapMarks_eq, mapMarks_mapMarks, legMark_eq, triangleFun]
  have hv : ((gauss w).mapMarks (triangleFun o a b c)).Valid := by
    refine valid_mapMarks hw.valid (map_marks_perm hw ((swapFun_injective _ _).comp
      ((swapFun_injective _ _).comp (swapFun_injective _ _))) fun x hx => ?_)
    have hm : ∀ k < (crossed w.1).length, ∀ o, pieceMark o k ∈ (gauss w).marks := fun k hk o =>
      hw.pieceMark_mem_iff.2 hk
    have key : ∀ {x y z : Mark}, x ∈ (gauss w).marks → y ∈ (gauss w).marks → z ∈ (gauss w).marks →
        swapFun x y z ∈ (gauss w).marks := fun {x y z} hx hy hz => by
      unfold swapFun
      split_ifs <;> assumption
    exact key (hm _ hb _) (hm _ hc _) (key (hm _ ha _) (hm _ hc _)
      (key (hm _ ha _) (hm _ hb _) hx))
  rw [e]
  rw [turnFun, ← relabel_mapMarks] at h
  exact (isRewritten_relabel hv (valid_of_relisted (ChordRel.relisted_symm h) hw'.valid)
    fun k _ => hσ k).tail (Or.inl h)

theorem chords_swap {X Z : List (TangleEnd Label × TangleEnd Label × Bool)}
    {r s t : TangleEnd Label × TangleEnd Label × Bool} {n : ℕ} (hn : X.length = n)
    (e : crossed w.1 = X ++ [r, s, t] ++ Z) (e' : crossed w'.1 = X ++ [t, s, r] ++ Z) (k : ℕ) :
    (gauss w').chords[Equiv.swap n (n + 2) k]? = (gauss w).chords[k]? := by
  rw [chords_gauss, chords_gauss, List.getElem?_map, List.getElem?_map, e, e']
  subst hn
  refine congrArg _ (getElem?_of_block (Y := [r, s, t]) (Y' := [t, s, r]) (g := Equiv.swap 0 2) rfl
    (fun c hc => ?_) (fun c hc => ?_) (fun c => ?_) (fun c hc => ?_) (fun c hc => ?_) k)
  · exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · have hc : c < 3 := hc
    interval_cases c
    · exact Equiv.swap_apply_left _ _
    · exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    · exact Equiv.swap_apply_right _ _
  · exact Equiv.swap_apply_of_ne_of_ne (by simp; omega) (by simp; omega)
  · have hc : c < 3 := hc
    change Equiv.swap 0 2 c < 3
    interval_cases c <;> decide
  · have hc : c < 3 := hc
    interval_cases c <;> rfl

/-- **The third move**: a strand is moved across the crossing of two others. -/
theorem isRewritten_triangle (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x y z : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
      ([], Piece.cross y z o, [x])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
      ([z], Piece.cross x y o, [])].map (Layer.whisker p q) ++ C) {n : ℕ}
    (hn : (crossed B).length = n) :
    IsRewritten ((((gauss w).swapMarks (pieceMark o n) (pieceMark o (n + 1))).swapMarks
      (legMark o n) (pieceMark o (n + 2))).swapMarks (legMark o (n + 1)) (legMark o (n + 2)))
        (gauss w') := by
  have h1 : crossed w.1 = crossed B ++ [(x, y, o), (x, z, o), (y, z, o)] ++ crossed C := by
    rw [e, crossed_append, crossed_append, crossed_whisker]
    rfl
  have h2 : crossed w'.1 = crossed B ++ [(y, z, o), (x, z, o), (x, y, o)] ++ crossed C := by
    rw [e', crossed_append, crossed_append, crossed_whisker]
    rfl
  have h3 : n + 3 ≤ (crossed w.1).length := by
    rw [h1, List.length_append, List.length_append, hn]
    exact Nat.le_add_right _ _
  exact isRewritten_turn hw hw' (by omega) (by omega) (by omega) (chords_swap hn h1 h2)
    (relisted_triangle hw hw' hlen e e' hn)

/-- The third move, from the other side. -/
theorem isRewritten_triangle' (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x y z : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
      ([z], Piece.cross x y o, [])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
      ([], Piece.cross y z o, [x])].map (Layer.whisker p q) ++ C) {n : ℕ}
    (hn : (crossed B).length = n) :
    IsRewritten ((((gauss w).swapMarks (pieceMark o (n + 2)) (pieceMark o (n + 1))).swapMarks
      (legMark o (n + 2)) (pieceMark o n)).swapMarks (legMark o (n + 1)) (legMark o n))
        (gauss w') := by
  have h1 : crossed w.1 = crossed B ++ [(y, z, o), (x, z, o), (x, y, o)] ++ crossed C := by
    rw [e, crossed_append, crossed_append, crossed_whisker]
    rfl
  have h2 : crossed w'.1 = crossed B ++ [(x, y, o), (x, z, o), (y, z, o)] ++ crossed C := by
    rw [e', crossed_append, crossed_append, crossed_whisker]
    rfl
  have h3 : n + 3 ≤ (crossed w.1).length := by
    rw [h1, List.length_append, List.length_append, hn]
    exact Nat.le_add_right _ _
  exact isRewritten_turn hw hw' (by omega) (by omega) (by omega)
    (fun k => Equiv.swap_comm n (n + 2) ▸ chords_swap hn h1 h2 k)
    (relisted_triangle' hw hw' hlen e e' hn)

end RefinedNotions.TrivalentIsotopy
