/-
Plane tangles that draw words, side by side.
-/
import Canon.Lemmas.PlaneTangle.RowLengths
import Canon.Lemmas.PlaneTangle.StackPictures

/-!
# Plane tangles that draw words, side by side

Two framed tangles that draw words are put side by side.  The turning points of one of them lie
below those of the other one, so that together they draw the two words one after the other, each
with the strands of the other one beside it.

## Main results

* `PlaneTangle.exists_isBeside_draws`, `PlaneTangle.exists_isBeside_draws'`: the left tangle has its
  turning points below or above those of the right one.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {a b c d : List Bool} {ω χ ψ : List (Slab strandSig)} {X : Empty → Colour} {v : Empty → ℂ}
  {A B C D E F : Set ℝ} {S S' : Set ℂ} {z : ℂ}

/-! ### The words -/

theorem slice_addLeft (l : List Bool) (s : Slab strandSig) :
    slice (s.addLeft l) = (slice s).shift l.length := by
  obtain ⟨l', g, r⟩ := s
  cases g with
  | box i => exact i.elim
  | cup x => exact congrArg Slice.min (List.length_append ..)
  | cap x => exact congrArg Slice.max (List.length_append ..)

theorem slice_addRight (r : List Bool) (s : Slab strandSig) :
    slice (s.addRight r) = (slice s).shift 0 := by
  obtain ⟨l, g, r'⟩ := s
  cases g with
  | box i => exact i.elim
  | cup x => exact congrArg Slice.min (Nat.zero_add _).symm
  | cap x => exact congrArg Slice.max (Nat.zero_add _).symm

theorem row_addLeft (l : List Bool) {k : ℕ} (hk : k ≤ ω.length) :
    row (l ++ a) (ω.map (Slab.addLeft l)) k = l ++ row a ω k := by
  cases k with
  | zero => rfl
  | succ k => simp [row, List.getElem?_eq_getElem hk]

theorem row_addRight (r : List Bool) {k : ℕ} (hk : k ≤ ω.length) :
    row (a ++ r) (ω.map (Slab.addRight r)) k = row a ω k ++ r := by
  cases k with
  | zero => rfl
  | succ k => simp [row, List.getElem?_eq_getElem hk]

/-! ### The pictures -/

/-- The turning points of two pictures on different sides of the line `re = 0`. -/
theorem turns_union (hS : ∀ z ∈ S, z.re < 0) (hS' : ∀ z ∈ S', 0 < z.re) :
    turns (S ∪ S') = turns S ∪ turns S' := by
  have h1 : ∀ z ∈ S, ∀ᶠ q in 𝓝 z, q ∈ S ∪ S' ↔ q ∈ S := fun z hz => by
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (eventually_lt_nhds (hS z hz))]
      with q hq using or_iff_left fun h => (hS' q h).not_gt hq
  have h2 : ∀ z ∈ S', ∀ᶠ q in 𝓝 z, q ∈ S ∪ S' ↔ q ∈ S' := fun z hz => by
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (eventually_gt_nhds (hS' z hz))]
      with q hq using or_iff_right fun h => (hS q h).not_gt hq
  ext y
  constructor
  · rintro ⟨q, hq | hq, rfl, hr⟩
    · exact .inl ⟨q, hq, rfl, fun h => hr (h.congr (h1 q hq))⟩
    · exact .inr ⟨q, hq, rfl, fun h => hr (h.congr (h2 q hq))⟩
  · rintro (⟨q, hq, rfl, hr⟩ | ⟨q, hq, rfl, hr⟩)
    · exact ⟨q, .inl hq, rfl, fun h => hr (h.congr ((h1 q hq).mono fun _ => Iff.symm))⟩
    · exact ⟨q, .inr hq, rfl, fun h => hr (h.congr ((h2 q hq).mono fun _ => Iff.symm))⟩

/-- A picture on the right does not count on the left. -/
theorem leftCount_union_left (hS : ∀ z ∈ S, z.re < 0) (hS' : ∀ z ∈ S', 0 < z.re) (hz : z ∈ S) :
    leftCount (S ∪ S') z = leftCount S z := by
  unfold leftCount
  congr 1
  ext q
  refine and_congr_left fun hq => or_iff_left fun h => ?_
  linarith [hS z hz, hS' q h, hq.2]

/-- A picture on the left counts on the right. -/
theorem leftCount_union_right (hS : ∀ z ∈ S, z.re < 0) (hS' : ∀ z ∈ S', 0 < z.re)
    (hSf : {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S}.Finite) (hSf' : {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S'}.Finite)
    (hz : z ∈ S') : leftCount (S ∪ S') z =
      {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ S}.ncard + leftCount S' z := by
  rw [leftCount_mk (S ∪ S') z.re z.im, leftCount_mk S' z.re z.im, ← ncard_union_eq ?_ hSf
    (hSf'.subset fun x hx => hx.1)]
  · congr 1
    ext x
    constructor
    · rintro ⟨h | h, h1⟩
      exacts [.inl h, .inr ⟨h, h1⟩]
    · rintro (h | h)
      exacts [⟨.inl h, (hS _ h).trans (hS' z hz)⟩, ⟨.inr h.1, h.2⟩]
  · exact Set.disjoint_left.2 fun x h1 h2 => (hS _ h1).not_gt (hS' _ h2.1)

/-- Framed tangles side by side, from pictures side by side. -/
theorem exists_isBeside_of_pictures (h : IsPath a ω b) (h' : IsPath c χ d)
    (hψ : IsPath (a ++ c) ψ (b ++ d)) (hS : IsDrawing X v 0 1 (1 / 2) A (ω.map slice) B S)
    (hS' : IsDrawing X v 0 1 (1 / 2) C (χ.map slice) D S')
    (hT : IsDrawing X v 0 1 (1 / 2) E (ψ.map slice) F (S ∪ S')) (hS₀ : ∀ z ∈ S, z.re < 0)
    (hS'₀ : ∀ z ∈ S', 0 < z.re) (hA : A.ncard = a.length) (hC : C.ncard = c.length)
    (hE : E.ncard = (a ++ c).length) (hd : Disjoint (turns S) (turns S'))
    (hrow : ∀ y, row (a ++ c) ψ ((turns S ∩ Iio y).ncard + (turns S' ∩ Iio y).ncard) =
      row a ω (turns S ∩ Iio y).ncard ++ row c χ (turns S' ∩ Iio y).ncard) :
    ∃ (L : FramedCurves 0 (a ++ c) (b ++ d)) (M : FramedCurves 0 a b) (N : FramedCurves 0 c d),
      L.IsBeside M N ∧ Draws M ω ∧ Draws N χ ∧ Draws L ψ := by
  obtain ⟨M, rfl, hM₁, hM⟩ := exists_draws_of_isDrawing h hS hA
  obtain ⟨N, rfl, hN₁, hN⟩ := exists_draws_of_isDrawing h' hS' hC
  obtain ⟨L, hLT, hL₁, hL⟩ := exists_draws_of_isDrawing hψ hT hE
  have hcount := ncard_turns_union (finite_heights hS) (finite_heights hS') hd
    (turns_union hS₀ hS'₀)
  rw [← hLT] at hL₁
  have hleft : ∀ z : ℂ, z.re ≤ 0 → (z ∈ pic L ↔ z ∈ pic M) := fun z hz => by
    rw [hLT]
    exact or_iff_left fun h => (hS'₀ z h).not_ge hz
  have hright : ∀ z : ℂ, 0 ≤ z.re → (z ∈ pic L ↔ z ∈ pic N) := fun z hz => by
    rw [hLT]
    exact or_iff_right fun h => (hS₀ z h).not_ge hz
  refine ⟨L, M, N, ⟨1 / 2, fun x hx => ?_, fun x hx => ?_, eqOn_iff.2 fun z hz => ?_,
    eqOn_iff.2 fun z hz => ?_⟩, hM, hN, hL⟩
  · have h1 := hS₀ (spot x) (by simpa [pic] using hx)
    rw [spot_re] at h1
    linarith
  · have h1 := hS'₀ (spot x) (by simpa [pic] using hx)
    rw [spot_re] at h1
    linarith
  · have hz' : z.re ≤ 0 := by
      rw [mem_ofPred_eq, point_row] at hz
      linarith
    refine ⟨hleft z hz', fun h1 h2 => nor_eq_of_agree hL hM hL₁ hM₁
      (isOpen_Iio.preimage Complex.continuous_re) (fun q hq => hleft q (le_of_lt hq))
        (fun q hq _ hqM s hs => ?_) z ⟨hS₀ z h2, h1⟩⟩
    have hqM' := (hleft q (le_of_lt hq.1)).1 hq.2
    obtain ⟨h3, -⟩ := List.getElem?_eq_some_iff.1 (hM.direction q hqM' hqM)
    rwa [hLT, hcount, hrow, leftCount_union_left hS₀ hS'₀ hqM', List.getElem?_append_left h3] at hs
  · have hz' : 0 ≤ z.re := by
      rw [mem_ofPred_eq, point_row] at hz
      linarith
    refine ⟨hright z hz', fun h1 h2 => nor_eq_of_agree hL hN hL₁ hN₁
      (isOpen_Ioi.preimage Complex.continuous_re) (fun q hq => hright q (le_of_lt hq))
        (fun q hq hqL _ s hs => ?_) z ⟨hS'₀ z h2, h1⟩⟩
    have hqN := (hright q (le_of_lt hq.1)).1 hq.2
    have hqM : q.im ∉ turns (pic M) := fun h => hqL (by
      rw [hLT, turns_union hS₀ hS'₀]
      exact .inl h)
    rwa [hLT, hcount, hrow, leftCount_union_right hS₀ hS'₀ (hS.finite_level _) (hS'.finite_level _)
      hqN, ← length_row hS h hA hqM, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at hs

/-- Every word has a drawing in a strip about the vertical line `re = m`. -/
theorem exists_isDrawing_strip (X : Empty → Colour) (v : Empty → ℂ) (h : IsPath a ω b) {s t : ℝ}
    (hst : s < t) {m : ℝ} (hm : |m| = 1 / 4) : ∃ A B S, A.ncard = a.length ∧ B.ncard = b.length ∧
      IsDrawing X v s t (1 / 2) A (ω.map slice) B S ∧ ∀ z ∈ S, |z.re - m| < 1 / 4 := by
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨A, hA, hAr, hAn⟩ := exists_ends hr a.length
  obtain ⟨B, hB, hBr, hBn⟩ := exists_ends hr b.length
  obtain ⟨S, hS⟩ := exists_isDrawing_word (X := X) (v := v) h hst hr hA hAr hAn hB hBr hBn
  have h1 := hS.affine one_pos (m : ℂ)
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_one, one_mul, zero_add, hm] at h1
  refine ⟨_, _, _, ?_, ?_, Subsingleton.elim (fun i => (m : ℂ) + v i) v ▸
    h1.mono le_rfl le_rfl (by norm_num), ?_⟩
  · rw [ncard_image_of_injective _ (add_right_injective m), hAn]
  · rw [ncard_image_of_injective _ (add_right_injective m), hBn]
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hS.abs_re_lt z hz

/-- The ends of two drawings on different sides of the line `re = 0`. -/
theorem ncard_ends_union (hA : A.Finite) (hC : C.Finite) (hA₀ : ∀ x ∈ A, x < 0)
    (hC₀ : ∀ x ∈ C, 0 < x) (hAn : A.ncard = a.length) (hCn : C.ncard = c.length) :
    (A ∪ C).ncard = (a ++ c).length := by
  rw [ncard_union_eq (Set.disjoint_left.2 fun x h1 h2 => (hA₀ x h1).not_gt (hC₀ x h2)) hA hC, hAn,
    hCn, List.length_append]

/-- **Plane tangles that draw words, side by side,** the left one below the right one. -/
theorem exists_isBeside_draws (h : IsPath a ω b) (h' : IsPath c χ d) :
    ∃ (L : FramedCurves 0 (a ++ c) (b ++ d)) (M : FramedCurves 0 a b) (N : FramedCurves 0 c d),
      L.IsBeside M N ∧ Draws M ω ∧ Draws N χ ∧
        Draws L (ω.map (Slab.addRight c) ++ χ.map (Slab.addLeft b)) := by
  obtain ⟨A, B, S, hA, hB, hS, hS₀⟩ := exists_isDrawing_strip nofun nofun h
    (show (0 : ℝ) < 1 / 2 by norm_num) (m := -(1 / 4)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  obtain ⟨C, D, S', hC, hD, hS', hS'₀⟩ := exists_isDrawing_strip nofun nofun h'
    (show (1 / 2 : ℝ) < 1 by norm_num) (m := 1 / 4) (abs_of_pos (by norm_num))
  replace hS₀ : ∀ z ∈ S, z.re < 0 := fun z hz => by linarith [(abs_lt.1 (hS₀ z hz)).2]
  replace hS'₀ : ∀ z ∈ S', 0 < z.re := fun z hz => by linarith [(abs_lt.1 (hS'₀ z hz)).1]
  have hA₀ : ∀ x ∈ A, x < 0 := fun x hx => hS₀ ⟨x, 0⟩ ((hS.below ⟨x, 0⟩ le_rfl).2 hx)
  have hB₀ : ∀ x ∈ B, x < 0 := fun x hx => hS₀ ⟨x, 1 / 2⟩ ((hS.above ⟨x, 1 / 2⟩ le_rfl).2 hx)
  have hC₀ : ∀ x ∈ C, 0 < x := fun x hx => hS'₀ ⟨x, 1 / 2⟩ ((hS'.below ⟨x, 1 / 2⟩ le_rfl).2 hx)
  have hT := hS.beside hS' (by norm_num) (by norm_num) (isBeside_zero hS₀ hC₀)
    (isBeside_ncard hS'₀ hB₀)
  have hψ : (ω.map (Slab.addRight c) ++ χ.map (Slab.addLeft b)).map slice =
      (ω.map slice).map (Slice.shift 0) ++ (χ.map slice).map (Slice.shift B.ncard) := by
    simp only [List.map_append, List.map_map, Function.comp_def, slice_addRight, slice_addLeft, hB]
  rw [← hψ] at hT
  refine exists_isBeside_of_pictures h h' ((h.addRight c).append (h'.addLeft b))
    (hS.mono le_rfl (by norm_num) le_rfl) (hS'.mono (by norm_num) le_rfl le_rfl) hT hS₀ hS'₀ hA hC
    (ncard_ends_union hS.finite_bottom hS'.finite_bottom hA₀ hC₀ hA hC)
    (Set.disjoint_left.2 fun y h1 h2 => (turns_subset hS h1).2.not_gt (turns_subset hS' h2).1)
    fun y => ?_
  have hk := (ncard_turns_le hS y).trans_eq (List.length_map _)
  have hk' := (ncard_turns_le hS' y).trans_eq (List.length_map _)
  rcases le_total y (1 / 2) with hy | hy
  · rw [ncard_turns_of_le hS' hy, add_zero, row_append_of_le (by simpa using hk), row_addRight c hk]
    rfl
  · have h1 := row_append_add (χ := χ.map (Slab.addLeft b)) (h.addRight c)
      (turns S' ∩ Iio y).ncard
    rw [List.length_map] at h1
    rw [ncard_turns_of_ge hS hy, List.length_map, h1, row_addLeft b hk', row_length h]

/-- **Plane tangles that draw words, side by side,** the left one above the right one. -/
theorem exists_isBeside_draws' (h : IsPath a ω b) (h' : IsPath c χ d) :
    ∃ (L : FramedCurves 0 (a ++ c) (b ++ d)) (M : FramedCurves 0 a b) (N : FramedCurves 0 c d),
      L.IsBeside M N ∧ Draws M ω ∧ Draws N χ ∧
        Draws L (χ.map (Slab.addLeft a) ++ ω.map (Slab.addRight d)) := by
  obtain ⟨A, B, S, hA, hB, hS, hS₀⟩ := exists_isDrawing_strip nofun nofun h
    (show (1 / 2 : ℝ) < 1 by norm_num) (m := -(1 / 4)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  obtain ⟨C, D, S', hC, hD, hS', hS'₀⟩ := exists_isDrawing_strip nofun nofun h'
    (show (0 : ℝ) < 1 / 2 by norm_num) (m := 1 / 4) (abs_of_pos (by norm_num))
  replace hS₀ : ∀ z ∈ S, z.re < 0 := fun z hz => by linarith [(abs_lt.1 (hS₀ z hz)).2]
  replace hS'₀ : ∀ z ∈ S', 0 < z.re := fun z hz => by linarith [(abs_lt.1 (hS'₀ z hz)).1]
  have hA₀ : ∀ x ∈ A, x < 0 := fun x hx => hS₀ ⟨x, 1 / 2⟩ ((hS.below ⟨x, 1 / 2⟩ le_rfl).2 hx)
  have hC₀ : ∀ x ∈ C, 0 < x := fun x hx => hS'₀ ⟨x, 0⟩ ((hS'.below ⟨x, 0⟩ le_rfl).2 hx)
  have hD₀ : ∀ x ∈ D, 0 < x := fun x hx => hS'₀ ⟨x, 1 / 2⟩ ((hS'.above ⟨x, 1 / 2⟩ le_rfl).2 hx)
  have hT := hS'.beside hS (by norm_num) (by norm_num) (isBeside_ncard hS'₀ hA₀)
    (isBeside_zero hS₀ hD₀)
  have hψ : (χ.map (Slab.addLeft a) ++ ω.map (Slab.addRight d)).map slice =
      (χ.map slice).map (Slice.shift A.ncard) ++ (ω.map slice).map (Slice.shift 0) := by
    simp only [List.map_append, List.map_map, Function.comp_def, slice_addRight, slice_addLeft, hA]
  rw [← hψ, union_comm S', union_comm C] at hT
  refine exists_isBeside_of_pictures h h' ((h'.addLeft a).append (h.addRight d))
    (hS.mono (by norm_num) le_rfl le_rfl) (hS'.mono le_rfl (by norm_num) le_rfl) hT hS₀ hS'₀ hA hC
    (ncard_ends_union hS.finite_bottom hS'.finite_bottom hA₀ hC₀ hA hC)
    (Set.disjoint_left.2 fun y h1 h2 => (turns_subset hS h1).1.not_gt (turns_subset hS' h2).2)
    fun y => ?_
  have hk := (ncard_turns_le hS y).trans_eq (List.length_map _)
  have hk' := (ncard_turns_le hS' y).trans_eq (List.length_map _)
  rcases le_total y (1 / 2) with hy | hy
  · rw [ncard_turns_of_le hS hy, zero_add, row_append_of_le (by simpa using hk'), row_addLeft a hk']
    rfl
  · have h1 := row_append_add (χ := ω.map (Slab.addRight d)) (h'.addLeft a)
      (turns S ∩ Iio y).ncard
    rw [List.length_map] at h1
    rw [ncard_turns_of_ge hS' hy, List.length_map, add_comm, h1, row_addRight d hk, row_length h']

end PlaneTangle
