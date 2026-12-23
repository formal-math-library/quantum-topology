/-
The order of the slots of row pictures, and the segments between two row pictures.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.RowPicture

/-!
# Ordered row pictures of one shape

All ordered row pictures of one shape put the slots that are met at a height in the same order,
and so do the pictures on the segment between two of them.

## Main definitions

* `RibbonGraphB.RowPicture.Slot.label`: the colour and direction of the ribbon of a slot.
* `RibbonGraphB.RowPicture.Slot.heights`: the heights at which a slot is present.
* `RibbonGraphB.RowPicture.interp`: the segment between two row pictures.

## Main results

* `RibbonGraphB.RowPicture.mem_figure_fst_iff`: the ribbons of a picture, slot by slot.
* `RibbonGraphB.RowPicture.IsOrdered.interp`: ordered pictures form a convex set.
* `RibbonGraphB.RowPicture.IsOrdered.position_lt_iff`: the order of the slots is that of the
  shape.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

namespace RowPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {m : ℕ}
  {L : Fin m → CouponBlock C}

/-- The signed colour of the ribbon of a slot; an edge has none. -/
def Slot.label : Slot L → Option (C × Bool)
  | .through k i => some ((L k).through.get i)
  | .below k i => some ((L k).below.get i)
  | .above k i => some ((L k).above.get i)
  | .edge _ _ => none

/-- The heights at which a slot is present, for a picture over the heights from `lo` to `hi`
with bases at `bot` and `top`. -/
def Slot.heights (lo bot top hi : ℝ) : Slot L → Set ℝ
  | .through _ _ => Icc lo hi
  | .below _ _ => Icc lo bot
  | .above _ _ => Icc top hi
  | .edge _ _ => Icc bot top

/-- The ribbons of a row picture, slot by slot. -/
theorem mem_figure_fst_iff (P : RowPicture L) {lo bot top hi : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (P.figure lo bot top hi).1 ↔ ∃ (σ : Slot L) (a : C × Bool), σ.label = some a ∧
      z ∈ (planarFigure (σ.heights lo bot top hi) (P.position σ) a).1 := by
  constructor
  · rintro (⟨k, i, h⟩ | ⟨k, i, h⟩ | ⟨k, i, h⟩)
    exacts [⟨.through k i, _, rfl, h⟩, ⟨.below k i, _, rfl, h⟩, ⟨.above k i, _, rfl, h⟩]
  · rintro ⟨σ | σ | σ | σ, a, ha, h⟩ <;> simp only [Slot.label, Option.some.injEq,
      reduceCtorEq] at ha <;> subst ha
    exacts [Or.inl ⟨_, _, h⟩, Or.inr (Or.inl ⟨_, _, h⟩), Or.inr (Or.inr ⟨_, _, h⟩)]

/-! ### The slots met at a height -/

/-- The slots met at the height `h`, from the left. -/
def levelSlots (L : Fin m → CouponBlock C) (bot top h : ℝ) : List (Slot L) :=
  if h < bot then lowSlots L
  else if h = bot then bottomSlots L
  else if h < top then midSlots L
  else if h = top then topSlots L
  else highSlots L

/-- A slot is met at the heights at which it is present. -/
theorem mem_levelSlots {lo bot top hi h : ℝ} (hbt : bot < top) {σ : Slot L}
    (hσ : h ∈ σ.heights lo bot top hi) : σ ∈ levelSlots L bot top h := by
  unfold levelSlots
  cases σ with
  | through k i =>
    split_ifs <;> simp [lowSlots, bottomSlots, midSlots, topSlots, highSlots, blockSlots,
      List.mem_flatMap, List.mem_ofFn]
  | below k i =>
    have hle : h ≤ bot := hσ.2
    split_ifs with h1 h2 <;>
      first
      | simp [lowSlots, bottomSlots, blockSlots, List.mem_flatMap, List.mem_ofFn]
      | exact absurd (le_antisymm hle (not_lt.1 h1)) h2
  | above k i =>
    have hle : top ≤ h := hσ.1
    split_ifs with h1 h2 h3 h4 <;>
      first
      | simp [topSlots, highSlots, blockSlots, List.mem_flatMap, List.mem_ofFn]
      | linarith
  | edge k b =>
    have hb1 : bot ≤ h := hσ.1
    have hb2 : h ≤ top := hσ.2
    split_ifs with h1 h2 h3 h4 <;>
      first
      | (cases b <;> simp [bottomSlots, midSlots, topSlots, blockSlots, List.mem_flatMap,
          List.mem_ofFn])
      | linarith
      | exact absurd (le_antisymm hb2 (not_lt.1 h3)) h4

/-- A slot is present only between `lo` and `hi`. -/
theorem Slot.heights_subset {lo bot top hi : ℝ} (h₁ : lo ≤ bot) (h₂ : bot ≤ top) (h₃ : top ≤ hi)
    (σ : Slot L) : σ.heights lo bot top hi ⊆ Icc lo hi := by
  cases σ <;> simp only [Slot.heights] <;> intro x hx <;>
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- In an ordered picture the slots met at a height follow each other. -/
theorem IsOrdered.isIncreasing {P : RowPicture L} {lo bot top hi h : ℝ}
    (hP : P.IsOrdered lo bot top hi) (hh : h ∈ Icc lo hi) :
    P.IsIncreasing (levelSlots L bot top h) h := by
  unfold levelSlots
  split_ifs with h1 h2 h3 h4
  · exact hP.low h ⟨hh.1, h1.le⟩
  · exact h2 ▸ hP.bottom
  · exact hP.mid h ⟨not_lt.1 h1, h3.le⟩
  · exact h4 ▸ hP.top_base
  · exact hP.high h ⟨not_lt.1 h3, hh.2⟩

/-! ### Increasing lists of slots -/

/-- Slots follow each other between `0` and `1` when they increase and lie between `0` and
`1`. -/
theorem isIncreasing_iff {P : RowPicture L} {l : List (Slot L)} {h : ℝ} :
    P.IsIncreasing l h ↔ l.Pairwise (fun a b => P.position a h < P.position b h) ∧
      ∀ a ∈ l, P.position a h ∈ Ioo (0 : ℝ) 1 := by
  simp only [IsIncreasing, List.cons_append, List.pairwise_cons, List.pairwise_append,
    List.pairwise_map, List.mem_append, List.mem_map, List.mem_singleton, mem_Ioo]
  constructor
  · rintro ⟨h0, hl, -, h1⟩
    exact ⟨hl, fun a ha => ⟨h0 _ (Or.inl ⟨a, ha, rfl⟩), h1 _ ⟨a, ha, rfl⟩ 1 rfl⟩⟩
  · rintro ⟨hl, h01⟩
    refine ⟨?_, hl, ⟨by simp, List.Pairwise.nil⟩, ?_⟩
    · rintro _ (⟨a, ha, rfl⟩ | rfl)
      exacts [(h01 a ha).1, one_pos]
    · rintro _ ⟨a, ha, rfl⟩ _ rfl
      exact (h01 a ha).2

/-- Two slots in one increasing list are in the same order in every picture in which the list
increases. -/
theorem IsIncreasing.lt_of_lt {P P' : RowPicture L} {l : List (Slot L)} {h : ℝ}
    (hP : P.IsIncreasing l h) (hP' : P'.IsIncreasing l h) {a b : Slot L} (ha : a ∈ l)
    (hb : b ∈ l) (hab : P.position a h < P.position b h) :
    P'.position a h < P'.position b h := by
  have hne : a ≠ b := fun e => hab.ne (by rw [e])
  have := ((isIncreasing_iff.1 hP).1.and (isIncreasing_iff.1 hP').1).imp
    (S := fun a b => (P.position a h < P.position b h ∧ P'.position a h < P'.position b h) ∨
      (P.position b h < P.position a h ∧ P'.position b h < P'.position a h)) fun h => Or.inl h
  have hsym : Std.Symm fun a b => (P.position a h < P.position b h ∧
      P'.position a h < P'.position b h) ∨
      (P.position b h < P.position a h ∧ P'.position b h < P'.position a h) :=
    ⟨fun _ _ => Or.symm⟩
  rcases this.forall ha hb hne with h' | h'
  · exact h'.2
  · exact absurd hab h'.1.not_gt

/-- Different slots of an increasing list have different positions. -/
theorem IsIncreasing.eq_of_eq {P : RowPicture L} {l : List (Slot L)} {h : ℝ}
    (hP : P.IsIncreasing l h) {a b : Slot L} (ha : a ∈ l) (hb : b ∈ l)
    (hab : P.position a h = P.position b h) : a = b := by
  by_contra hne
  have hsym : Std.Symm fun a b => P.position a h ≠ P.position b h := ⟨fun _ _ => Ne.symm⟩
  exact ((isIncreasing_iff.1 hP).1.imp (S := fun a b => P.position a h ≠ P.position b h)
    fun h => ne_of_lt h).forall ha hb hne hab

/-! ### Segments of row pictures -/

/-- The row picture at the parameter `u` of the segment from `P` to `P'`. -/
def interp (P P' : RowPicture L) (u : ℝ) : RowPicture L where
  left k := (1 - u) * P.left k + u * P'.left k
  right k := (1 - u) * P.right k + u * P'.right k
  through k i h := (1 - u) * P.through k i h + u * P'.through k i h
  below k i h := (1 - u) * P.below k i h + u * P'.below k i h
  above k i h := (1 - u) * P.above k i h + u * P'.above k i h

/-- The positions on a segment of pictures. -/
theorem position_interp (P P' : RowPicture L) (u : ℝ) (σ : Slot L) (h : ℝ) :
    (P.interp P' u).position σ h = (1 - u) * P.position σ h + u * P'.position σ h := by
  rcases σ with _ | _ | _ | ⟨k, b⟩
  iterate 3 rfl
  cases b <;> rfl

/-- Increasing lists stay increasing along a segment. -/
theorem IsIncreasing.interp {P P' : RowPicture L} {l : List (Slot L)} {h u : ℝ}
    (hP : P.IsIncreasing l h) (hP' : P'.IsIncreasing l h) (hu : u ∈ Icc (0 : ℝ) 1) :
    (P.interp P' u).IsIncreasing l h := by
  obtain ⟨h1, h2⟩ := isIncreasing_iff.1 hP
  obtain ⟨h1', h2'⟩ := isIncreasing_iff.1 hP'
  have key : ∀ {x y x' y' : ℝ}, x < y → x' < y' →
      (1 - u) * x + u * x' < (1 - u) * y + u * y' := fun {x y x' y'} hx hx' => by
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using hx
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hx.le (by linarith [hu.2]))
        (mul_lt_mul_of_pos_left hx' h0)
  refine isIncreasing_iff.2 ⟨(h1.and h1').imp fun h => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · rw [position_interp, position_interp]
    exact key h.1 h.2
  · rw [position_interp]
    have := key (h2 a ha).1 (h2' a ha).1
    linarith
  · rw [position_interp]
    have := key (h2 a ha).2 (h2' a ha).2
    linarith

/-- The ordered pictures of one shape form a convex set. -/
theorem IsOrdered.interp {P P' : RowPicture L} {lo bot top hi u : ℝ}
    (hP : P.IsOrdered lo bot top hi) (hP' : P'.IsOrdered lo bot top hi)
    (hu : u ∈ Icc (0 : ℝ) 1) : (P.interp P' u).IsOrdered lo bot top hi where
  lo_lt := hP.lo_lt
  bot_lt := hP.bot_lt
  top_lt := hP.top_lt
  contDiff σ := by
    rw [show (P.interp P' u).position σ = fun h => (1 - u) * P.position σ h + u * P'.position σ h
      from funext (position_interp P P' u σ)]
    exact (contDiff_const.mul (hP.contDiff σ)).add (contDiff_const.mul (hP'.contDiff σ))
  low h hh := (hP.low h hh).interp (hP'.low h hh) hu
  mid h hh := (hP.mid h hh).interp (hP'.mid h hh) hu
  high h hh := (hP.high h hh).interp (hP'.high h hh) hu
  bottom := hP.bottom.interp hP'.bottom hu
  top_base := hP.top_base.interp hP'.top_base hu

section

variable {P P' : RowPicture L} {lo bot top hi h : ℝ} (hP : P.IsOrdered lo bot top hi)
include hP

/-- A slot lies inside the square at the heights at which it is present. -/
theorem IsOrdered.position_mem {σ : Slot L} (hσ : h ∈ σ.heights lo bot top hi) :
    P.position σ h ∈ Ioo (0 : ℝ) 1 :=
  (isIncreasing_iff.1
    (hP.isIncreasing (σ.heights_subset hP.lo_lt.le hP.bot_lt.le hP.top_lt.le hσ))).2 σ
      (mem_levelSlots hP.bot_lt hσ)

/-- Slots present at one height at the same position are equal. -/
theorem IsOrdered.eq_of_position_eq {σ τ : Slot L} (hσ : h ∈ σ.heights lo bot top hi)
    (hτ : h ∈ τ.heights lo bot top hi) (e : P.position σ h = P.position τ h) : σ = τ :=
  (hP.isIncreasing (σ.heights_subset hP.lo_lt.le hP.bot_lt.le hP.top_lt.le hσ)).eq_of_eq
    (mem_levelSlots hP.bot_lt hσ) (mem_levelSlots hP.bot_lt hτ) e

/-- **The order of two slots present at a height is that of the shape.** -/
theorem IsOrdered.position_lt_iff (hP' : P'.IsOrdered lo bot top hi) {σ τ : Slot L}
    (hσ : h ∈ σ.heights lo bot top hi) (hτ : h ∈ τ.heights lo bot top hi) :
    P.position σ h < P.position τ h ↔ P'.position σ h < P'.position τ h := by
  have hh := σ.heights_subset hP.lo_lt.le hP.bot_lt.le hP.top_lt.le hσ
  have ha := mem_levelSlots hP.bot_lt hσ
  have hb := mem_levelSlots hP.bot_lt hτ
  exact ⟨(hP.isIncreasing hh).lt_of_lt (hP'.isIncreasing hh) ha hb,
    (hP'.isIncreasing hh).lt_of_lt (hP.isIncreasing hh) ha hb⟩

/-- The left edge of a coupon is left of its right edge. -/
theorem IsOrdered.left_lt_right (k : Fin m) : P.left k < P.right k := by
  have h := (isIncreasing_iff.1 (hP.mid bot ⟨le_rfl, hP.bot_lt.le⟩)).1
  rw [midSlots, List.pairwise_flatMap] at h
  have := h.1 k (List.mem_finRange k)
  rw [blockSlots, List.pairwise_append] at this
  simpa [position] using this.2.1

end

/-- An ordered picture stays ordered over fewer heights. -/
theorem IsOrdered.mono {P : RowPicture L} {lo lo' bot top hi' hi : ℝ}
    (hP : P.IsOrdered lo bot top hi) (h₁ : lo ≤ lo') (h₂ : lo' < bot) (h₃ : top < hi')
    (h₄ : hi' ≤ hi) : P.IsOrdered lo' bot top hi' where
  lo_lt := h₂
  bot_lt := hP.bot_lt
  top_lt := h₃
  contDiff := hP.contDiff
  low h hh := hP.low h ⟨h₁.trans hh.1, hh.2⟩
  mid := hP.mid
  high h hh := hP.high h ⟨hh.1, hh.2.trans h₄⟩
  bottom := hP.bottom
  top_base := hP.top_base

end RowPicture

end RibbonGraphB

end
