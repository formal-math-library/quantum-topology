import Canon.Lemmas.Links5.Proofs.SliceWord.Figure

/-!
# Parts of strands of a chart as strands of a drawing

The figure of a layout is drawn by the parts of the strands of its chart outside the coupons at
which they end.

## Main definitions

* `Links5.SliceWord.part`: the part of a strand between two heights.

## Main statements

* `Links5.SliceWord.isDrawnBy_of_parts`: parts of strands that have all visible points of a slab
  draw the figure there.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5
open RibbonGraphB (unitSquare outward)
open RibbonSkein.OtherBridge (labelArrow)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

variable (C) in
/-- The part of the strand `i` of the chart between the heights `p` and `q`, as a strand of a
drawing. -/
def part (p q : ℝ) (i : Fin C.size) : LevelStrand V :=
  ⟨p, q, fun y => (C.place i y 2, C.place i y 0), ⟨C.strandEnd i⟩⟩

variable (L C) in
/-- The point of the strand `i` at the height `y` is not nearer in height than `ε` to a coupon at
which the strand ends. -/
def IsShown (ε : ℝ) (i : Fin C.size) (y : ℝ) : Prop :=
  ∀ c, C.lo i = L.coupon c 1 ∨ C.hi i = L.coupon c 1 → ε ≤ |y - L.coupon c 1|

variable (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
include hs hC

/-- A segment on a strand is carried by every part of the strand at its height. -/
theorem carries_part {k : Fin S.numSegments} {t p q r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r)
    (hpq : L.point k t 1 ∈ Icc p q) : (part C p q (strand k)).Carries
      (seen (L.point k t), r • seen (L.dir k), (1, 0, 0), S.colour k) := by
  obtain ⟨h₁, h₂⟩ := reaches_point hs (k := k) ht
  have hp := hC.place k _ h₁
  rw [h₂] at hp
  refine ⟨hpq, ?_, ?_, ⟨1, one_pos, 0, by simp⟩, fun _ => ?_⟩
  · show seen (L.point k t) = ((C.place _ (L.point k t 1) 2, C.place _ (L.point k t 1) 0).1,
      (C.place _ (L.point k t 1) 2, C.place _ (L.point k t 1) 0).2, L.point k t 1)
    rw [← hp]
    rfl
  · exact congrArg Prod.fst (hC.strandEnd k).symm
  · show 0 < outward (C.strandEnd (strand k)).2 * (r * L.dir k 1)
    rw [hC.strandEnd]
    have := hs k
    rcases this.lt_or_gt with h | h
    · simp [Layout.segmentEnd, outward, h.not_gt, mul_neg_of_pos_of_neg hr h]
    · simp [Layout.segmentEnd, outward, h, hr]

/-- A visible point of a strand is a point of a ribbon, and every part of the strand at its height
carries it. -/
theorem exists_carries {i : Fin C.size} {y p q : ℝ} (hy : y ∈ Icc (C.lo i) (C.hi i))
    (hv : IsShown L C ε i y) (hpq : y ∈ Icc p q) :
    ∃ z ∈ (figure L κ ε).1, z.1.2.2 = y ∧ (part C p q i).Carries z := by
  obtain ⟨k, rfl, hk⟩ := hC.exists_segment i y hy
  have ht := L.paramAt_mem hk
  have hy1 := L.point_paramAt_one (hs k) y
  refine ⟨_, ⟨k, _, ht, fun b c hbc => ?_, 1, one_pos, rfl⟩, hy1,
    carries_part hs hC ht one_pos (by rwa [hy1])⟩
  rw [hy1]
  refine hv c ?_
  rcases L.nodes_cases k (hs k) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases b
  exacts [.inl (hC.lo_coupon (h.symm.trans hbc)), .inr (hC.hi_coupon (h'.symm.trans hbc)),
    .inr (hC.hi_coupon (h.symm.trans hbc)), .inl (hC.lo_coupon (h'.symm.trans hbc))]

variable (hfar : ∀ c n, n ≠ .inr (.inl c) → 2 * ε < |L.pos n 1 - L.coupon c 1|)
include hfar

/-- A point of a ribbon is a visible point of a strand, and every part of the strand at its height
carries it. -/
theorem exists_isShown {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V}
    (hz : z ∈ (figure L κ ε).1) : ∃ i, z.1.2.2 ∈ Icc (C.lo i) (C.hi i) ∧
      IsShown L C ε i z.1.2.2 ∧ ∀ p q, z.1.2.2 ∈ Icc p q → (part C p q i).Carries z := by
  obtain ⟨k, t, ht, hv, r, hr, rfl⟩ := hz
  obtain ⟨hk, -⟩ := reaches_point hs (k := k) ht
  refine ⟨strand k, hC.toIsRead.mem_strand hk, fun c hc => ?_, fun p q h =>
    carries_part hs hC ht hr h⟩
  change ε ≤ |L.point k t 1 - L.coupon c 1|
  by_contra! hlt
  have key : ∀ b, |L.pos (S.node k b) 1 - L.coupon c 1| ≤ |L.point k t 1 - L.coupon c 1| →
      False := fun b hb => by
    by_cases hn : S.node k b = .inr (.inl c)
    · exact (hv b c hn).not_gt hlt
    · linarith [hfar c _ hn, abs_nonneg (L.pos (S.node k b) 1 - L.coupon c 1)]
  obtain ⟨h₁, h₂⟩ := (L.reaches_iff (hs k)).1 hk
  rcases hc with hc | hc
  · have := hC.lo_le k
    exact key _ (by
      rw [← hc, abs_of_nonneg, abs_of_nonneg] <;> rw [Layout.lowNode] at * <;> linarith)
  · have := hC.le_hi k
    exact key _ (by
      rw [← hc, abs_of_nonpos, abs_of_nonpos] <;> rw [Layout.highNode] at * <;> linarith)

/-- Parts of strands outside the coupons draw the figure in a slab if they have all its visible
points there. -/
theorem isDrawnBy_of_parts {s t : ℝ} {N : List (LevelStrand V)}
    (hN : ∀ a ∈ N, ∃ p q i, a = part C p q i ∧ C.lo i ≤ p ∧ q ≤ C.hi i ∧
      ∀ y ∈ Icc p q, IsShown L C ε i y)
    (hst : ∀ i, ∀ y ∈ Icc s t, y ∈ Icc (C.lo i) (C.hi i) → IsShown L C ε i y →
      ∃ p q, part C p q i ∈ N ∧ y ∈ Icc p q) :
    IsDrawnBy (figure L κ ε) s t N
      {w | ∃ c, w = (κ c, labelArrow (S.label c)) ∧ ∃ q, (κ c q).2.2 ∈ Icc s t} := by
  refine ⟨fun a ha => ?_, fun z hz hzst => ?_, ?_⟩
  · obtain ⟨p, q, i, rfl, hp, hq, hv⟩ := hN a ha
    refine ⟨?_, fun y hy => exists_carries hs hC ⟨hp.trans hy.1, hy.2.trans hq⟩ (hv y hy) hy⟩
    have hc := (hC.isGraphs i).2.1.mono (Icc_subset_Icc hp hq)
    exact ((PiLp.continuous_apply 2 _ 2).comp_continuousOn hc).prodMk
      ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hc)
  · obtain ⟨i, hi, hv, hcar⟩ := exists_isShown hs hC hfar hz
    obtain ⟨p, q, hpq, hy⟩ := hst i _ hzst hi hv
    exact ⟨_, hpq, hcar p q hy⟩
  · ext w
    constructor
    · rintro ⟨⟨c, rfl⟩, h⟩
      exact ⟨c, rfl, h⟩
    · rintro ⟨c, rfl, h⟩
      exact ⟨⟨c, rfl⟩, h⟩

end Links5.SliceWord
