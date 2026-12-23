import Canon.Lemmas.Links5.Proofs.SliceWord.Row

/-!
# The legs of a coupon of a layout

## Main definitions

* `Links5.SliceWord.legsBelow`, `Links5.SliceWord.legsAbove`: the strands of the chart of a layout
  at the two sides of a coupon, from left to right.

## Main statements

* `Links5.SliceWord.isOrdered_legsBelow`, `Links5.SliceWord.isOrdered_legsAbove`: near the coupon
  they are in this order, and they are in the square of the coupon.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel
open RibbonGraphB (unitSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

/-- The place of a leg of a coupon at a height. -/
theorem point_leg (hs : L.HasSlopes) {k : Fin S.numSegments} {b : Bool} {c : Fin S.numCoupons}
    (h : S.node k b = .inr (.inl c)) (y : ℝ) (i : Fin 3) :
    L.point k (L.paramAt k y) i =
      L.coupon c i + (y - L.coupon c 1) * (L.dir k i / L.dir k 1) := by
  have e := congrArg (fun p : Point => p i) (point_node hs k b)
  simp only [h, Layout.point, Layout.paramAt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e ⊢
  change _ = L.coupon c i at e
  rw [← e]
  change _ = _ + (L.coupon c 1 - _) / _ * _ + _
  ring

variable (S) in
/-- The segment at a place of a coupon. -/
def leg (c : Fin S.numCoupons) (p : (S.label c).Port) : Fin S.numSegments :=
  S.segmentAtStop (.inl ⟨c, p⟩)

variable (strand) in
/-- The strands that end at the lower side of a coupon, from left to right. -/
def legsBelow (c : Fin S.numCoupons) : List (Fin C.size) :=
  List.ofFn fun j => strand (leg S c (.inl j))

variable (strand) in
/-- The strands that begin at the upper side of a coupon, from left to right. -/
def legsAbove (c : Fin S.numCoupons) : List (Fin C.size) :=
  List.ofFn fun j => strand (leg S c (.inr j))

/-- The node at the height of a coupon is the coupon. -/
theorem eq_coupon (hκ : IsThickening L κ ε) {n : S.Node} {c : Fin S.numCoupons}
    (h : L.pos n 1 = L.coupon c 1) : n = .inr (.inl c) := by
  by_contra hne
  have := hκ.far c n hne
  rw [h, sub_self, abs_zero] at this
  linarith [hκ.pos]

variable (hL : L.IsAdmissible) (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
include hL hC

/-- The lower legs of a coupon have the labels of its lower line. -/
theorem map_legsBelow (c : Fin S.numCoupons) :
    (legsBelow strand c).map C.strandEnd = (S.label c).bottom := by
  rw [legsBelow, List.map_ofFn]
  refine Eq.trans (congrArg List.ofFn (funext fun j => ?_)) (List.ofFn_get _)
  exact (hC.strandEnd _).trans (hL.segmentEnd_below (.inr c) j)

/-- The upper legs of a coupon have the labels of its upper line. -/
theorem map_legsAbove (c : Fin S.numCoupons) :
    (legsAbove strand c).map C.strandEnd = (S.label c).top := by
  rw [legsAbove, List.map_ofFn]
  refine Eq.trans (congrArg List.ofFn (funext fun j => ?_)) (List.ofFn_get _)
  exact (hC.strandEnd _).trans (hL.segmentEnd_above (.inr c) j)

include hs

omit hC in
/-- The lower legs of a coupon are the segments with their upper node there. -/
theorem exists_leg_below_iff {c : Fin S.numCoupons} {k : Fin S.numSegments} :
    (∃ j, leg S c (.inl j) = k) ↔ L.highNode k = .inr (.inl c) :=
  hL.mem_below_iff (a := .inr c) (fun k _ _ => hs k) k

omit hC in
/-- The upper legs of a coupon are the segments with their lower node there. -/
theorem exists_leg_above_iff {c : Fin S.numCoupons} {k : Fin S.numSegments} :
    (∃ j, leg S c (.inr j) = k) ↔ L.lowNode k = .inr (.inl c) :=
  hL.mem_above_iff (a := .inr c) (fun k _ _ => hs k) k

variable (hκ : IsThickening L κ ε)
include hκ

/-- The lower legs of a coupon are the strands that end at its height. -/
theorem mem_legsBelow {c : Fin S.numCoupons} {i : Fin C.size} :
    i ∈ legsBelow strand c ↔ C.hi i = L.coupon c 1 := by
  rw [legsBelow, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact hC.hi_coupon ((exists_leg_below_iff hL hs).1 ⟨j, rfl⟩)
  · intro h
    obtain ⟨k, rfl, hk⟩ := hC.exists_segment i _ (right_mem_Icc.2 (hC.lo_lt_hi i).le)
    obtain ⟨j, hj⟩ := (exists_leg_below_iff hL hs).2 (eq_coupon hκ (h ▸
      le_antisymm (hC.le_hi k) ((L.reaches_iff (hs k)).1 hk).2))
    exact ⟨j, by rw [hj]⟩

/-- The upper legs of a coupon are the strands that begin at its height. -/
theorem mem_legsAbove {c : Fin S.numCoupons} {i : Fin C.size} :
    i ∈ legsAbove strand c ↔ C.lo i = L.coupon c 1 := by
  rw [legsAbove, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact hC.lo_coupon ((exists_leg_above_iff hL hs).1 ⟨j, rfl⟩)
  · intro h
    obtain ⟨k, rfl, hk⟩ := hC.exists_segment i _ (left_mem_Icc.2 (hC.lo_lt_hi i).le)
    obtain ⟨j, hj⟩ := (exists_leg_above_iff hL hs).2 (eq_coupon hκ (h ▸
      le_antisymm ((L.reaches_iff (hs k)).1 hk).1 (hC.lo_le k)))
    exact ⟨j, by rw [hj]⟩

/-- Just below a coupon its legs are in order, and they are in its square. -/
theorem isOrdered_legsBelow {c : Fin S.numCoupons} {y : ℝ}
    (hy : y ∈ Ico (L.coupon c 1 - ε) (L.coupon c 1)) :
    C.IsOrdered y (legsBelow strand c) ∧
      ∀ i ∈ legsBelow strand c, seen (C.place i y) ∈ range (κ c) := by
  have hnode : ∀ j, S.node (leg S c (.inl j)) _ = .inr (.inl c) := fun j =>
    S.node_segmentAtStop (.inl ⟨c, .inl j⟩)
  have hreach : ∀ j, L.Reaches (leg S c (.inl j)) y := fun j => by
    have h := (exists_leg_below_iff hL hs).1 ⟨j, rfl⟩
    have hlt := L.pos_lowNode_lt_highNode (hs (leg S c (.inl j)))
    rw [L.reaches_iff (hs _), h]
    rw [h] at hlt
    change _ < L.coupon c 1 at hlt
    have hf := hκ.far c (L.lowNode (leg S c (.inl j))) fun e => hlt.ne (by rw [e]; rfl)
    rw [abs_of_neg (by linarith)] at hf
    exact ⟨by linarith [hy.1, hκ.pos], hy.2.le⟩
  have hx : ∀ j, C.place (strand (leg S c (.inl j))) y 0 = L.coupon c 0 + (L.coupon c 1 - y) *
      (L.outward (.inl ⟨c, .inl j⟩) 0 / -L.outward (.inl ⟨c, .inl j⟩) 1) := fun j => by
    rw [← hC.place _ _ (hreach j), point_leg hs (hnode j), L.outward_eq, leg]
    split_ifs <;> simp <;> ring
  refine ⟨List.pairwise_ofFn.2 fun i j hij => ?_, fun i hi => ?_⟩
  · rw [hx, hx]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hL.order_bottom c hij) (sub_pos.2 hy.2)) _
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
    rw [← hC.place _ _ (hreach j)]
    refine hκ.legs c _ _ (hnode j) _ (L.paramAt_mem (hreach j)) ?_
    rw [L.point_paramAt_one (hs _), abs_le]
    constructor <;> linarith [hy.1, hy.2, hκ.pos]

/-- Just above a coupon its legs are in order, and they are in its square. -/
theorem isOrdered_legsAbove {c : Fin S.numCoupons} {y : ℝ}
    (hy : y ∈ Ioc (L.coupon c 1) (L.coupon c 1 + ε)) :
    C.IsOrdered y (legsAbove strand c) ∧
      ∀ i ∈ legsAbove strand c, seen (C.place i y) ∈ range (κ c) := by
  have hnode : ∀ j, S.node (leg S c (.inr j)) _ = .inr (.inl c) := fun j =>
    S.node_segmentAtStop (.inl ⟨c, .inr j⟩)
  have hreach : ∀ j, L.Reaches (leg S c (.inr j)) y := fun j => by
    have h := (exists_leg_above_iff hL hs).1 ⟨j, rfl⟩
    have hlt := L.pos_lowNode_lt_highNode (hs (leg S c (.inr j)))
    rw [L.reaches_iff (hs _), h]
    rw [h] at hlt
    change L.coupon c 1 < _ at hlt
    have hf := hκ.far c (L.highNode (leg S c (.inr j))) fun e => hlt.ne' (by rw [e]; rfl)
    rw [abs_of_pos (by linarith)] at hf
    exact ⟨hy.1.le, by linarith [hy.2, hκ.pos]⟩
  have hx : ∀ j, C.place (strand (leg S c (.inr j))) y 0 = L.coupon c 0 + (y - L.coupon c 1) *
      (L.outward (.inl ⟨c, .inr j⟩) 0 / L.outward (.inl ⟨c, .inr j⟩) 1) := fun j => by
    rw [← hC.place _ _ (hreach j), point_leg hs (hnode j), L.outward_eq, leg]
    split_ifs <;> simp
  refine ⟨List.pairwise_ofFn.2 fun i j hij => ?_, fun i hi => ?_⟩
  · rw [hx, hx]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hL.order_top c hij) (sub_pos.2 hy.1)) _
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
    rw [← hC.place _ _ (hreach j)]
    refine hκ.legs c _ _ (hnode j) _ (L.paramAt_mem (hreach j)) ?_
    rw [L.point_paramAt_one (hs _), abs_le]
    constructor <;> linarith [hy.1, hy.2, hκ.pos]

end Links5.SliceWord
