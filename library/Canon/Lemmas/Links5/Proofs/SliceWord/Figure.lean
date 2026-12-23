import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Lemmas.Links5.Proofs.SliceWord.Track
import Canon.Lemmas.Published5.SliceWordUnique

/-!
# The figure of a polygonal ribbon graph

In a layout coupons are points. The figure of a layout is the ribbon graph in space with squares in
their places. The viewer sees the first two coordinates of the layout, the second one being the
height. The strands of a drawing of the figure run along the strands of the chart of the layout.

## Main definitions

* `Links5.SliceWord.figure`: the figure of a layout, with given squares for its coupons.
* `Links5.SliceWord.IsThickening`: the squares are small, and they contain what they replace.
* `Links5.SliceWord.Tracks`: a strand of a chart runs along a strand of a drawing.

## Main statements

* `Links5.SliceWord.exists_tracks`: there is such a strand of the chart.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5
open RibbonGraphB (Figure unitSquare outward)
open RibbonSkein.OtherBridge (labelArrow)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)}

/-- A point of space in the coordinates of figures: the distance towards the viewer, then the place
on the drawing, then the height. -/
def seen (z : Point) : ℝ × ℝ × ℝ := (z 2, z 0, z 1)

/-- The figure of a layout, its coupons being the squares `κ` between the heights `ε` below and `ε`
above their points. The ribbons are the segments outside the coupons at which they end, and they
face the viewer. -/
def figure (L : Layout S) (κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ) (ε : ℝ) : Figure V :=
  ({z | ∃ k, ∃ t ∈ Icc (0 : ℝ) 1,
      (∀ b c, S.node k b = .inr (.inl c) → ε ≤ |L.point k t 1 - L.coupon c 1|) ∧
      ∃ a > (0 : ℝ), z = (seen (L.point k t), a • seen (L.dir k), (1, 0, 0), S.colour k)},
    range fun c => (κ c, labelArrow (S.label c)))

/-- The squares `κ` thicken the coupons of the layout by `ε`: the square of a coupon has its bases
at the heights `ε` below and `ε` above the point of the coupon, no other node is nearer than `2ε` to
this height, and the square contains the point and the parts of the legs between the bases. -/
structure IsThickening (L : Layout S) (κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ) (ε : ℝ) :
    Prop where
  pos : 0 < ε
  far : ∀ c n, n ≠ .inr (.inl c) → 2 * ε < |L.pos n 1 - L.coupon c 1|
  lower : ∀ c q, q.1.2 = 0 → (κ c q).2.2 = L.coupon c 1 - ε
  upper : ∀ c q, q.1.2 = 1 → (κ c q).2.2 = L.coupon c 1 + ε
  centre : ∀ c, seen (L.coupon c) ∈ range (κ c)
  legs : ∀ c k b, S.node k b = .inr (.inl c) → ∀ t ∈ Icc (0 : ℝ) 1,
    |L.point k t 1 - L.coupon c 1| ≤ ε → seen (L.point k t) ∈ range (κ c)

variable {L : Layout S} {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}

/-- The strand `i` of the chart runs along the strand `a` of a drawing, with its colour and
direction. -/
structure Tracks (C : Chart V) (a : LevelStrand V) (i : Fin C.size) : Prop where
  lo_le : C.lo i ≤ a.lo
  le_hi : a.hi ≤ C.hi i
  strandEnd : C.strandEnd i = a.label.down
  place : ∀ y ∈ Icc a.lo a.hi, seen (C.place i y) = a.point y

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A segment reaches the heights of its points. -/
theorem reaches_point {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {S : Shape κ Coupon} {L : Layout S} (hs : L.HasSlopes) {k : Fin S.numSegments} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    L.Reaches k (L.point k t 1) ∧ L.paramAt k (L.point k t 1) = t := by
  have h1 : L.point k t 1 = L.pos (S.node k false) 1 + t * L.dir k 1 := by simp [Layout.point]
  have h2 := L.dir_apply_one k
  refine ⟨⟨?_, hs k⟩, ?_⟩
  · rw [h1, show L.pos (S.node k true) 1 = L.pos (S.node k false) 1 + L.dir k 1 by linarith]
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (L.dir k 1))]
  · rw [Layout.paramAt, h1, add_sub_cancel_left, mul_div_cancel_right₀ _ (hs k)]

/-- Different points of space are seen as different points. -/
theorem seen_injective : Function.Injective seen := fun z w h => by
  simp only [seen, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.2.1, h.2.2, h.1]

/-- A point of a ribbon of the figure is no point of a coupon. -/
theorem point_ne_coupon (hL : L.IsAdmissible) (hκ : 0 < ε) {k : Fin S.numSegments} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : ∀ b c, S.node k b = .inr (.inl c) → ε ≤ |L.point k t 1 - L.coupon c 1|)
    (c : Fin S.numCoupons) : L.point k t ≠ L.coupon c := fun h => by
  have key : ∀ b : Bool, t = (if b then 1 else 0) → False := fun b hb => by
    have hp : L.pos (S.node k b) = L.pos (.inr (.inl c)) := by
      rw [← show L.point k t = L.pos (S.node k b) by cases b <;> simp [hb]]
      exact h
    have := hv b c (hL.pos_injective hp)
    rw [h, sub_self, abs_zero] at this
    exact this.not_gt hκ
  rcases ht.1.eq_or_lt with h0 | h0
  · exact key false (by simp [← h0])
  rcases ht.2.eq_or_lt with h1 | h1
  · exact key true (by simp [h1])
  · exact hL.ne_coupon k c t ⟨h0, h1⟩ h

/-- The strands of a drawing of the layout run along strands of its chart. -/
theorem exists_tracks (hL : L.IsAdmissible) (hs : L.HasSlopes) (hC : IsStrandChart L C strand)
    (hκ : 0 < ε) {a : LevelStrand V} (ha : a.lo < a.hi)
    (hc : ContinuousOn a.place (Icc a.lo a.hi))
    (hF : ∀ h ∈ Icc a.lo a.hi, ∃ z ∈ (figure L κ ε).1, z.1.2.2 = h ∧ a.Carries z) :
    ∃ i, Tracks C a i := by
  set f : ℝ → Point := fun y => !₂[(a.place y).2, y, (a.place y).1] with hf
  have hseen : ∀ y, seen (f y) = a.point y := fun y => rfl
  have key : ∀ y ∈ Icc a.lo a.hi, ∃ k, L.Reaches k y ∧ L.point k (L.paramAt k y) = f y ∧
      (∀ c, f y ≠ L.coupon c) ∧ S.colour k = a.label.down.1 ∧
      (y ∈ Ioo a.lo a.hi → 0 < outward a.label.down.2 * L.dir k 1) := fun y hy => by
    obtain ⟨_, ⟨k, t, ht, hv, r, hr, rfl⟩, hy', h1, h2, h3, -, h4⟩ := hF y hy
    obtain ⟨h5, h6⟩ := reaches_point hs (k := k) ht
    have e : L.point k t 1 = y := hy'
    have e' : L.point k t = f y := seen_injective (h2.trans (congrArg a.point e))
    rw [e] at h5 h6
    refine ⟨k, h5, by rw [h6, e'], fun c => e' ▸ point_ne_coupon hL hκ ht hv c, h3, fun hy => ?_⟩
    have := h4 (show L.point k t 1 ∈ Ioo a.lo a.hi from e ▸ hy)
    change 0 < outward a.label.down.2 * (r * L.dir k 1) at this
    rw [mul_left_comm] at this
    exact pos_of_mul_pos_right this hr.le
  have mem : ∀ {k y}, L.Reaches k y → y ∈ Icc (C.lo (strand k)) (C.hi (strand k)) :=
    fun {k y} h => hC.toIsRead.mem_strand h
  have hap : ∀ y ∈ Icc a.lo a.hi, ∀ i j, y ∈ Icc (C.lo i) (C.hi i) → y ∈ Icc (C.lo j) (C.hi j) →
      C.place i y = f y → C.place j y = f y →
        i = j ∨ y = C.lo i ∧ y = C.lo j ∨ y = C.hi i ∧ y = C.hi j := fun y hy i j hi hj ei ej => by
    obtain ⟨-, -, -, hne, -⟩ := key y hy
    exact (hC.apart hi hj (ei.trans ej.symm)).imp_right fun h => h.imp_right fun h =>
      h.resolve_right fun ⟨c, hc⟩ => hne c (ei.symm.trans hc)
  obtain ⟨i, hlo, hhi, hp⟩ := exists_strand hC.isGraphs ha (f := f) (by
      simp only [hf]
      have h1 := continuous_fst.comp_continuousOn hc
      have h2 := continuous_snd.comp_continuousOn hc
      fun_prop) (fun y hy => by
      obtain ⟨k, hk, hkp, -⟩ := key y hy
      exact ⟨strand k, mem hk, by rw [← hC.place k y hk, hkp]⟩)
    fun y hy => hap y (Ioo_subset_Icc_self hy)
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 ha
  have hy' := Ioo_subset_Icc_self hy
  obtain ⟨k, hk, hkp, -, hcol, hdir⟩ := key y hy'
  have hi : y ∈ Icc (C.lo i) (C.hi i) := ⟨hlo.trans hy'.1, hy'.2.trans hhi⟩
  obtain rfl : i = strand k := by
    rcases hap y hy' i (strand k) hi (mem hk) (hp y hy') (by rw [← hC.place k y hk, hkp]) with
      h | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, absurd h (hlo.trans_lt hy.1).ne', absurd h (hy.2.trans_le hhi).ne]
  refine ⟨_, hlo, hhi, ?_, fun y hy => by rw [hp y hy, hseen]⟩
  rw [hC.strandEnd]
  refine Prod.ext hcol ?_
  have := hdir hy
  show decide (0 < L.dir k 1) = _
  cases h : a.label.down.2 <;> simp only [h, outward] at this ⊢ <;> simp at this ⊢ <;> linarith

end Links5.SliceWord
