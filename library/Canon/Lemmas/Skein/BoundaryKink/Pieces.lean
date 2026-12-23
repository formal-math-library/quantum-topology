/-
The ribbons of the kink at the boundary and of its two smoothings, inside and outside the
coordinate ball of the kink.
-/
import Canon.Lemmas.Skein.BoundaryKink.Chart

/-!
# The pictures of the kink and of its smoothings in the coordinate ball

The kink at the boundary of the half-plane, the arc and the loop of its `A`-smoothing and the arc
of its `B`-smoothing are ribbons over curves given in the cylinder coordinates of
`Canon/Lemmas/Skein/BoundaryKink/Defs.lean`.  Each of the three arcs is cut into its two tails,
where it is squeezed onto the boundary line, and a middle piece; the tails are common to the
three arcs and do not meet the coordinate ball `Skein.BoundaryKink.kinkBall`.  Inside the ball
the kink is the standard crossing of two ribbons, and the smoothings are the standard
smoothings; outside the ball every point of the kink lies on both smoothings, and conversely.

## Main statements

* `Skein.BoundaryKink.ribbon_kink`, `Skein.BoundaryKink.ribbon_out`,
  `Skein.BoundaryKink.ribbon_turn`: the three arcs as unions of two tails and a middle piece.
* `Skein.BoundaryKink.kinkBall_mem_kink`, `Skein.BoundaryKink.kinkBall_mem_out`,
  `Skein.BoundaryKink.kinkBall_mem_loop`, `Skein.BoundaryKink.kinkBall_mem_turn`: the pictures
  in the coordinate ball.
* `Skein.BoundaryKink.kink_subset`, `Skein.BoundaryKink.out_subset`,
  `Skein.BoundaryKink.loop_subset`, `Skein.BoundaryKink.turn_subset`: the pictures outside the
  coordinate ball.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.BoundaryKink

open HalfPlaneBand HalfPlaneCrossing

/-! ### Cylinder coordinates -/

/-- The wrapping has the period `64` in its second variable. -/
theorem cyl_add_int (a b : ℝ) (k : ℤ) : cyl a (b + 64 * k) = cyl a b :=
  (cyl_eq_iff.2 ⟨rfl, k, rfl⟩).symm

/-- The first coordinate of the wrapping has the period `64` in its second variable. -/
theorem cylX_sub (a b : ℝ) : cylX a (b - 64) = cylX a b := by
  rw [← cyl_val_zero, cyl_sub, cyl_val_zero]

/-- The second coordinate of the wrapping has the period `64` in its second variable. -/
theorem cylY_sub (a b : ℝ) : cylY a (b - 64) = cylY a b := by
  rw [← cyl_val_one, cyl_sub, cyl_val_one]

/-- The second coordinate of the wrapping is odd in its second variable. -/
theorem cylY_neg (a b : ℝ) : cylY a (-b) = -cylY a b := by
  rw [cylY, cylY, mul_neg, sin_neg, mul_neg]

/-- A point of the half-plane is the point with given cylinder coordinates exactly when its two
coordinates are those of that point. -/
theorem eq_cyl_iff {x : EuclideanHalfSpace 2} {a b : ℝ} :
    x = cyl a b ↔ x.val 0 = cylX a b ∧ x.val 1 = cylY a b := by
  constructor
  · rintro rfl
    exact ⟨cyl_val_zero a b, cyl_val_one a b⟩
  · rintro ⟨h0, h1⟩
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact h0.trans (cyl_val_zero a b).symm
    · exact h1.trans (cyl_val_one a b).symm

/-- The rounded absolute value is at most `3` on `[-3, 3]`. -/
theorem smoothAbs_le_three {w : ℝ} (h : |w| ≤ 3) : smoothAbs w ≤ 3 := by
  rcases le_or_gt (3 / 2) |w| with h1 | h1
  · rw [smoothAbs_eq_abs_of_le h1]
    exact h
  · linarith [smoothAbs_le w]

/-- The rounded absolute value of the triangle wave has the period `64`. -/
theorem smoothAbs_zag_add_int (b : ℝ) (k : ℤ) :
    smoothAbs (zag (b + 64 * k)) = smoothAbs (zag b) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e : b + 64 * ((n + 1 : ℤ) : ℝ) = b + 64 * (n : ℤ) + 64 := by
      push_cast
      ring
    rw [e, zag_add, smoothAbs_neg, ih]
  | pred n ih =>
    have e : b + 64 * ((-(n : ℤ) : ℤ) : ℝ) = b + 64 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 64 := by
      push_cast
      ring
    rw [e, zag_add, smoothAbs_neg] at ih
    exact ih

/-- The second cylinder coordinate of the arc of the `B`-smoothing before its second turn. -/
theorem turnB_eq_of_le {w : ℝ} (h : w ≤ 62) : turnB w = -smoothAbs w := by
  rw [turnB, smoothAbs_of_le_neg (w := w - 64) (by linarith)]
  ring

/-- The second cylinder coordinate of the arc of the `B`-smoothing after its first turn. -/
theorem turnB_eq_of_ge {w : ℝ} (h : 3 / 2 ≤ w) : turnB w = smoothAbs (w - 64) - 64 := by
  rw [turnB, smoothAbs_of_ge h]
  ring

/-- The height of the kink away from its second passage through the double point. -/
theorem kinkH_of_le {w : ℝ} (h : w ≤ 62) : kinkH w = -zag w + hill w := by
  rw [kinkH, hill_of_le_neg (w := w - 64) (by linarith), sub_zero]

/-- The height of the kink away from its first passage through the double point. -/
theorem kinkH_of_ge {w : ℝ} (h : 3 / 2 ≤ w) : kinkH w = -zag w - hill (w - 64) := by
  rw [kinkH, hill_of_ge h, add_zero]

/-! ### Tails and middle pieces -/

/-- The first tail of the three arcs: the ribbon over the curve with cylinder coordinates
`(w, w)`, `-8 ≤ w ≤ -7`, squeezed onto the boundary line at `w = -8`, at the height `-w`. -/
def tailS : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-8 : ℝ) (-7), x.1.val 0 = cylX w w * Real.smoothTransition (w + 8) ∧
    x.1.val 1 = cylY w w ∧ |x.2 + w| ≤ 1 / 4}

/-- The last tail of the three arcs: the ribbon over the curve with cylinder coordinates
`(-c, c)`, `6 ≤ c ≤ 7`, squeezed onto the boundary line at `c = 7`, at the height `c`. -/
def tailE : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ c ∈ Icc (6 : ℝ) 7, x.1.val 0 = cylX (-c) c * Real.smoothTransition (7 - c) ∧
    x.1.val 1 = cylY (-c) c ∧ |x.2 - c| ≤ 1 / 4}

/-- The ribbon of half-width `1/4` over the curve with cylinder coordinates `(α w, β w)`,
`w ∈ W`, with its middle line at the height `η w`. -/
def mid (α β η : ℝ → ℝ) (W : Set ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ W, x.1 = cyl (α w) (β w) ∧ |x.2 - η w| ≤ 1 / 4}

/-- A ribbon from the parameter `-8` to the parameter `Q` which starts along the first tail and
finishes along the last tail is the union of the two tails and of its middle piece. -/
theorem ribbon_eq_union {X Y H α β : ℝ → ℝ} {Q Q₁ d : ℝ} (hQ : Q = Q₁ + 1) (hd : Q₁ = d + 6)
    (h7 : -7 ≤ Q₁)
    (hS : ∀ w ∈ Icc (-8 : ℝ) (-7), X w = cylX w w ∧ Y w = cylY w w ∧ H w = -w)
    (hM : ∀ w ∈ Icc (-7 : ℝ) Q₁, X w = cylX (α w) (β w) ∧ Y w = cylY (α w) (β w))
    (hE : ∀ w ∈ Icc Q₁ Q, X w = cylX (-(w - d)) (w - d) ∧ Y w = cylY (-(w - d)) (w - d) ∧
      H w = w - d) :
    ribbon X Y H (-8) Q = tailS ∪ mid α β H (Icc (-7) Q₁) ∪ tailE := by
  ext x
  constructor
  · rintro ⟨w, hw, h0, h1, h2⟩
    rcases le_or_gt w (-7) with h7' | h7'
    · left; left
      obtain ⟨e0, e1, e2⟩ := hS w ⟨hw.1, h7'⟩
      refine ⟨w, ⟨hw.1, h7'⟩, ?_, ?_, ?_⟩
      · rw [h0, e0, cut_eq_left (by linarith), sub_neg_eq_add]
      · rw [h1, e1]
      · rw [e2, sub_neg_eq_add] at h2
        exact h2
    · rcases le_or_gt w Q₁ with hq | hq
      · left; right
        obtain ⟨e0, e1⟩ := hM w ⟨h7'.le, hq⟩
        refine ⟨w, ⟨h7'.le, hq⟩, eq_cyl_iff.2 ⟨?_, ?_⟩, h2⟩
        · rw [h0, e0, cut_eq_one (by linarith) (by linarith), mul_one]
        · rw [h1, e1]
      · right
        obtain ⟨e0, e1, e2⟩ := hE w ⟨hq.le, hw.2⟩
        refine ⟨w - d, ⟨by linarith, by linarith [hw.2]⟩, ?_, ?_, ?_⟩
        · rw [h0, e0, cut_eq_right (by linarith)]
          congr 2
          linarith
        · rw [h1, e1]
        · rw [e2] at h2
          exact h2
  · rintro ((⟨w, hw, h0, h1, h2⟩ | ⟨w, hw, h1, h2⟩) | ⟨c, hc, h0, h1, h2⟩)
    · obtain ⟨e0, e1, e2⟩ := hS w hw
      refine ⟨w, ⟨hw.1, by linarith [hw.2]⟩, ?_, ?_, ?_⟩
      · rw [h0, e0, cut_eq_left (by linarith [hw.2]), sub_neg_eq_add]
      · rw [h1, e1]
      · rw [e2, sub_neg_eq_add]
        exact h2
    · obtain ⟨e0, e1⟩ := hM w hw
      obtain ⟨f0, f1⟩ := eq_cyl_iff.1 h1
      refine ⟨w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_, ?_, h2⟩
      · rw [f0, e0, cut_eq_one (by linarith [hw.1]) (by linarith [hw.2]), mul_one]
      · rw [f1, e1]
    · obtain ⟨e0, e1, e2⟩ := hE (c + d) ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [add_sub_cancel_right] at e0 e1 e2
      refine ⟨c + d, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_, ?_, ?_⟩
      · rw [h0, e0, cut_eq_right (by linarith [hc.1])]
        congr 2
        linarith
      · rw [h1, e1]
      · rw [e2]
        exact h2

/-- The kink is the union of the two tails and of its middle piece. -/
theorem ribbon_kink :
    ribbon kinkX kinkY kinkH (-8) 71 = tailS ∪ mid zag id kinkH (Icc (-7) 70) ∪ tailE := by
  refine ribbon_eq_union (d := 64) (by norm_num) (by norm_num) (by norm_num) (fun w hw => ?_)
    (fun w _ => ⟨rfl, rfl⟩) (fun w hw => ?_)
  · have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    refine ⟨by rw [kinkX, hz], by rw [kinkY, hz], ?_⟩
    rw [kinkH_of_le (by linarith [hw.2]), hz, hill_of_le_neg (by linarith [hw.2]), add_zero]
  · have hz : zag w = -(w - 64) := by
      rw [zag_of_abs_sub_le (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
      ring
    refine ⟨by rw [kinkX, hz, cylX_sub], by rw [kinkY, hz, cylY_sub], ?_⟩
    rw [kinkH_of_ge (by linarith [hw.1]), hz, hill_of_ge (by linarith [hw.1]), sub_zero, neg_neg]

/-- The arc of the `A`-smoothing is the union of the two tails and of its middle piece. -/
theorem ribbon_out :
    ribbon outX outY (fun w => outH w + 1) (-8) 7 =
      tailS ∪ mid (fun w => -smoothAbs w) id (fun w => outH w + 1) (Icc (-7) 6) ∪ tailE := by
  refine ribbon_eq_union (d := 0) (by norm_num) (by norm_num) (by norm_num) (fun w hw => ?_)
    (fun w _ => ⟨rfl, rfl⟩) (fun w hw => ?_)
  · have hz : -smoothAbs w = w := by
      rw [smoothAbs_of_le_neg (by linarith [hw.2]), neg_neg]
    refine ⟨by rw [outX, hz], by rw [outY, hz], ?_⟩
    rw [outH, smoothAbs_of_le_neg (by linarith [hw.2])]
    ring
  · have hz : smoothAbs w = w := smoothAbs_of_ge (by linarith [hw.1])
    rw [sub_zero]
    refine ⟨by rw [outX, hz], by rw [outY, hz], ?_⟩
    rw [outH, hz]
    ring

/-- The arc of the `B`-smoothing is the union of the two tails and of its middle piece. -/
theorem ribbon_turn :
    ribbon turnX turnY turnH (-8) 71 = tailS ∪ mid zag turnB turnH (Icc (-7) 70) ∪ tailE := by
  refine ribbon_eq_union (d := 64) (by norm_num) (by norm_num) (by norm_num) (fun w hw => ?_)
    (fun w _ => ⟨rfl, rfl⟩) (fun w hw => ?_)
  · have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    have hb : turnB w = w := by
      rw [turnB_eq_of_le (by linarith [hw.2]), smoothAbs_of_le_neg (by linarith [hw.2]), neg_neg]
    refine ⟨by rw [turnX, hz, hb], by rw [turnY, hz, hb], by rw [turnH, hz]⟩
  · have hz : zag w = -(w - 64) := by
      rw [zag_of_abs_sub_le (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
      ring
    have hb : turnB w = w - 64 - 64 := by
      rw [turnB_eq_of_ge (by linarith [hw.1]), smoothAbs_of_ge (by linarith [hw.1])]
    refine ⟨by rw [turnX, hz, hb, cylX_sub], by rw [turnY, hz, hb, cylY_sub],
      by rw [turnH, hz, neg_neg]⟩

/-! ### The tails do not meet the coordinate ball -/

/-- In the coordinate ball the second coordinate is smaller, in absolute value, than on the
tails. -/
theorem abs_cylY_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    |cylY (p 0 - p 1) (p 0 + p 1)| < exp (π / 32 * 6) * sin (π / 32 * 6) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hπ := pi_pos
  have hκ : 0 < π / 32 := by positivity
  have hb : |p 0 + p 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb0 : 0 ≤ |p 0 + p 1| := abs_nonneg _
  have hsin6 : 0 < sin (π / 32 * 6) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have habs : |π / 32 * (p 0 + p 1)| = π / 32 * |p 0 + p 1| := by
    rw [abs_mul, abs_of_pos hκ]
  have hle : π / 32 * |p 0 + p 1| ≤ π / 32 * 6 := mul_le_mul_of_nonneg_left hb hκ.le
  rw [cylY, abs_mul, abs_of_pos (exp_pos _),
    abs_sin_eq_sin_abs_of_abs_le_pi (by rw [habs]; linarith), habs]
  rcases hb0.eq_or_lt with hz | hz
  · rw [← hz, mul_zero, sin_zero, mul_zero]
    exact mul_pos (exp_pos _) hsin6
  · have ha : -(π / 32 * (p 0 - p 1)) < π / 32 * 6 := by
      have : -(p 0 - p 1) < 6 := by
        rcases abs_cases (p 0 + p 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
      have := mul_lt_mul_of_pos_left this hκ
      linarith
    have hs : sin (π / 32 * |p 0 + p 1|) ≤ sin (π / 32 * 6) :=
      sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) hle
    have hs0 : 0 ≤ sin (π / 32 * |p 0 + p 1|) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    calc exp (-(π / 32 * (p 0 - p 1))) * sin (π / 32 * |p 0 + p 1|)
        ≤ exp (-(π / 32 * (p 0 - p 1))) * sin (π / 32 * 6) :=
          mul_le_mul_of_nonneg_left hs (exp_pos _).le
      _ < exp (π / 32 * 6) * sin (π / 32 * 6) :=
          mul_lt_mul_of_pos_right (exp_lt_exp.2 ha) hsin6

/-- On the tails the second coordinate is large. -/
theorem le_cylY {c : ℝ} (h6 : 6 ≤ c) (h8 : c ≤ 8) :
    exp (π / 32 * 6) * sin (π / 32 * 6) ≤ cylY (-c) c := by
  have hπ := pi_pos
  have hκ : 0 < π / 32 := by positivity
  have hle : π / 32 * 6 ≤ π / 32 * c := mul_le_mul_of_nonneg_left h6 hκ.le
  have hle8 : π / 32 * c ≤ π / 32 * 8 := mul_le_mul_of_nonneg_left h8 hκ.le
  have e : -(π / 32 * -c) = π / 32 * c := by ring
  rw [cylY, e]
  exact mul_le_mul (exp_le_exp.2 hle)
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hle)
    (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) (exp_pos _).le

/-- The first tail does not meet the coordinate ball. -/
theorem tailS_disjoint : Disjoint tailS (kinkBall '' standardBall) := by
  rw [disjoint_left]
  rintro _ ⟨w, hw, -, h1, -⟩ ⟨p, hp, rfl⟩
  have h := abs_cylY_lt hp
  have e : (kinkBall p).1.val 1 = cylY (p 0 - p 1) (p 0 + p 1) := cyl_val_one _ _
  have e' : cylY w w = -cylY (-(-w)) (-w) := by rw [cylY_neg, neg_neg, neg_neg]
  rw [← e, h1, e', abs_neg] at h
  have h' := le_cylY (c := -w) (by linarith [hw.2]) (by linarith [hw.1])
  linarith [le_abs_self (cylY (-(-w)) (-w))]

/-- The last tail does not meet the coordinate ball. -/
theorem tailE_disjoint : Disjoint tailE (kinkBall '' standardBall) := by
  rw [disjoint_left]
  rintro _ ⟨c, hc, -, h1, -⟩ ⟨p, hp, rfl⟩
  have h := abs_cylY_lt hp
  have e : (kinkBall p).1.val 1 = cylY (p 0 - p 1) (p 0 + p 1) := cyl_val_one _ _
  rw [← e, h1] at h
  have h' := le_cylY (c := c) hc.1 (by linarith [hc.2])
  linarith [le_abs_self (cylY (-c) c)]

/-! ### Points of the coordinate ball -/

/-- The points of the coordinate ball on a middle piece. -/
theorem kinkBall_mem_mid {α β η : ℝ → ℝ} {W : Set ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    kinkBall p ∈ mid α β η W ↔ ∃ w ∈ W, p 0 - p 1 = α w ∧
      (∃ k : ℤ, β w = p 0 + p 1 + 64 * k) ∧ |p 2 + (p 1 - p 0) - η w| ≤ 1 / 4 := by
  refine exists_congr fun w => and_congr_right fun _ => ?_
  change cyl (p 0 - p 1) (p 0 + p 1) = cyl (α w) (β w) ∧
    |p 2 + (p 1 - p 0) - η w| ≤ 1 / 4 ↔ _
  rw [cyl_eq_iff, and_assoc]

/-- A point over the point with cylinder coordinates `(a, b)` lies in the image of the standard
ball when `a + b` and `b - a` are at most `6` in absolute value and its height differs from
`-a` by at most `3`. -/
theorem mem_image_kinkBall {x : EuclideanHalfSpace 2 × ℝ} {a b : ℝ} (hu : |a + b| ≤ 6)
    (hv : |b - a| ≤ 6) (hz : |x.2 + a| ≤ 3) (h : x.1 = cyl a b) :
    x ∈ kinkBall '' standardBall := by
  refine ⟨!₂[(a + b) / 2, (b - a) / 2, x.2 + a], ?_, ?_⟩
  · intro k
    fin_cases k
    · change |(a + b) / 2| ≤ 3
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · change |(b - a) / 2| ≤ 3
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · exact hz
  · refine Prod.ext ?_ ?_
    · change cyl ((a + b) / 2 - (b - a) / 2) ((a + b) / 2 + (b - a) / 2) = x.1
      rw [h]
      congr 1 <;> ring
    · change x.2 + a + ((b - a) / 2 - (a + b) / 2) = x.2
      ring

/-- An integer `k` with `64 k` between `-63` and `63` is zero. -/
theorem int_eq_zero_of_abs_lt {k : ℤ} (h1 : (-64 : ℝ) < 64 * k) (h2 : (64 : ℝ) * k < 64) :
    k = 0 := by
  have h3 : (-1 : ℝ) < k := by linarith
  have h4 : (k : ℝ) < 1 := by linarith
  have h5 : -1 < k := by exact_mod_cast h3
  have h6 : k < 1 := by exact_mod_cast h4
  omega

/-! ### The pictures in the coordinate ball -/

section Pictures

variable {p : EuclideanSpace ℝ (Fin 3)}

/-- In the coordinate ball the kink is the standard crossing: the ribbon over the first
coordinate axis at the height of the hill, and the ribbon over the second coordinate axis at the
depth of the hill. -/
theorem kinkBall_mem_kink (hp : p ∈ standardBall) :
    kinkBall p ∈ ribbon kinkX kinkY kinkH (-8) 71 ↔
      (p 1 = 0 ∧ |p 2 - hill (p 0)| ≤ 1 / 4) ∨ (p 0 = 0 ∧ |p 2 + hill (p 1)| ≤ 1 / 4) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [ribbon_kink]
  constructor
  · rintro ((h | h) | h)
    · exact absurd (mem_image_of_mem kinkBall hp) (disjoint_left.1 tailS_disjoint h)
    · obtain ⟨w, hw, ha, ⟨k, hk⟩, hh⟩ := kinkBall_mem_mid.1 h
      simp only [id] at hk
      have hk' : k = 0 ∨ k = 1 := by
        have h3 : (-1 : ℝ) < k := by linarith [hw.1]
        have h4 : (k : ℝ) < 2 := by linarith [hw.2]
        have h5 : -1 < k := by exact_mod_cast h3
        have h6 : k < 2 := by exact_mod_cast h4
        omega
      rcases hk' with rfl | rfl
      · left
        simp only [Int.cast_zero, mul_zero, add_zero] at hk
        have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [hz] at ha
        have hp1 : p 1 = 0 := by linarith
        have hw0 : w = p 0 := by linarith
        refine ⟨hp1, ?_⟩
        have e : p 2 + (p 1 - p 0) - kinkH w = p 2 - hill (p 0) := by
          rw [kinkH_of_le (by linarith), hz, hw0, hp1]
          ring
        rwa [e] at hh
      · right
        simp only [Int.cast_one, mul_one] at hk
        have hz : zag w = 64 - w := zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [hz] at ha
        have hp0 : p 0 = 0 := by linarith
        have hw0 : w = p 1 + 64 := by linarith
        refine ⟨hp0, ?_⟩
        have e : p 2 + (p 1 - p 0) - kinkH w = p 2 + hill (p 1) := by
          rw [kinkH_of_ge (by linarith), hz, hw0, hp0, add_sub_cancel_right]
          ring
        rwa [e] at hh
    · exact absurd (mem_image_of_mem kinkBall hp) (disjoint_left.1 tailE_disjoint h)
  · rintro (⟨hp1, hh⟩ | ⟨hp0, hh⟩)
    · left; right
      have hz : zag (p 0) = p 0 := zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
      refine kinkBall_mem_mid.2 ⟨p 0, ⟨by linarith, by linarith⟩, by rw [hz, hp1, sub_zero],
        ⟨0, by simp [hp1]⟩, ?_⟩
      have e : p 2 + (p 1 - p 0) - kinkH (p 0) = p 2 - hill (p 0) := by
        rw [kinkH_of_le (by linarith), hz, hp1]
        ring
      rwa [e]
    · left; right
      have hz : zag (p 1 + 64) = -p 1 := by
        rw [zag_add, zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      refine kinkBall_mem_mid.2 ⟨p 1 + 64, ⟨by linarith, by linarith⟩,
        by rw [hz, hp0, zero_sub], ⟨1, by simp [hp0]⟩, ?_⟩
      have e : p 2 + (p 1 - p 0) - kinkH (p 1 + 64) = p 2 + hill (p 1) := by
        rw [kinkH_of_ge (by linarith), hz, hp0, add_sub_cancel_right]
        ring
      rwa [e]

/-- In the coordinate ball the arc of the `A`-smoothing is the flat ribbon over the arc
`v - u = smoothAbs (u + v)`. -/
theorem kinkBall_mem_out (hp : p ∈ standardBall) :
    kinkBall p ∈ ribbon outX outY (fun w => outH w + 1) (-8) 7 ↔
      |p 2| ≤ 1 / 4 ∧ p 1 - p 0 = smoothAbs (p 0 + p 1) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [ribbon_out]
  constructor
  · rintro ((h | h) | h)
    · exact absurd (mem_image_of_mem kinkBall hp) (disjoint_left.1 tailS_disjoint h)
    · obtain ⟨w, hw, ha, ⟨k, hk⟩, hh⟩ := kinkBall_mem_mid.1 h
      simp only [id] at hk
      obtain rfl : k = 0 := int_eq_zero_of_abs_lt (by linarith [hw.1]) (by linarith [hw.2])
      simp only [Int.cast_zero, mul_zero, add_zero] at hk
      rw [hk] at ha hh
      refine ⟨?_, by linarith⟩
      have e : p 2 + (p 1 - p 0) - (outH (p 0 + p 1) + 1) = p 2 := by
        rw [outH]
        linarith
      rwa [e] at hh
    · exact absurd (mem_image_of_mem kinkBall hp) (disjoint_left.1 tailE_disjoint h)
  · rintro ⟨hh, ha⟩
    left; right
    refine kinkBall_mem_mid.2 ⟨p 0 + p 1, ⟨by linarith, by linarith⟩, by linarith,
      ⟨0, by simp⟩, ?_⟩
    have e : p 2 + (p 1 - p 0) - (outH (p 0 + p 1) + 1) = p 2 := by
      rw [outH]
      linarith
    rwa [e]

/-- The loop of the `A`-smoothing: the ribbon over the closed curve with cylinder coordinates
`(smoothAbs (zag b), b)`, at the height `-smoothAbs (zag b)`. -/
def loopSet : Set (EuclideanHalfSpace 2 × ℝ) :=
  mid (fun b => smoothAbs (zag b)) id (fun b => -smoothAbs (zag b)) univ

/-- In the coordinate ball the loop of the `A`-smoothing is the flat ribbon over the arc
`v - u = -smoothAbs (u + v)`. -/
theorem kinkBall_mem_loop (hp : p ∈ standardBall) :
    kinkBall p ∈ loopSet ↔ |p 2| ≤ 1 / 4 ∧ p 1 - p 0 = -smoothAbs (p 0 + p 1) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hz : zag (p 0 + p 1) = p 0 + p 1 := zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [loopSet]
  constructor
  · intro h
    obtain ⟨w, -, ha, ⟨k, hk⟩, hh⟩ := kinkBall_mem_mid.1 h
    simp only [id] at hk
    rw [hk, smoothAbs_zag_add_int, hz] at ha hh
    refine ⟨?_, by linarith⟩
    have e : p 2 + (p 1 - p 0) - -smoothAbs (p 0 + p 1) = p 2 := by linarith
    rwa [e] at hh
  · rintro ⟨hh, ha⟩
    refine kinkBall_mem_mid.2 ⟨p 0 + p 1, mem_univ _, by rw [hz]; linarith, ⟨0, by simp⟩, ?_⟩
    have e : p 2 + (p 1 - p 0) - -smoothAbs (zag (p 0 + p 1)) = p 2 := by
      rw [hz]
      linarith
    rwa [e]

/-- In the coordinate ball the arc of the `B`-smoothing is the union of the flat ribbons over
the arcs `u + v = smoothAbs (v - u)` and `u + v = -smoothAbs (v - u)`. -/
theorem kinkBall_mem_turn (hp : p ∈ standardBall) :
    kinkBall p ∈ ribbon turnX turnY turnH (-8) 71 ↔
      |p 2| ≤ 1 / 4 ∧ (p 0 + p 1 = smoothAbs (p 1 - p 0) ∨ p 0 + p 1 = -smoothAbs (p 1 - p 0)) := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hs1 := one_le_smoothAbs (p 1 - p 0)
  have hs2 := smoothAbs_le (p 1 - p 0)
  have hab : |p 1 - p 0| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
  have hneg : smoothAbs (p 0 - p 1) = smoothAbs (p 1 - p 0) := by
    rw [← smoothAbs_neg, neg_sub]
  rw [ribbon_turn]
  constructor
  · rintro ((h | h) | h)
    · exact absurd (mem_image_of_mem kinkBall hp) (disjoint_left.1 tailS_disjoint h)
    · obtain ⟨w, hw, ha, ⟨k, hk⟩, hh⟩ := kinkBall_mem_mid.1 h
      have e : p 2 + (p 1 - p 0) - turnH w = p 2 := by
        rw [turnH, ← ha]
        ring
      rw [e] at hh
      refine ⟨hh, ?_⟩
      rcases le_or_gt w (64 / 3) with hw1 | hw1
      · right
        have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith [hw.1], hw1⟩)
        rw [hz] at ha
        rw [turnB_eq_of_le (by linarith), ← ha, hneg] at hk
        obtain rfl : k = 0 := int_eq_zero_of_abs_lt (by linarith) (by linarith)
        simp only [Int.cast_zero, mul_zero, add_zero] at hk
        exact hk.symm
      · rcases lt_or_ge w (128 / 3) with hw2 | hw2
        · exfalso
          have hbig : 64 / 3 ≤ |zag w| := by
            rcases le_or_gt w 32 with hw3 | hw3
            · exact le_abs_zag (by rw [abs_of_pos (by linarith)]; linarith)
                (by rw [abs_of_pos (by linarith)]; exact hw3)
            · rw [← zag_sub]
              exact le_abs_zag (by rw [abs_of_pos (by linarith)]; linarith)
                (by rw [abs_of_pos (by linarith)]; linarith)
          rw [← ha] at hbig
          rcases abs_cases (p 0 - p 1) with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at hbig <;> linarith
        · left
          have hz : zag w = 64 - w :=
            zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith [hw.2]⟩)
          rw [hz] at ha
          have hw0 : w - 64 = p 1 - p 0 := by linarith
          rw [turnB_eq_of_ge (by linarith), hw0] at hk
          have hk' : k = -1 := by
            have h3 : (-2 : ℝ) < k := by linarith
            have h4 : (k : ℝ) < 0 := by linarith
            have h5 : -2 < k := by exact_mod_cast h3
            have h6 : k < 0 := by exact_mod_cast h4
            omega
          rw [hk'] at hk
          push_cast at hk
          linarith
    · exact absurd (mem_image_of_mem kinkBall hp) (disjoint_left.1 tailE_disjoint h)
  · rintro ⟨hh, ha | ha⟩
    · left; right
      have hz : zag (64 + (p 1 - p 0)) = p 0 - p 1 := by
        rw [zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
      refine kinkBall_mem_mid.2 ⟨64 + (p 1 - p 0), ⟨by linarith, by linarith⟩, hz.symm,
        ⟨-1, ?_⟩, ?_⟩
      · rw [turnB_eq_of_ge (by linarith), add_sub_cancel_left, ← ha]
        push_cast
        ring
      · have e : p 2 + (p 1 - p 0) - turnH (64 + (p 1 - p 0)) = p 2 := by
          rw [turnH, hz]
          ring
        rwa [e]
    · left; right
      have hz : zag (p 0 - p 1) = p 0 - p 1 :=
        zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
      refine kinkBall_mem_mid.2 ⟨p 0 - p 1, ⟨by linarith, by linarith⟩, hz.symm, ⟨0, ?_⟩, ?_⟩
      · rw [turnB_eq_of_le (by linarith), hneg, ← ha]
        simp
      · have e : p 2 + (p 1 - p 0) - turnH (p 0 - p 1) = p 2 := by
          rw [turnH, hz]
          ring
        rwa [e]

end Pictures

/-! ### Outside the coordinate ball -/

section Outside

variable {x : EuclideanHalfSpace 2 × ℝ}

/-- A point of the kink lies in the coordinate ball, or on both smoothings. -/
theorem kink_subset (hx : x ∈ ribbon kinkX kinkY kinkH (-8) 71) :
    x ∈ kinkBall '' standardBall ∨
      (x ∈ ribbon outX outY (fun w => outH w + 1) (-8) 7 ∪ loopSet ∧
        x ∈ ribbon turnX turnY turnH (-8) 71) := by
  rw [ribbon_kink] at hx
  rw [ribbon_out, ribbon_turn]
  rcases hx with (h | ⟨w, hw, h1, h2⟩) | h
  · exact Or.inr ⟨Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl h)⟩
  · simp only [id] at h1
    rcases le_or_gt w (-3) with hw1 | hw1
    · right
      have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith [hw.1], by linarith⟩)
      have hs : smoothAbs w = -w := smoothAbs_of_le_neg (by linarith)
      have hH : kinkH w = -w := by
        rw [kinkH_of_le (by linarith), hz, hill_of_le_neg (by linarith), add_zero]
      rw [hz] at h1
      rw [hH] at h2
      refine ⟨Or.inl (Or.inl (Or.inr ⟨w, ⟨hw.1, by linarith⟩, ?_, ?_⟩)),
        Or.inl (Or.inr ⟨w, hw, ?_, ?_⟩)⟩
      · show x.1 = cyl (-smoothAbs w) w
        rw [hs, neg_neg]
        exact h1
      · show |x.2 - (outH w + 1)| ≤ 1 / 4
        have e : outH w + 1 = -w := by
          rw [outH, hs]
          ring
        rw [e]
        exact h2
      · show x.1 = cyl (zag w) (turnB w)
        rw [hz, turnB_eq_of_le (by linarith), hs, neg_neg]
        exact h1
      · show |x.2 - turnH w| ≤ 1 / 4
        rw [turnH, hz]
        exact h2
    · rcases lt_or_ge w 3 with hw2 | hw2
      · left
        have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [hz] at h1
        have hH : kinkH w = -w + hill w := by rw [kinkH_of_le (by linarith), hz]
        rw [hH] at h2
        have h2' := abs_le.1 h2
        have hh0 := hill_nonneg w
        have hh1 := hill_le_one w
        exact mem_image_kinkBall (a := w) (b := w) (abs_le.2 ⟨by linarith, by linarith⟩)
          (by simp) (abs_le.2 ⟨by linarith, by linarith⟩) h1
      · rcases le_or_gt w 61 with hw3 | hw3
        · right
          have hz3 : 3 ≤ zag w := three_le_zag hw2 hw3
          have hH : kinkH w = -zag w := by
            rw [kinkH, hill_of_ge (by linarith), hill_of_le_neg (by linarith)]
            ring
          rw [hH] at h2
          refine ⟨Or.inr ⟨w, mem_univ _, ?_, ?_⟩,
            Or.inl (Or.inr ⟨64 - w, ⟨by linarith, by linarith⟩, ?_, ?_⟩)⟩
          · show x.1 = cyl (smoothAbs (zag w)) w
            rw [smoothAbs_of_ge (by linarith)]
            exact h1
          · show |x.2 - -smoothAbs (zag w)| ≤ 1 / 4
            rw [smoothAbs_of_ge (by linarith)]
            exact h2
          · show x.1 = cyl (zag (64 - w)) (turnB (64 - w))
            rw [zag_sub, turnB_eq_of_le (by linarith), smoothAbs_of_ge (by linarith)]
            have e : -(64 - w) = w - 64 := by ring
            rw [e, cyl_sub]
            exact h1
          · show |x.2 - turnH (64 - w)| ≤ 1 / 4
            rw [turnH, zag_sub]
            exact h2
        · rcases lt_or_ge w 67 with hw4 | hw4
          · left
            have hz : zag w = 64 - w :=
              zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)
            have hH : kinkH w = -(64 - w) - hill (w - 64) := by
              rw [kinkH_of_ge (by linarith), hz]
            rw [hH] at h2
            have h2' := abs_le.1 h2
            have hh0 := hill_nonneg (w - 64)
            have hh1 := hill_le_one (w - 64)
            have h1' : x.1 = cyl (64 - w) (w - 64) := by
              rw [cyl_sub, ← hz]
              exact h1
            exact mem_image_kinkBall (a := 64 - w) (b := w - 64) (by simp)
              (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) h1'
          · right
            have hz : zag w = 64 - w :=
              zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith [hw.2]⟩)
            have hH : kinkH w = w - 64 := by
              rw [kinkH_of_ge (by linarith), hz, hill_of_ge (by linarith)]
              ring
            rw [hH] at h2
            rw [hz] at h1
            have hs : smoothAbs (w - 64) = w - 64 := smoothAbs_of_ge (by linarith)
            refine ⟨Or.inl (Or.inl (Or.inr ⟨w - 64, ⟨by linarith, by linarith [hw.2]⟩, ?_, ?_⟩)),
              Or.inl (Or.inr ⟨w, hw, ?_, ?_⟩)⟩
            · show x.1 = cyl (-smoothAbs (w - 64)) (w - 64)
              have e : -(w - 64) = 64 - w := by ring
              rw [hs, e, cyl_sub]
              exact h1
            · show |x.2 - (outH (w - 64) + 1)| ≤ 1 / 4
              have e : outH (w - 64) + 1 = w - 64 := by
                rw [outH, hs]
                ring
              rw [e]
              exact h2
            · show x.1 = cyl (zag w) (turnB w)
              rw [hz, turnB_eq_of_ge (by linarith), hs, cyl_sub, cyl_sub]
              exact h1
            · show |x.2 - turnH w| ≤ 1 / 4
              have e : -(64 - w) = w - 64 := by ring
              rw [turnH, hz, e]
              exact h2
  · exact Or.inr ⟨Or.inl (Or.inr h), Or.inr h⟩

/-- A point of the arc of the `A`-smoothing lies in the coordinate ball, or on the kink. -/
theorem out_subset (hx : x ∈ ribbon outX outY (fun w => outH w + 1) (-8) 7) :
    x ∈ kinkBall '' standardBall ∨ x ∈ ribbon kinkX kinkY kinkH (-8) 71 := by
  rw [ribbon_out] at hx
  rw [ribbon_kink]
  rcases hx with (h | ⟨w, hw, h1, h2⟩) | h
  · exact Or.inr (Or.inl (Or.inl h))
  · simp only [id] at h1
    have hH : outH w + 1 = smoothAbs w := by
      rw [outH]
      ring
    change |x.2 - (outH w + 1)| ≤ 1 / 4 at h2
    rw [hH] at h2
    rcases le_or_gt w (-3) with hw1 | hw1
    · right
      have hs : smoothAbs w = -w := smoothAbs_of_le_neg (by linarith)
      have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith [hw.1], by linarith⟩)
      rw [hs] at h2
      rw [hs, neg_neg] at h1
      refine Or.inl (Or.inr ⟨w, ⟨hw.1, by linarith⟩, ?_, ?_⟩)
      · show x.1 = cyl (zag w) w
        rw [hz]
        exact h1
      · rw [kinkH_of_le (by linarith), hz, hill_of_le_neg (by linarith), add_zero]
        exact h2
    · rcases lt_or_ge w 3 with hw2 | hw2
      · left
        have hs3 := smoothAbs_le_three (abs_le.2 ⟨by linarith, by linarith⟩ : |w| ≤ 3)
        have hs1 := one_le_smoothAbs w
        have hsw := abs_le.1 (abs_le_smoothAbs w)
        have h2' := abs_le.1 h2
        exact mem_image_kinkBall (a := -smoothAbs w) (b := w)
          (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩) h1
      · right
        have hs : smoothAbs w = w := smoothAbs_of_ge (by linarith)
        rw [hs] at h1 h2
        have hz : zag (w + 64) = -w := by
          rw [zag_add, zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith [hw.2]⟩)]
        refine Or.inl (Or.inr ⟨w + 64, ⟨by linarith, by linarith [hw.2]⟩, ?_, ?_⟩)
        · show x.1 = cyl (zag (w + 64)) (w + 64)
          rw [hz, cyl_add]
          exact h1
        · rw [kinkH_of_ge (by linarith), hz, add_sub_cancel_right, hill_of_ge (by linarith),
            sub_zero, neg_neg]
          exact h2
  · exact Or.inr (Or.inr h)

/-- A point of the loop of the `A`-smoothing lies in the coordinate ball, or on the kink. -/
theorem loop_subset (hx : x ∈ loopSet) :
    x ∈ kinkBall '' standardBall ∨ x ∈ ribbon kinkX kinkY kinkH (-8) 71 := by
  obtain ⟨b, -, h1, h2⟩ := hx
  simp only [id] at h1
  obtain ⟨b', k, rfl, hb'⟩ : ∃ (b' : ℝ) (k : ℤ), b = b' + 64 * k ∧ b' ∈ Ico (-3 : ℝ) 61 := by
    refine ⟨b - 64 * ⌊(b + 3) / 64⌋, ⌊(b + 3) / 64⌋, by ring, ?_, ?_⟩
    · have := Int.floor_le ((b + 3) / 64)
      linarith
    · have := Int.lt_floor_add_one ((b + 3) / 64)
      linarith
  change |x.2 - -smoothAbs (zag (b' + 64 * k))| ≤ 1 / 4 at h2
  rw [smoothAbs_zag_add_int, cyl_add_int] at h1
  rw [smoothAbs_zag_add_int] at h2
  rw [ribbon_kink]
  rcases lt_or_ge b' 3 with hb3 | hb3
  · left
    have hz : zag b' = b' := zag_of_abs_le (abs_le.2 ⟨by linarith [hb'.1], by linarith⟩)
    rw [hz] at h1 h2
    have hs3 := smoothAbs_le_three (abs_le.2 ⟨by linarith [hb'.1], by linarith⟩ : |b'| ≤ 3)
    have hs1 := one_le_smoothAbs b'
    have hsw := abs_le.1 (abs_le_smoothAbs b')
    have h2' := abs_le.1 h2
    exact mem_image_kinkBall (a := smoothAbs b') (b := b')
      (abs_le.2 ⟨by linarith, by linarith [hb'.1]⟩) (abs_le.2 ⟨by linarith [hb'.1], by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) h1
  · right
    have hz3 : 3 ≤ zag b' := three_le_zag hb3 hb'.2.le
    rw [smoothAbs_of_ge (by linarith)] at h1 h2
    refine Or.inl (Or.inr ⟨b', ⟨by linarith, by linarith [hb'.2]⟩, h1, ?_⟩)
    rw [kinkH, hill_of_ge (by linarith), hill_of_le_neg (by linarith [hb'.2]), add_zero, sub_zero]
    exact h2

/-- A point of the arc of the `B`-smoothing lies in the coordinate ball, or on the kink. -/
theorem turn_subset (hx : x ∈ ribbon turnX turnY turnH (-8) 71) :
    x ∈ kinkBall '' standardBall ∨ x ∈ ribbon kinkX kinkY kinkH (-8) 71 := by
  rw [ribbon_turn] at hx
  rw [ribbon_kink]
  rcases hx with (h | ⟨w, hw, h1, h2⟩) | h
  · exact Or.inr (Or.inl (Or.inl h))
  · rw [turnH] at h2
    rcases le_or_gt w (-3) with hw1 | hw1
    · right
      have hb : turnB w = w := by
        rw [turnB_eq_of_le (by linarith), smoothAbs_of_le_neg (by linarith), neg_neg]
      rw [hb] at h1
      refine Or.inl (Or.inr ⟨w, hw, h1, ?_⟩)
      rw [kinkH_of_le (by linarith), hill_of_le_neg (by linarith), add_zero]
      exact h2
    · rcases lt_or_ge w 3 with hw2 | hw2
      · left
        have hz : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [hz, turnB_eq_of_le (by linarith)] at h1
        rw [hz] at h2
        have hs3 := smoothAbs_le_three (abs_le.2 ⟨by linarith, by linarith⟩ : |w| ≤ 3)
        have hs1 := one_le_smoothAbs w
        have hsw := abs_le.1 (abs_le_smoothAbs w)
        have h2' := abs_le.1 h2
        exact mem_image_kinkBall (a := w) (b := -smoothAbs w)
          (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩) h1
      · rcases le_or_gt w 61 with hw3 | hw3
        · right
          have hb : turnB w = -w := by
            rw [turnB_eq_of_le (by linarith), smoothAbs_of_ge (by linarith)]
          rw [hb] at h1
          refine Or.inl (Or.inr ⟨64 - w, ⟨by linarith, by linarith⟩, ?_, ?_⟩)
          · show x.1 = cyl (zag (64 - w)) (64 - w)
            have e : 64 - w = -w + 64 := by ring
            rw [zag_sub, e, cyl_add]
            exact h1
          · rw [kinkH, zag_sub, hill_of_ge (by linarith), hill_of_le_neg (by linarith), add_zero,
              sub_zero]
            exact h2
        · rcases lt_or_ge w 67 with hw4 | hw4
          · left
            have hz : zag w = 64 - w :=
              zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)
            rw [hz, turnB_eq_of_ge (by linarith), cyl_sub] at h1
            rw [hz] at h2
            have hs3 := smoothAbs_le_three
              (abs_le.2 ⟨by linarith, by linarith⟩ : |w - 64| ≤ 3)
            have hs1 := one_le_smoothAbs (w - 64)
            have hsw := abs_le.1 (abs_le_smoothAbs (w - 64))
            have h2' := abs_le.1 h2
            exact mem_image_kinkBall (a := 64 - w) (b := smoothAbs (w - 64))
              (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
              (abs_le.2 ⟨by linarith, by linarith⟩) h1
          · right
            have hb : turnB w = w - 64 - 64 := by
              rw [turnB_eq_of_ge (by linarith), smoothAbs_of_ge (by linarith)]
            rw [hb, cyl_sub, cyl_sub] at h1
            refine Or.inl (Or.inr ⟨w, hw, h1, ?_⟩)
            rw [kinkH_of_ge (by linarith), hill_of_ge (by linarith), sub_zero]
            exact h2
  · exact Or.inr (Or.inr h)

end Outside

end Skein.BoundaryKink
