import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Straighten

/-!
# The loop of the straightened finger

The straightened finger moves among two points at rest along a loop. We deform this loop, clear of
the two points, to the loop along four circles: the parameter is first replaced by a step between
`-1/2` and `1/2`, the loop then moves linearly onto circles about the two points, and finally the
angles on the circles move linearly, one circle at a time.

## Main results

* `Canon.YGraphModel.exists_family_circleLoop`: the deformation.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon.YGraphModel

/-- Off the two outer positions. -/
def IsApart (v : ℝ × ℝ) : Prop := v ≠ (1, 0) ∧ v ≠ (3, 0)

/-- The loop of the middle point after straightening, the time given. -/
def fingerLoop (t : ℝ) : ℝ × ℝ := loopPoint (7 / 3 - 5 * t) (standardFinger (7 / 3 - 5 * t))

/-! ### Straight segments clear of the two positions -/

theorem isApart_of_snd_ne_zero {v : ℝ × ℝ} (h : v.2 ≠ 0) : IsApart v :=
  ⟨fun e => h (by rw [e]), fun e => h (by rw [e])⟩

theorem isApart_of_fst_mem {v : ℝ × ℝ} (h : v.1 < 1 ∨ (1 < v.1 ∧ v.1 < 3) ∨ 3 < v.1) :
    IsApart v := by
  constructor <;> intro e <;> rw [e] at h <;> norm_num at h

theorem isApart_segment_fst {v w : ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (v.1 < 1 ∧ w.1 < 1) ∨ (v.1 ∈ Ioo (1 : ℝ) 3 ∧ w.1 ∈ Ioo (1 : ℝ) 3) ∨
      (3 < v.1 ∧ 3 < w.1)) :
    IsApart ((1 - s) • v + s • w) := by
  obtain ⟨hs₀, hs₁⟩ := hs
  refine isApart_of_fst_mem ?_
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  rcases h with ⟨a, b⟩ | ⟨⟨a, a'⟩, b, b'⟩ | ⟨a, b⟩
  · left; rcases eq_or_lt_of_le hs₀ with rfl | hp <;> nlinarith
  · refine .inr (.inl ⟨?_, ?_⟩) <;> rcases eq_or_lt_of_le hs₀ with rfl | hp <;> nlinarith
  · refine .inr (.inr ?_); rcases eq_or_lt_of_le hs₀ with rfl | hp <;> nlinarith

theorem isApart_segment_snd {v w : ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : IsApart w)
    (h : (0 < v.2 ∧ 0 ≤ w.2) ∨ (v.2 < 0 ∧ w.2 ≤ 0)) :
    IsApart ((1 - s) • v + s • w) := by
  obtain ⟨hs₀, hs₁⟩ := hs
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁
  · simpa using hw
  refine isApart_of_snd_ne_zero ?_
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ne_of_gt (by nlinarith)
  · exact ne_of_lt (by nlinarith)

/-! ### The points of the loop -/

theorem flatten_of_le {X : ℝ} (h : X ≤ 3 / 2) : flatten X = 1 :=
  flatten_eq_one (by rw [abs_of_neg (by linarith)]; linarith)

theorem flatten_of_ge {X : ℝ} (h : 5 / 2 ≤ X) : flatten X = 1 :=
  flatten_eq_one (by rw [abs_of_pos (by linarith)]; linarith)

theorem abs_lt_of_bump_ne {Y : ℝ} (h : bump (2 * Y) ≠ 0) : |Y| < 3 / 4 := by
  by_contra hY
  exact h (bump_eq_zero (by rw [abs_mul, abs_of_nonneg zero_le_two]; linarith [not_lt.1 hY]))

theorem lt_abs_of_height_lt {c Y : ℝ} (h : loopHeight c Y < c + 16 / 3) : 1 / 2 < |Y| := by
  by_contra hY
  rw [loopHeight, bump_eq_one (b := 2 * Y) (by
    rw [abs_mul, abs_of_nonneg zero_le_two]; linarith [not_lt.1 hY])] at h
  linarith

/-- The loop's point is an outer position for two kinds of parameters only. -/
theorem isApart_loopPoint {z Y : ℝ} (h₁ : z = 0 → |Y| ≤ 1 ∨ 3 / 2 ≤ |Y|)
    (h₂ : z = -3 → Y ≠ 0) : IsApart (loopPoint z Y) := by
  suffices ∀ X, (X = 1 ∨ X = 3) → loopPoint z Y ≠ (X, 0) from
    ⟨this 1 (.inl rfl), this 3 (.inr rfl)⟩
  intro X hX e
  simp only [loopPoint, Prod.mk.injEq] at e
  obtain ⟨e₁, e₂⟩ := e
  have hQ : loopDepth z Y = 7 / 3 := by
    have hf : flatten (loopRow z Y) = 1 := by
      rcases hX with rfl | rfl
      · exact flatten_of_le (by linarith)
      · exact flatten_of_ge (by linarith)
    rw [hf] at e₂
    linarith
  rw [loopRow, hQ, shiftWeight_eq_zero (by norm_num)] at e₁
  rcases hX with rfl | rfl
  · have hZ : loopHeight z Y = 0 := by linarith
    rw [loopDepth, hZ, turnRatio_eq_zero (by norm_num), mul_zero,
      bump_eq_one (b := 0) (by norm_num)] at hQ
    have h1 : 1 < |Y| := by
      by_contra h
      rw [bump_eq_one (b := Y) (not_lt.1 h)] at hQ
      norm_num at hQ
    have h2 : |Y| < 3 / 2 := by
      by_contra h
      rw [bump_eq_zero (b := Y) (not_lt.1 h)] at hQ
      norm_num at hQ
    rw [loopHeight, bump_eq_zero (b := 2 * Y) (by
      rw [abs_mul, abs_of_nonneg zero_le_two]; linarith)] at hZ
    rcases h₁ (by linarith) with h | h <;> linarith
  · have hZ : loopHeight z Y = 7 / 3 := by linarith
    rw [loopDepth, hZ, turnRatio_eq_one (by norm_num)] at hQ
    have hY : Y = 0 := by linarith
    rw [loopHeight, hY, mul_zero, bump_eq_one (b := 0) (by norm_num)] at hZ
    exact h₂ (by linarith) hY

theorem loopPoint_eq_base {z Y : ℝ} (hY : 3 / 2 ≤ |Y|) (h : z ≤ 1 / 2 ∨ Y = 7 / 3) :
    loopPoint z Y = (2, 0) := by
  have hb : bump Y = 0 := bump_eq_zero hY
  have hZ : loopHeight z Y = z := by
    rw [loopHeight, bump_eq_zero (by rw [abs_mul, abs_of_nonneg zero_le_two]; linarith)]; ring
  have hQ : loopDepth z Y = 0 := by
    rw [loopDepth, hZ, hb]
    rcases h with h | h
    · rw [turnRatio_eq_zero h]; ring
    · rw [h]; ring
  have hX : loopRow z Y = 2 := by
    rw [loopRow, hQ, hZ, shiftWeight_eq_one (by norm_num)]; ring
  simp [loopPoint, hQ, hX, flatten_two]

theorem standardFinger_cases {z : ℝ} (h : standardFinger z ≠ -3) (h' : standardFinger z ≠ 7 / 3) :
    1 < |z| ∧ |z| < 3 / 2 :=
  ⟨not_le.1 fun e => h (standardFinger_middle e), not_le.1 fun e => h' (standardFinger_far e)⟩

theorem loopPoint_standardFinger_far {z w : ℝ} (h : 3 / 2 ≤ |z|) :
    loopPoint w (standardFinger z) = (2, 0) :=
  loopPoint_eq_base (by rw [standardFinger_far h]; norm_num) (.inr (standardFinger_far h))

/-! ### The step of the parameter -/

/-- A smooth step from `-1/2` to `1/2`. -/
def sideStep (z : ℝ) : ℝ := smoothTransition (z + 1 / 2) - 1 / 2

theorem contDiff_sideStep : ContDiff ℝ ∞ sideStep :=
  (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub contDiff_const

theorem sideStep_of_ge {z : ℝ} (h : 1 / 2 ≤ z) : sideStep z = 1 / 2 := by
  rw [sideStep, smoothTransition.one_of_one_le (by linarith)]; norm_num

theorem sideStep_of_le {z : ℝ} (h : z ≤ -1 / 2) : sideStep z = -1 / 2 := by
  rw [sideStep, smoothTransition.zero_of_nonpos (by linarith)]; norm_num

theorem sideStep_mem (z : ℝ) : sideStep z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  have h := smoothTransition.nonneg (z + 1 / 2)
  have h' := smoothTransition.le_one (z + 1 / 2)
  exact ⟨by rw [sideStep]; linarith, by rw [sideStep]; linarith⟩

/-- While the parameter moves to its step, the loop's point stays apart. -/
theorem isApart_step {z s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsApart (loopPoint ((1 - s) * z + s * sideStep z) (standardFinger z)) := by
  obtain ⟨hs₀, hs₁⟩ := hs
  by_cases hY : 3 / 2 ≤ |z|
  · rw [loopPoint_standardFinger_far hY]
    exact isApart_of_fst_mem (by norm_num)
  refine isApart_loopPoint (fun e => ?_) (fun e hy => ?_)
  · rcases le_or_gt |z| 1 with h | h
    · right; rw [standardFinger_middle h]; norm_num
    · exfalso
      rcases lt_or_ge z 0 with hz | hz
      · rw [abs_of_neg hz] at h
        rw [sideStep_of_le (by linarith)] at e
        rcases eq_or_lt_of_le hs₀ with rfl | hp <;> nlinarith
      · rw [abs_of_nonneg hz] at h
        rw [sideStep_of_ge (by linarith)] at e
        rcases eq_or_lt_of_le hs₀ with rfl | hp <;> nlinarith
  · obtain ⟨-, h⟩ := standardFinger_cases (by rw [hy]; norm_num) (by rw [hy]; norm_num)
    have := sideStep_mem z
    have := abs_lt.1 h
    rcases eq_or_lt_of_le hs₀ with rfl | hp <;> nlinarith [this.1, (sideStep_mem z).1]

/-! ### The circles -/

/-- The point at angle `θ` of the unit circle about `(c, 0)`. -/
def circlePoint (c θ : ℝ) : ℝ × ℝ := (c + cos θ, sin θ)

theorem isApart_circlePoint {c : ℝ} (hc : c = 1 ∨ c = 3) (θ : ℝ) : IsApart (circlePoint c θ) := by
  have h := sin_sq_add_cos_sq θ
  constructor <;> intro e <;> simp only [circlePoint, Prod.mk.injEq] at e <;>
    rcases hc with rfl | rfl <;> nlinarith [e.1, e.2]

/-- The first position's coordinate, held at its middle value to the right of zero. -/
def leftClamp (Z : ℝ) : ℝ := Z * (1 - smoothTransition (4 * Z + 1))

/-- The depth on the way round the first position. -/
def firstDepth (Z : ℝ) : ℝ := 16 / 3 * bump (3 * leftClamp Z)

theorem firstDepth_eq {Z : ℝ} (h : Z ≤ 1 / 4) : firstDepth Z = 16 / 3 * bump (3 * Z) := by
  rw [firstDepth]
  rcases le_or_gt Z (-1 / 4) with h' | h'
  · rw [leftClamp, smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]
  · have h₁ : |Z| ≤ 1 / 4 := abs_le.2 ⟨by linarith, h⟩
    have h₀ := smoothTransition.nonneg (4 * Z + 1)
    have h₂ := smoothTransition.le_one (4 * Z + 1)
    have h₃ : |leftClamp Z| ≤ 1 / 4 := by
      rw [leftClamp, abs_mul, abs_of_nonneg (show 0 ≤ 1 - smoothTransition (4 * Z + 1) by linarith)]
      nlinarith [abs_nonneg Z]
    rw [bump_eq_one (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith),
      bump_eq_one (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith)]

theorem firstDepth_of_ge {Z : ℝ} (h : -1 / 4 ≤ Z) : firstDepth Z = 16 / 3 := by
  rcases le_or_gt Z (1 / 4) with h' | h'
  · rw [firstDepth_eq h', bump_eq_one (by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith [abs_le.2 ⟨show -(1 / 4) ≤
          Z by linarith, h'⟩]), mul_one]
  · rw [firstDepth, leftClamp, smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero,
      mul_zero, bump_eq_one (b := 0) (by norm_num), mul_one]

/-- The angle about the first position. -/
def firstAngle (Z : ℝ) : ℝ :=
  -(π / 2) * smoothTransition ((firstDepth Z - 1 / 2) / (3 / 2)) -
    π / 2 * smoothTransition (firstDepth Z - 2) - π * smoothTransition (2 * Z + 1 / 2)

theorem firstAngle_of_ge {Z : ℝ} (h : 1 / 4 ≤ Z) : firstAngle Z = -(2 * π) := by
  rw [firstAngle, firstDepth_of_ge (by linarith), smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.one_of_one_le (by norm_num), smoothTransition.one_of_one_le (by linarith)]
  ring

theorem firstAngle_neg_half : firstAngle (-1 / 2) = 0 := by
  rw [firstAngle, firstDepth_eq (by norm_num), bump_eq_zero (b := 3 * (-1 / 2)) (by norm_num),
    smoothTransition.zero_of_nonpos (by norm_num), smoothTransition.zero_of_nonpos (by norm_num),
    smoothTransition.zero_of_nonpos (by norm_num)]
  ring

/-- The position between the two crossings of the third line. -/
def midRise (Y : ℝ) : ℝ := (smoothTransition (8 * Y + 2) + smoothTransition (8 * Y - 1)) / 2

theorem midRise_mem (Y : ℝ) : midRise Y ∈ Icc (0 : ℝ) 1 := by
  have := smoothTransition.nonneg (8 * Y + 2)
  have := smoothTransition.le_one (8 * Y + 2)
  have := smoothTransition.nonneg (8 * Y - 1)
  have := smoothTransition.le_one (8 * Y - 1)
  constructor <;> rw [midRise] <;> linarith

theorem midRise_of_le {Y : ℝ} (h : Y ≤ -1 / 4) : midRise Y = 0 := by
  rw [midRise, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem midRise_of_ge {Y : ℝ} (h : 1 / 4 ≤ Y) : midRise Y = 1 := by
  rw [midRise, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The angle about the third position. -/
def thirdAngle (Z Y : ℝ) : ℝ := π * (1 - 2 * midRise Y) * (1 - smoothTransition (Z - 1) / 4)

theorem thirdAngle_of_le {Z Y : ℝ} (hZ : Z ≤ 1) (hY : Y ≤ -1 / 4) : thirdAngle Z Y = π := by
  rw [thirdAngle, smoothTransition.zero_of_nonpos (by linarith), midRise_of_le hY]; ring

theorem thirdAngle_of_ge {Z Y : ℝ} (hZ : Z ≤ 1) (hY : 1 / 4 ≤ Y) : thirdAngle Z Y = -π := by
  rw [thirdAngle, smoothTransition.zero_of_nonpos (by linarith), midRise_of_ge hY]; ring

/-- The two angles along the finger. -/
def phase (z : ℝ) : ℝ × ℝ :=
  (firstAngle (loopHeight (-1 / 2) (standardFinger z)) * (1 / 2 - sideStep z),
    thirdAngle (loopHeight (sideStep z) (standardFinger z)) (standardFinger z))

/-- The point of two circles of which one is at the base. -/
def twoCircles (φ : ℝ × ℝ) : ℝ × ℝ := circlePoint 1 φ.1 + circlePoint 3 φ.2 - (2, 0)

theorem twoCircles_of_first {φ : ℝ × ℝ} (h : cos φ.1 = 1) :
    twoCircles φ = circlePoint 3 φ.2 := by
  have hs : sin φ.1 = 0 := by nlinarith [sin_sq_add_cos_sq φ.1]
  ext <;> simp [twoCircles, circlePoint, h, hs]
  ring

theorem twoCircles_of_third {φ : ℝ × ℝ} (h : cos φ.2 = -1) :
    twoCircles φ = circlePoint 1 φ.1 := by
  have hs : sin φ.2 = 0 := by nlinarith [sin_sq_add_cos_sq φ.2]
  ext <;> simp [twoCircles, circlePoint, h, hs]
  ring

theorem isApart_twoCircles {φ : ℝ × ℝ} (h : cos φ.1 = 1 ∨ cos φ.2 = -1) :
    IsApart (twoCircles φ) := by
  rcases h with h | h
  · rw [twoCircles_of_first h]; exact isApart_circlePoint (.inr rfl) _
  · rw [twoCircles_of_third h]; exact isApart_circlePoint (.inl rfl) _

/-- The loop is near the circle about the third position when its height is not small. -/
theorem isApart_segment_third {c Y s : ℝ} (hc : c = 1 / 2 ∨ c = -1 / 2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hZ : 1 / 4 ≤ loopHeight c Y) :
    IsApart ((1 - s) • loopPoint c Y + s • circlePoint 3 (thirdAngle (loopHeight c Y) Y)) := by
  have hκ := shiftWeight_mem (loopDepth c Y)
  have hν := midRise_mem Y
  have hl := smoothTransition.nonneg (loopHeight c Y - 1)
  have hl' := smoothTransition.le_one (loopHeight c Y - 1)
  have hp := pi_pos
  set θ := thirdAngle (loopHeight c Y) Y with hθ
  have hθ' : θ = π * (1 - 2 * midRise Y) * (1 - smoothTransition (loopHeight c Y - 1) / 4) := rfl
  rcases lt_or_ge (loopHeight c Y) (7 / 3) with hlow | hhigh
  · have hY : 1 / 2 < |Y| := lt_abs_of_height_lt (c := c) (by
      rcases hc with rfl | rfl <;> linarith)
    have hcos : cos θ < 0 := by
      rcases lt_abs.1 hY with h | h
      · rw [hθ', midRise_of_ge (by linarith), show π * (1 - 2 * 1) *
          (1 - smoothTransition (loopHeight c Y - 1) / 4) =
          -(π * (1 - smoothTransition (loopHeight c Y - 1) / 4)) by ring, cos_neg]
        exact cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
      · rw [hθ', midRise_of_le (by linarith)]
        exact cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
    refine isApart_segment_fst hs (.inr (.inl ⟨?_, ?_⟩))
    · simp only [loopPoint, loopRow, mem_Ioo]
      rcases lt_or_ge (loopHeight c Y) (5 / 8) with h | h
      · rcases hc with rfl | rfl <;> constructor <;> linarith [hκ.1, hκ.2]
      · have hne : bump (2 * Y) ≠ 0 := fun e => by
          rw [loopHeight, e] at h
          rcases hc with rfl | rfl <;> linarith
        have hY' := abs_lt.1 (abs_lt_of_bump_ne hne)
        have hQ : loopDepth c Y = 7 / 3 - Y := by
          rw [loopDepth, turnRatio_eq_one h]; ring
        rw [hQ, shiftWeight_eq_zero (by linarith [hY'.2])]
        constructor <;> linarith
    · simp only [circlePoint, mem_Ioo]
      constructor <;> linarith [neg_one_le_cos θ]
  · have hne : bump (2 * Y) ≠ 0 := fun e => by
      rw [loopHeight, e] at hhigh
      rcases hc with rfl | rfl <;> linarith
    have hY' := abs_lt.1 (abs_lt_of_bump_ne hne)
    have hQ : loopDepth c Y = 7 / 3 - Y := by
      rw [loopDepth, turnRatio_eq_one (by linarith)]; ring
    have hX : loopRow c Y = 1 + 6 / 7 * loopHeight c Y := by
      rw [loopRow, hQ, shiftWeight_eq_zero (by linarith [hY'.2])]; ring
    have hP : loopPoint c Y = (1 + 6 / 7 * loopHeight c Y, -Y) := by
      rw [loopPoint, hQ, hX, flatten_of_ge (by linarith)]; ring_nf
    rcases lt_trichotomy Y 0 with h | h | h
    · have hν' : midRise Y ≤ 1 / 2 := by
        rw [midRise, smoothTransition.zero_of_nonpos (show 8 * Y - 1 ≤ 0 by linarith)]
        linarith [smoothTransition.le_one (8 * Y + 2)]
      refine isApart_segment_snd hs (isApart_circlePoint (.inr rfl) _) (.inl ⟨?_, ?_⟩)
      · rw [hP]; simpa using h
      · refine sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> rw [hθ']
        · exact mul_nonneg (mul_nonneg hp.le (by linarith)) (by linarith)
        · nlinarith [mul_le_one₀ (show (1 - 2 * midRise Y) ≤ 1 by linarith [hν.1])
            (show 0 ≤ 1 - smoothTransition (loopHeight c Y - 1) / 4 by linarith) (by linarith)]
    · subst h
      have hν' : midRise 0 = 1 / 2 := by
        rw [midRise, smoothTransition.one_of_one_le (by norm_num),
          smoothTransition.zero_of_nonpos (by norm_num)]
        norm_num
      have hθ0 : θ = 0 := by rw [hθ', hν']; ring
      refine isApart_segment_fst hs (.inr (.inr ⟨?_, ?_⟩))
      · rw [hP]
        have : loopHeight c 0 = c + 16 / 3 := by
          rw [loopHeight, mul_zero, bump_eq_one (b := 0) (by norm_num), mul_one]
        rcases hc with rfl | rfl <;> simp only <;> linarith
      · simp [circlePoint, hθ0]
    · have hν' : 1 / 2 ≤ midRise Y := by
        rw [midRise, smoothTransition.one_of_one_le (show 1 ≤ 8 * Y + 2 by linarith)]
        linarith [smoothTransition.nonneg (8 * Y - 1)]
      refine isApart_segment_snd hs (isApart_circlePoint (.inr rfl) _) (.inr ⟨?_, ?_⟩)
      · rw [hP]; simpa using h
      · refine sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;> rw [hθ']
        · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith))
            (by linarith)
        · nlinarith [mul_le_one₀ (show (2 * midRise Y - 1) ≤ 1 by linarith [hν.2])
            (show 0 ≤ 1 - smoothTransition (loopHeight c Y - 1) / 4 by linarith) (by linarith)]

/-- The loop is near the circle about the first position when its height is small. -/
theorem isApart_segment_first {Y s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hZ : loopHeight (-1 / 2) Y < 1 / 4) :
    IsApart ((1 - s) • loopPoint (-1 / 2) Y +
      s • circlePoint 1 (firstAngle (loopHeight (-1 / 2) Y))) := by
  have hp := pi_pos
  set Z := loopHeight (-1 / 2) Y with hZdef
  have hQ : loopDepth (-1 / 2) Y = firstDepth Z := by
    rw [loopDepth, ← hZdef, turnRatio_eq_zero (by linarith), firstDepth_eq hZ.le]
    by_cases hb : bump (2 * Y) = 0
    · rw [hZdef, loopHeight, hb,
        bump_eq_zero (b := 3 * (-1 / 2 + 16 / 3 * 0)) (by norm_num)]
      ring
    · rw [bump_eq_one (b := Y) (by linarith [abs_lt_of_bump_ne hb])]; ring
  have hκ := shiftWeight_mem (firstDepth Z)
  have hX : loopRow (-1 / 2) Y = 1 + 10 / 7 * shiftWeight (firstDepth Z) + 6 / 7 * Z := by
    rw [loopRow, hQ]; ring
  set θ := firstAngle Z with hθ
  have hw := isApart_circlePoint (c := 1) (.inl rfl) θ
  rcases le_or_gt (-1 / 4) Z with hmid | hleft
  · have hD := firstDepth_of_ge hmid
    have hκ0 : shiftWeight (firstDepth Z) = 0 := shiftWeight_eq_zero (by rw [hD]; norm_num)
    refine isApart_segment_snd hs hw (.inl ⟨?_, ?_⟩)
    · simp only [loopPoint, hQ, hX, hκ0]
      rw [flatten_of_le (by linarith), hD]; norm_num
    · simp only [circlePoint]
      rw [← sin_add_two_pi]
      have hn := smoothTransition.nonneg (2 * Z + 1 / 2)
      have hl := smoothTransition.le_one (2 * Z + 1 / 2)
      have : θ = -π - π * smoothTransition (2 * Z + 1 / 2) := by
        rw [hθ, firstAngle, hD, smoothTransition.one_of_one_le (by norm_num),
          smoothTransition.one_of_one_le (by norm_num)]
        ring
      exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  have hA := smoothTransition.nonneg ((firstDepth Z - 1 / 2) / (3 / 2))
  have hA' := smoothTransition.le_one ((firstDepth Z - 1 / 2) / (3 / 2))
  have hB := smoothTransition.nonneg (firstDepth Z - 2)
  have hB' := smoothTransition.le_one (firstDepth Z - 2)
  have hθ' : θ = -(π / 2) * smoothTransition ((firstDepth Z - 1 / 2) / (3 / 2)) -
      π / 2 * smoothTransition (firstDepth Z - 2) := by
    rw [hθ, firstAngle, smoothTransition.zero_of_nonpos (show 2 * Z + 1 / 2 ≤ 0 by linarith)]
    ring
  have hsin : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
  have hdown : loopRow (-1 / 2) Y ≤ 1 → firstDepth Z < 7 / 3 →
      IsApart ((1 - s) • loopPoint (-1 / 2) Y + s • circlePoint 1 θ) := fun h h' =>
    isApart_segment_snd hs hw (.inr ⟨by
      simp only [loopPoint, hQ]; rw [flatten_of_le (by linarith)]; linarith, hsin⟩)
  rcases lt_or_ge (firstDepth Z) 2 with hlo | hhi
  · rcases le_or_gt (loopRow (-1 / 2) Y) 1 with h | h
    · exact hdown h (by linarith)
    have hlt : smoothTransition ((firstDepth Z - 1 / 2) / (3 / 2)) < 1 :=
      smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by norm_num)]; linarith)
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by
      rw [hθ', smoothTransition.zero_of_nonpos (show firstDepth Z - 2 ≤ 0 by linarith)]
      nlinarith, by nlinarith⟩
    refine isApart_segment_fst hs (.inr (.inl ⟨⟨h, ?_⟩, ?_⟩))
    · simp only [loopPoint, hX]; linarith [hκ.2]
    · simp only [circlePoint, mem_Ioo]; constructor <;> linarith [cos_le_one θ]
  · have hX' : loopRow (-1 / 2) Y < 1 := by
      rw [hX, shiftWeight_eq_zero (by linarith)]; linarith
    rcases lt_or_ge (firstDepth Z) (7 / 3) with h | h
    · exact hdown hX'.le h
    have hpos : 0 < smoothTransition (firstDepth Z - 2) :=
      smoothTransition.pos_of_pos (by linarith)
    have hone : smoothTransition ((firstDepth Z - 1 / 2) / (3 / 2)) = 1 :=
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have hcos : cos θ < 0 := by
      rw [← cos_neg]
      exact cos_neg_of_pi_div_two_lt_of_lt (by rw [hθ', hone]; nlinarith) (by nlinarith)
    exact isApart_segment_fst hs (.inl ⟨hX', by simp only [circlePoint]; linarith⟩)

theorem phase_middle {z : ℝ} (h : |z| ≤ 1) : phase z = (0, π) := by
  have hZ : ∀ c, loopHeight c (-3) = c := fun c => by
    rw [loopHeight, bump_eq_zero (by norm_num)]; ring
  rw [phase, standardFinger_middle h, hZ, hZ, firstAngle_neg_half, zero_mul,
    thirdAngle_of_le (by linarith [(sideStep_mem z).2]) (by norm_num)]

theorem phase_left {z : ℝ} (h : z ≤ -1 / 2) :
    phase z = (firstAngle (loopHeight (-1 / 2) (standardFinger z)),
      thirdAngle (loopHeight (-1 / 2) (standardFinger z)) (standardFinger z)) := by
  rw [phase, sideStep_of_le h]; norm_num

theorem phase_right {z : ℝ} (h : 1 / 2 ≤ z) :
    phase z = (0, thirdAngle (loopHeight (1 / 2) (standardFinger z)) (standardFinger z)) := by
  rw [phase, sideStep_of_ge h]; norm_num

theorem phase_far {z : ℝ} (h : 3 / 2 ≤ |z|) : phase z = (0, -π) := by
  have hY := standardFinger_far h
  have hZ : ∀ c, loopHeight c (7 / 3) = c := fun c => by
    rw [loopHeight, bump_eq_zero (by norm_num)]; ring
  rw [phase, hY, hZ, hZ, firstAngle_neg_half, zero_mul,
    thirdAngle_of_ge (by linarith [(sideStep_mem z).2]) (by norm_num)]

/-- The stepped loop moves linearly onto the circles clear of the two positions. -/
theorem isApart_segment {z s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsApart ((1 - s) • loopPoint (sideStep z) (standardFinger z) +
      s • twoCircles (phase z)) := by
  rcases le_or_gt |z| 1 with h | h
  · rw [loopPoint_eq_base (by rw [standardFinger_middle h]; norm_num)
      (.inl (sideStep_mem z).2), phase_middle h, twoCircles_of_first cos_zero]
    refine isApart_segment_fst hs (.inr (.inl ⟨by norm_num, ?_⟩))
    simp [circlePoint, cos_pi]; norm_num
  rcases lt_abs.1 h with hz | hz
  · have hc := sideStep_of_ge (z := z) (by linarith)
    rw [phase_right (by linarith), hc, twoCircles_of_first cos_zero]
    refine isApart_segment_third (.inl rfl) hs ?_
    have := (bump_mem (2 * standardFinger z)).1
    rw [loopHeight]; linarith
  · have hc := sideStep_of_le (z := z) (by linarith)
    rw [phase_left (by linarith), hc]
    rcases le_or_gt (1 / 4) (loopHeight (-1 / 2) (standardFinger z)) with hZ | hZ
    · rw [twoCircles_of_first (by rw [firstAngle_of_ge hZ, cos_neg, cos_two_pi])]
      exact isApart_segment_third (.inr rfl) hs hZ
    · rw [twoCircles_of_third]
      · exact isApart_segment_first hs hZ
      rcases lt_abs.1 (lt_abs_of_height_lt (c := -1 / 2) (Y := standardFinger z) (by linarith))
        with hY | hY
      · rw [thirdAngle_of_ge (by linarith) (by linarith), cos_neg, cos_pi]
      · rw [thirdAngle_of_le (by linarith) (by linarith), cos_pi]

/-! ### The times -/

/-- The two angles of the loop along four circles. -/
def clockPhase (t : ℝ) : ℝ × ℝ :=
  (2 * π * (smoothTransition (4 * t - 3) - smoothTransition (4 * t - 1)),
    -π + 2 * π * (smoothTransition (4 * t) - smoothTransition (4 * t - 2)))

theorem twoCircles_clockPhase (t : ℝ) : twoCircles (clockPhase t) = circleLoop t := by
  have h0 : ∀ x : ℝ, x ≤ 0 → smoothTransition x = 0 := fun x => smoothTransition.zero_of_nonpos
  have h1 : ∀ x : ℝ, 1 ≤ x → smoothTransition x = 1 := fun x => smoothTransition.one_of_one_le
  rcases le_or_gt (4 * t) 1 with a | a
  · simp [twoCircles, clockPhase, circleLoop, turnLoop, circlePoint,
      h0 (4 * t - 3) (by linarith), h0 (4 * t - 2) (by linarith), h0 (4 * t - 1) (by linarith),
      neg_add_eq_sub, cos_sub_pi, sin_sub_pi]
    constructor <;> ring
  rcases le_or_gt (4 * t) 2 with b | b
  · simp [twoCircles, clockPhase, circleLoop, turnLoop, circlePoint,
      h0 (4 * t - 3) (by linarith), h0 (4 * t - 2) (by linarith), h1 (4 * t) a.le,
      neg_add_eq_sub, cos_sub_pi, sin_sub_pi]
    constructor <;> ring
  rcases le_or_gt (4 * t) 3 with c | c
  · simp [twoCircles, clockPhase, circleLoop, turnLoop, circlePoint,
      h0 (4 * t - 3) (by linarith), h1 (4 * t - 1) (by linarith), h1 (4 * t) a.le,
      neg_add_eq_sub, cos_sub_pi, sin_sub_pi, mul_sub, cos_two_pi_sub, sin_two_pi_sub]
    constructor <;> ring
  · simp [twoCircles, clockPhase, circleLoop, turnLoop, circlePoint,
      h1 (4 * t - 2) (by linarith), h1 (4 * t - 1) (by linarith), h1 (4 * t) a.le,
      mul_sub, cos_sub_two_pi, sin_sub_two_pi]
    constructor <;> ring

theorem exists_bump_level : ∃ y ∈ Icc (1 / 2 : ℝ) (3 / 4), bump (2 * y) = 9 / 64 := by
  have hc : ContinuousOn (fun y => bump (2 * y)) (Icc (1 / 2 : ℝ) (3 / 4)) :=
    (contDiff_bump.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  exact intermediate_value_Icc' (by norm_num) hc ⟨by rw [bump_eq_zero (by norm_num)]; norm_num,
    by rw [bump_eq_one (by norm_num)]; norm_num⟩

/-- The parameters at which the loop goes from one circle to the other. -/
theorem exists_switches : ∃ a b : ℝ, -3 / 2 ≤ b ∧ b ≤ a ∧ a ≤ -1 ∧
    (∀ z ∈ Icc a 0, loopHeight (-1 / 2) (standardFinger z) ≤ 1 / 4 ∧ standardFinger z ≤ -1 / 4) ∧
    (∀ z ∈ Icc b a, 1 / 4 ≤ loopHeight (-1 / 2) (standardFinger z)) ∧
    ∀ z ∈ Icc (-3 / 2) b,
      loopHeight (-1 / 2) (standardFinger z) ≤ 1 / 4 ∧ 1 / 4 ≤ standardFinger z := by
  obtain ⟨y, ⟨hy₀, hy₁⟩, hy⟩ := exists_bump_level
  have hc := contDiff_standardFinger.continuous.continuousOn (s := Icc (-3 / 2 : ℝ) (-1))
  have he : standardFinger (-3 / 2) = 7 / 3 ∧ standardFinger (-1) = -3 :=
    ⟨standardFinger_far (by norm_num), standardFinger_middle (by norm_num)⟩
  obtain ⟨a, ⟨ha₀, ha₁⟩, ha⟩ := intermediate_value_Icc' (by norm_num) hc
    (show -y ∈ Icc _ _ by rw [he.1, he.2]; constructor <;> linarith)
  obtain ⟨b, ⟨hb₀, hb₁⟩, hb⟩ := intermediate_value_Icc' (by norm_num) hc
    (show y ∈ Icc _ _ by rw [he.1, he.2]; constructor <;> linarith)
  have mono : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 → standardFinger v ≤ standardFinger u := fun h h' =>
    antitoneOn_standardFinger (by simp only [mem_Iic]; linarith) (by simp only [mem_Iic]; linarith)
        h
  have hba : b ≤ a := by
    by_contra h
    linarith [mono (not_le.1 h).le (by linarith)]
  have level : ∀ {z : ℝ}, y ≤ |standardFinger z| →
      loopHeight (-1 / 2) (standardFinger z) ≤ 1 / 4 := by
    intro z hz
    have : bump (2 * standardFinger z) ≤ 9 / 64 := hy ▸ bump_le_bump (by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (by linarith : 0 ≤ y)]
      linarith)
    rw [loopHeight]; linarith
  refine ⟨a, b, hb₀, hba, ha₁, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have := mono hz.1 hz.2
    exact ⟨level (by linarith [neg_le_abs (standardFinger z)]), by linarith⟩
  · have h1 := mono hz.1 (by linarith [hz.2])
    have h2 := mono hz.2 (by linarith)
    have : 9 / 64 ≤ bump (2 * standardFinger z) := hy ▸ bump_le_bump (by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (by linarith : 0 ≤ y)]
      linarith [abs_le.2 ⟨show -y ≤ standardFinger z by linarith, show standardFinger z ≤ y by
        linarith⟩])
    rw [loopHeight]; linarith
  · have := mono hz.2 (by linarith)
    exact ⟨level (by linarith [le_abs_self (standardFinger z)]), by linarith⟩

theorem contDiff_loopPoint {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => loopPoint (f x) (g x) := by
  have hZ : ContDiff ℝ ∞ fun x => loopHeight (f x) (g x) :=
    hf.add (contDiff_const.mul (contDiff_bump.comp (contDiff_const.mul hg)))
  have ha := contDiff_turnRatio.comp hZ
  have hQ : ContDiff ℝ ∞ fun x => loopDepth (f x) (g x) :=
    ((contDiff_const.sub ha).mul ((contDiff_const.mul (contDiff_bump.comp hg)).mul
      (contDiff_bump.comp (contDiff_const.mul hZ)))).add
      (ha.mul (contDiff_const.sub hg))
  have hw := contDiff_shiftWeight.comp hQ
  have hX : ContDiff ℝ ∞ fun x => loopRow (f x) (g x) :=
    (contDiff_const.add hw).add (contDiff_const.mul (hZ.sub (hw.mul hf)))
  exact hX.prodMk (hQ.sub (contDiff_const.mul (contDiff_flatten.comp hX)))

theorem contDiff_phase : ContDiff ℝ ∞ phase := by
  have hZ : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun z => loopHeight (f z) (standardFinger z) := fun hf =>
    hf.add (contDiff_const.mul
      (contDiff_bump.comp (contDiff_const.mul contDiff_standardFinger)))
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hD : ContDiff ℝ ∞ firstDepth :=
    contDiff_const.mul (contDiff_bump.comp (contDiff_const.mul (contDiff_id.mul
      (contDiff_const.sub (hs.comp ((contDiff_const.mul contDiff_id).add contDiff_const))))))
  have hF : ContDiff ℝ ∞ firstAngle :=
    ((contDiff_const.mul (hs.comp ((hD.sub contDiff_const).div_const _))).sub
      (contDiff_const.mul (hs.comp (hD.sub contDiff_const)))).sub
      (contDiff_const.mul (hs.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))
  have hν : ContDiff ℝ ∞ midRise :=
    ((hs.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).add
      (hs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _
  exact ((hF.comp (hZ contDiff_const)).mul (contDiff_const.sub contDiff_sideStep)).prodMk
    ((contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul (hν.comp contDiff_standardFinger)))).mul
      (contDiff_const.sub ((hs.comp ((hZ contDiff_sideStep).sub contDiff_const)).div_const _)))

theorem contDiff_clockPhase : ContDiff ℝ ∞ clockPhase := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun t => smoothTransition (4 * t - c) := fun c =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_const.mul ((h 3).sub (h 1))).prodMk (contDiff_const.add (contDiff_const.mul
    ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).sub (h 2))))

theorem contDiff_twoCircles : ContDiff ℝ ∞ twoCircles := by
  have h : ∀ c, ContDiff ℝ ∞ (circlePoint c) := fun c =>
    (contDiff_const.add contDiff_cos).prodMk contDiff_sin
  exact (((h 1).comp contDiff_fst).add ((h 3).comp contDiff_snd)).sub contDiff_const

/-- The parameter of the finger, moved to the four quarters of the time. -/
def warp (a b t : ℝ) : ℝ :=
  3 / 2 - 3 / 2 * smoothTransition (4 * t) + a * smoothTransition (4 * t - 1) +
    (b - a) * smoothTransition (4 * t - 2) + (-3 / 2 - b) * smoothTransition (4 * t - 3)

theorem warp_spec {a b : ℝ} (ha : a ≤ 0) (hba : b ≤ a) (hb : -3 / 2 ≤ b) (t : ℝ) :
    (4 * t ≤ 1 ∧ warp a b t ∈ Icc 0 (3 / 2)) ∨
    (1 ≤ 4 * t ∧ 4 * t ≤ 2 ∧ warp a b t ∈ Icc a 0) ∨
    (2 ≤ 4 * t ∧ 4 * t ≤ 3 ∧ warp a b t ∈ Icc b a) ∨
    (3 ≤ 4 * t ∧ warp a b t ∈ Icc (-3 / 2) b) := by
  have n := smoothTransition.nonneg
  have l := smoothTransition.le_one
  have z : ∀ x : ℝ, x ≤ 0 → smoothTransition x = 0 := fun x => smoothTransition.zero_of_nonpos
  have o : ∀ x : ℝ, 1 ≤ x → smoothTransition x = 1 := fun x => smoothTransition.one_of_one_le
  rcases le_or_gt (4 * t) 1 with h₁ | h₁
  · refine .inl ⟨h₁, ?_⟩
    rw [warp, z (4 * t - 1) (by linarith), z (4 * t - 2) (by linarith),
      z (4 * t - 3) (by linarith)]
    constructor <;> nlinarith [n (4 * t), l (4 * t)]
  rcases le_or_gt (4 * t) 2 with h₂ | h₂
  · refine .inr (.inl ⟨h₁.le, h₂, ?_⟩)
    rw [warp, o (4 * t) h₁.le, z (4 * t - 2) (by linarith), z (4 * t - 3) (by linarith)]
    constructor <;> nlinarith [n (4 * t - 1), l (4 * t - 1)]
  rcases le_or_gt (4 * t) 3 with h₃ | h₃
  · refine .inr (.inr (.inl ⟨h₂.le, h₃, ?_⟩))
    rw [warp, o (4 * t) h₁.le, o (4 * t - 1) (by linarith), z (4 * t - 3) (by linarith)]
    constructor <;> nlinarith [n (4 * t - 2), l (4 * t - 2)]
  · refine .inr (.inr (.inr ⟨h₃.le, ?_⟩))
    rw [warp, o (4 * t) h₁.le, o (4 * t - 1) (by linarith), o (4 * t - 2) (by linarith)]
    constructor <;> nlinarith [n (4 * t - 3), l (4 * t - 3)]

theorem warp_ends (a b : ℝ) {t : ℝ} (h : t ≤ 0 ∨ 1 ≤ t) : 3 / 2 ≤ |warp a b t| := by
  rcases h with h | h
  · simp only [warp, smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 4 * t - 1 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 4 * t - 2 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 4 * t - 3 ≤ 0 by linarith)]
    norm_num
  · simp only [warp, smoothTransition.one_of_one_le (show 1 ≤ 4 * t by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 1 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 2 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 3 by linarith)]
    ring_nf; norm_num

/-- At each time the same angle is at the base along the finger and along the four circles. -/
theorem phase_common {a b : ℝ} (hb : -3 / 2 ≤ b) (hba : b ≤ a) (ha : a ≤ -1)
    (hA : ∀ z ∈ Icc a 0,
      loopHeight (-1 / 2) (standardFinger z) ≤ 1 / 4 ∧ standardFinger z ≤ -1 / 4)
    (hM : ∀ z ∈ Icc b a, 1 / 4 ≤ loopHeight (-1 / 2) (standardFinger z))
    (hB : ∀ z ∈ Icc (-3 / 2) b,
      loopHeight (-1 / 2) (standardFinger z) ≤ 1 / 4 ∧ 1 / 4 ≤ standardFinger z) (t : ℝ) :
    ((phase (warp a b t)).1 = (clockPhase t).1 ∧ cos (clockPhase t).1 = 1) ∨
      ((phase (warp a b t)).2 = (clockPhase t).2 ∧ cos (clockPhase t).2 = -1) := by
  have z : ∀ x : ℝ, x ≤ 0 → smoothTransition x = 0 := fun x => smoothTransition.zero_of_nonpos
  have o : ∀ x : ℝ, 1 ≤ x → smoothTransition x = 1 := fun x => smoothTransition.one_of_one_le
  rcases warp_spec (by linarith) hba hb t with ⟨h, hw⟩ | ⟨h, h', hw⟩ | ⟨h, h', hw⟩ | ⟨h, hw⟩
  · have hc : (clockPhase t).1 = 0 := by
      simp [clockPhase, z (4 * t - 3) (by linarith), z (4 * t - 1) (by linarith)]
    refine .inl ⟨?_, by rw [hc, cos_zero]⟩
    rw [hc]
    rcases le_or_gt (warp a b t) 1 with h1 | h1
    · rw [phase_middle (abs_le.2 ⟨by linarith [hw.1], h1⟩)]
    · rw [phase_right (by linarith)]
  · have hc : (clockPhase t).2 = π := by
      simp [clockPhase, o (4 * t) h, z (4 * t - 2) (by linarith)]; ring
    refine .inr ⟨?_, by rw [hc, cos_pi]⟩
    rw [hc]
    rcases le_or_gt (-1) (warp a b t) with h1 | h1
    · rw [phase_middle (abs_le.2 ⟨h1, by linarith [hw.2]⟩)]
    · rw [phase_left (by linarith)]
      exact thirdAngle_of_le (by linarith [(hA _ hw).1]) (hA _ hw).2
  · have hc : (clockPhase t).1 = -(2 * π) := by
      simp [clockPhase, z (4 * t - 3) (by linarith), o (4 * t - 1) (by linarith)]
    refine .inl ⟨?_, by rw [hc, cos_neg, cos_two_pi]⟩
    rw [hc, phase_left (by linarith [hw.2]), firstAngle_of_ge (hM _ hw)]
  · have hc : (clockPhase t).2 = -π := by
      simp [clockPhase, o (4 * t) (by linarith), o (4 * t - 2) (by linarith)]
    refine .inr ⟨?_, by rw [hc, cos_neg, cos_pi]⟩
    rw [hc, phase_left (by linarith [hw.2])]
    exact thirdAngle_of_ge (by linarith [(hB _ hw).1]) (hB _ hw).2

theorem loopPoint_standardFinger_apart (z : ℝ) :
    IsApart (loopPoint z (standardFinger z)) := by
  simpa using isApart_step (z := z) (s := 0) (by simp)

/-- A smooth deformation, clear of the two positions, of loops at the middle position. -/
def IsLoopFamily (H : ℝ → ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ (fun x : ℝ × ℝ => H x.1 x.2) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsApart (H u t) ∧ (t ≤ 0 ∨ 1 ≤ t → H u t = (2, 0))

/-- Deformations one after the other. -/
theorem IsLoopFamily.exists_trans {F G : ℝ → ℝ → ℝ × ℝ} (hF : IsLoopFamily F)
    (hG : IsLoopFamily G) (e : ∀ t, F 1 t = G 0 t) :
    ∃ H, IsLoopFamily H ∧ (∀ t, H 0 t = F 0 t) ∧ ∀ t, H 1 t = G 1 t := by
  refine ⟨fun u t => F (smoothTransition (2 * u)) t + G (smoothTransition (2 * u - 1)) t - G 0 t,
    ⟨?_, fun u _ t => ?_⟩, fun t => ?_, fun t => ?_⟩
  · exact ((hF.1.comp ((smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).add (hG.1.comp
      ((smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd))).sub
      (hG.1.comp (contDiff_const.prodMk contDiff_snd))
  · beta_reduce
    rcases le_or_gt (2 * u) 1 with h | h
    · rw [smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith), add_sub_cancel_right]
      exact hF.2 _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ t
    · rw [smoothTransition.one_of_one_le h.le, e, add_sub_cancel_left]
      exact hG.2 _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ t
  · simp [smoothTransition.zero_of_nonpos]
  · simp [smoothTransition.one_of_one_le, e, show (1 : ℝ) ≤ 2 by norm_num,
      show (1 : ℝ) ≤ 2 - 1 by norm_num]

theorem contDiff_warp (a b : ℝ) : ContDiff ℝ ∞ (warp a b) := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun t => smoothTransition (4 * t - c) := fun c =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((((contDiff_const.sub (contDiff_const.mul
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))).add
    (contDiff_const.mul (h 1))).add (contDiff_const.mul (h 2))).add (contDiff_const.mul (h 3)))

theorem isLoopFamily_reparam (a b : ℝ) :
    IsLoopFamily fun s t => loopPoint ((1 - s) * (7 / 3 - 5 * t) + s * warp a b t)
      (standardFinger ((1 - s) * (7 / 3 - 5 * t) + s * warp a b t)) := by
  have hz : ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) * (7 / 3 - 5 * x.2) + x.1 * warp a b x.2 :=
    ((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_snd))).add
      (contDiff_fst.mul ((contDiff_warp a b).comp contDiff_snd))
  refine ⟨contDiff_loopPoint hz (contDiff_standardFinger.comp hz),
    fun s ⟨hs₀, hs₁⟩ t => ⟨loopPoint_standardFinger_apart _, fun ht => ?_⟩⟩
  refine loopPoint_standardFinger_far ?_
  rcases ht with ht | ht
  · have : warp a b t = 3 / 2 := by
      simp [warp, smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith),
        smoothTransition.zero_of_nonpos (show 4 * t - 1 ≤ 0 by linarith),
        smoothTransition.zero_of_nonpos (show 4 * t - 2 ≤ 0 by linarith),
        smoothTransition.zero_of_nonpos (show 4 * t - 3 ≤ 0 by linarith)]
    rw [this, le_abs]; left; nlinarith
  · have : warp a b t = -3 / 2 := by
      simp [warp, smoothTransition.one_of_one_le (show 1 ≤ 4 * t by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 1 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 2 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 3 by linarith)]
    rw [this, le_abs]; right; nlinarith

theorem isLoopFamily_step (a b : ℝ) :
    IsLoopFamily fun s t => loopPoint ((1 - s) * warp a b t + s * sideStep (warp a b t))
      (standardFinger (warp a b t)) := by
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ => warp a b x.2 := (contDiff_warp a b).comp contDiff_snd
  exact ⟨contDiff_loopPoint (((contDiff_const.sub contDiff_fst).mul hw).add
    (contDiff_fst.mul (contDiff_sideStep.comp hw))) (contDiff_standardFinger.comp hw),
    fun s hs t => ⟨isApart_step hs, fun ht => loopPoint_standardFinger_far (warp_ends a b ht)⟩⟩

theorem twoCircles_base : twoCircles (0, -π) = (2, 0) := by
  rw [twoCircles_of_first cos_zero]; simp [circlePoint]; norm_num

theorem isLoopFamily_circles (a b : ℝ) :
    IsLoopFamily fun s t => (1 - s) • loopPoint (sideStep (warp a b t))
      (standardFinger (warp a b t)) + s • twoCircles (phase (warp a b t)) := by
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ => warp a b x.2 := (contDiff_warp a b).comp contDiff_snd
  refine ⟨((contDiff_const.sub contDiff_fst).smul (contDiff_loopPoint
    (contDiff_sideStep.comp hw) (contDiff_standardFinger.comp hw))).add
    (contDiff_fst.smul (contDiff_twoCircles.comp (contDiff_phase.comp hw))),
    fun s hs t => ⟨isApart_segment hs, fun ht => ?_⟩⟩
  beta_reduce
  rw [loopPoint_standardFinger_far (warp_ends a b ht), phase_far (warp_ends a b ht),
    twoCircles_base, ← add_smul, sub_add_cancel, one_smul]

theorem clockPhase_ends {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : clockPhase t = (0, -π) := by
  rcases ht with ht | ht
  · simp only [clockPhase, smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 4 * t - 1 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 4 * t - 2 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 4 * t - 3 ≤ 0 by linarith)]
    simp
  · simp only [clockPhase, smoothTransition.one_of_one_le (show 1 ≤ 4 * t by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 1 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 2 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 3 by linarith)]
    simp

/-- The straightened finger's loop is deformed, clear of the outer positions and with its ends at
rest, to the loop along four circles. -/
theorem exists_family_circleLoop : ∃ H : ℝ → ℝ → ℝ × ℝ,
    IsLoopFamily H ∧ (∀ t, H 0 t = fingerLoop t) ∧ ∀ t, H 1 t = circleLoop t := by
  obtain ⟨a, b, hb, hba, ha, hA, hM, hB⟩ := exists_switches
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ => warp a b x.2 := (contDiff_warp a b).comp contDiff_snd
  have hD : IsLoopFamily fun s t =>
      twoCircles ((1 - s) • phase (warp a b t) + s • clockPhase t) := by
    refine ⟨contDiff_twoCircles.comp (((contDiff_const.sub contDiff_fst).smul
      (contDiff_phase.comp hw)).add (contDiff_fst.smul (contDiff_clockPhase.comp contDiff_snd))),
      fun s _ t => ⟨isApart_twoCircles ?_, fun ht => ?_⟩⟩
    · rcases phase_common hb hba ha hA hM hB t with ⟨e, c⟩ | ⟨e, c⟩
      · left
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, e]
        rwa [show (1 - s) * (clockPhase t).1 + s * (clockPhase t).1 = (clockPhase t).1 by ring]
      · right
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, e]
        rwa [show (1 - s) * (clockPhase t).2 + s * (clockPhase t).2 = (clockPhase t).2 by ring]
    · beta_reduce
      rw [phase_far (warp_ends a b ht), clockPhase_ends ht, ← add_smul, sub_add_cancel,
        one_smul, twoCircles_base]
  obtain ⟨F, hF, hF₀, hF₁⟩ :=
    (isLoopFamily_reparam a b).exists_trans (isLoopFamily_step a b) fun t => by simp
  obtain ⟨G, hG, hG₀, hG₁⟩ := (isLoopFamily_circles a b).exists_trans hD fun t => by simp
  obtain ⟨H, hH, hH₀, hH₁⟩ := hF.exists_trans hG fun t => by simp [hF₁, hG₀]
  exact ⟨H, hH, fun t => by simp [hH₀, hF₀, fingerLoop],
    fun t => by simp [hH₁, hG₁, twoCircles_clockPhase]⟩

end Canon.YGraphModel
