/-
The standard staircase and the standard smoothing in the plane.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneBand

/-!
# The standard staircase and the standard smoothing in the plane

The standard staircase `stair 8 1 (1/16)` of the plane is the standard `0`-smoothing of a
crossing seen in the plane model: modulo the lattice it sweeps out the region
`Skein.KCF.planeBand Skein.zeroSmoothing`, which in the windows is the picture
`Skein.zeroSmoothing` read in the window coordinates, and off the windows is the pair of the
strips of half-width `1/32` along the two lines.

## Main results

* `Skein.KCF.stair_mem_planeBand`: the standard staircase lies in the plane picture of the
  smoothing.
* `Skein.KCF.exists_stair_sub_mem_lattice`: modulo the lattice it sweeps out the whole picture.
* `Skein.KCF.exists_nhds_stair_cases`: locally in the lengthwise variable, the cross-sections
  of the staircase lie in one window, or in one of the two strips away from the centre of the
  window.
-/

open Set
open scoped Topology

noncomputable section

namespace Skein.KCF

open Skein.Punctured

/-! ### The distance from the half-integers -/

/-- A number `m + 1/2 + c` with `δ < c < 1 - δ` is at distance more than `δ` from the
half-integers. -/
theorem lt_abs_offHalf (m : ℤ) {y c δ : ℝ} (hy : y = m + 1 / 2 + c) (h1 : δ < c)
    (h2 : c < 1 - δ) : δ < |offHalf y| := by
  have e : offHalf y = c - ((round (y - 1 / 2) - m : ℤ) : ℝ) := by
    simp only [offHalf]
    push_cast
    linarith
  rw [e]
  rcases le_or_gt (round (y - 1 / 2) - m) 0 with hj | hj
  · have hj' : ((round (y - 1 / 2) - m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hj
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have hj' : (1 : ℝ) ≤ ((round (y - 1 / 2) - m : ℤ) : ℝ) := by exact_mod_cast hj
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-! ### The standard staircase near the integers -/

/-- The standard staircase near an odd integer `2 n + 1` of the coordinate `u = 2 s + 1`, in
the coordinates centred at the centre `(n + 1/2, n + 1/2)` of a window. -/
theorem stair_of_odd (n : ℤ) {p : ℝ × ℝ} {w : ℝ} (hw : w = 2 * p.1 + 1 - (2 * n + 1))
    (h : |w| ≤ 3 / 4) :
    (stair 8 1 (1 / 16) p).1 = n + 1 / 2 + (w - roundAbs 8 w - p.2 / 16) / 2 ∧
      (stair 8 1 (1 / 16) p).2 = n + 1 / 2 + (w + roundAbs 8 w + p.2 / 16) / 2 := by
  subst hw
  have hK := stairProfile_of_odd (ν := 8) (by norm_num) n h
  simp only [stair, stairMix_one, hK]
  constructor <;> ring

/-- The standard staircase near an even integer `2 n` of the coordinate `u = 2 s + 1`, in the
coordinates centred at the centre `(n - 1/2, n + 1/2)` of a window. -/
theorem stair_of_even (n : ℤ) {p : ℝ × ℝ} {w : ℝ} (hw : w = 2 * p.1 + 1 - 2 * n)
    (h : |w| ≤ 3 / 4) :
    (stair 8 1 (1 / 16) p).1 = ((n - 1 : ℤ) : ℝ) + 1 / 2 + (w + roundAbs 8 w - p.2 / 16) / 2 ∧
      (stair 8 1 (1 / 16) p).2 = n + 1 / 2 + (w - roundAbs 8 w + p.2 / 16) / 2 := by
  subst hw
  have hK := stairProfile_of_even (ν := 8) (by norm_num) n h
  simp only [stair, stairMix_one, hK]
  push_cast
  constructor <;> ring

/-! ### The corner in the window coordinates -/

/-- A point of the plane `Z = 0` of the ball is a point of the standard `0`-smoothing if and
only if its first two coordinates satisfy the inequality of the smoothing. -/
theorem toLp_mem_zeroSmoothing_iff {X Y : ℝ} :
    (!₂[X, Y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ zeroSmoothing ↔
      |(|Y - X|) - smoothAbs (X + Y)| ≤ 1 / 2 := by
  simp [zeroSmoothing]

/-- Near the corner, `|w| < 9/32`, the point with the coordinates `(w - R - η) / 2`,
`(w + R + η) / 2`, `R = roundAbs 8 w`, `|η| ≤ 1/16`, lies in the window. -/
theorem stairCorner_window {w η : ℝ} (hw : |w| < 9 / 32) (hη : |η| ≤ 1 / 16) :
    |(w - roundAbs 8 w - η) / 2| ≤ 5 / 16 ∧ |(w + roundAbs 8 w + η) / 2| ≤ 5 / 16 := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hη' := abs_le.1 hη
  have hw' := abs_lt.1 hw
  have hR1 : |w| ≤ roundAbs 8 w := abs_le_roundAbs h8 w
  have hR2 : roundAbs 8 w ≤ |w| + 1 / 8 := roundAbs_le h8 w
  rcases lt_or_ge |w| (3 / 16) with h3 | h3
  · have hw3 := abs_lt.1 h3
    constructor <;> rw [abs_le] <;> constructor <;> linarith [neg_abs_le w, le_abs_self w]
  · rw [roundAbs_eq_abs h8 (by linarith)]
    constructor <;> rw [abs_le] <;> constructor <;> linarith [neg_abs_le w, le_abs_self w]

/-- On the straight part `3/16 ≤ w` the coordinates `(w - R - η) / 2`, `(w + R + η) / 2`,
`R = roundAbs 8 w`, are `-η / 2` and `w + η / 2`. -/
theorem stairCorner_of_pos {w : ℝ} (η : ℝ) (hw : 3 / 16 ≤ w) :
    (w - roundAbs 8 w - η) / 2 = -η / 2 ∧ (w + roundAbs 8 w + η) / 2 = w + η / 2 := by
  have hw0 : |w| = w := abs_of_nonneg (by linarith)
  rw [roundAbs_eq_abs (by norm_num) (by rw [hw0]; linarith), hw0]
  constructor <;> ring

/-- On the straight part `w ≤ -3/16` the coordinates `(w - R - η) / 2`, `(w + R + η) / 2`,
`R = roundAbs 8 w`, are `w - η / 2` and `η / 2`. -/
theorem stairCorner_of_neg {w : ℝ} (η : ℝ) (hw : w ≤ -(3 / 16)) :
    (w - roundAbs 8 w - η) / 2 = w - η / 2 ∧ (w + roundAbs 8 w + η) / 2 = η / 2 := by
  have hw0 : |w| = -w := abs_of_nonpos (by linarith)
  rw [roundAbs_eq_abs (by norm_num) (by rw [hw0]; linarith), hw0]
  constructor <;> ring

/-- **The corner of the standard staircase.**  The point with the coordinates
`(w - R - η) / 2`, `(w + R + η) / 2` about the centre of a window, `R = roundAbs 8 w`,
`|w| ≤ 1/2`, `|η| ≤ 1/16`, lies in the window and satisfies there the inequality of the standard
`0`-smoothing in the window coordinates, or lies off the window on one of the two strips of
half-width `1/32`. -/
theorem stairCorner_cases {w η : ℝ} (hw : |w| ≤ 1 / 2) (hη : |η| ≤ 1 / 16) {x y : ℝ}
    (m₁ m₂ : ℤ) (hx : x = m₁ + 1 / 2 + (w - roundAbs 8 w - η) / 2)
    (hy : y = m₂ + 1 / 2 + (w + roundAbs 8 w + η) / 2) :
    (|offHalf x| ≤ 5 / 16 ∧ |offHalf y| ≤ 5 / 16 ∧
        |(|8 * offHalf y - 8 * offHalf x|) - smoothAbs (8 * offHalf x + 8 * offHalf y)| ≤
          1 / 2) ∨
      (5 / 16 < |offHalf x| ∧ |offHalf y| ≤ 1 / 32) ∨
      (5 / 16 < |offHalf y| ∧ |offHalf x| ≤ 1 / 32) := by
  have hη' := abs_le.1 hη
  have hw' := abs_le.1 hw
  -- in the window the inequality of the smoothing holds
  have window : |(w - roundAbs 8 w - η) / 2| ≤ 5 / 16 →
      |(w + roundAbs 8 w + η) / 2| ≤ 5 / 16 →
      |offHalf x| ≤ 5 / 16 ∧ |offHalf y| ≤ 5 / 16 ∧
        |(|8 * offHalf y - 8 * offHalf x|) - smoothAbs (8 * offHalf x + 8 * offHalf y)| ≤
          1 / 2 := by
    intro ha hc
    have ex := offHalf_eq m₁ hx (lt_of_le_of_lt ha (by norm_num))
    have ey := offHalf_eq m₂ hy (lt_of_le_of_lt hc (by norm_num))
    refine ⟨by rwa [ex], by rwa [ey], ?_⟩
    have hR8 : smoothAbs (8 * w) = 8 * roundAbs 8 w := by
      rw [roundAbs]
      ring
    have e1 : 8 * offHalf x + 8 * offHalf y = 8 * w := by rw [ex, ey]; ring
    have e2 : 8 * offHalf y - 8 * offHalf x = 8 * roundAbs 8 w + 8 * η := by rw [ex, ey]; ring
    have h1 := one_le_smoothAbs (8 * w)
    rw [e1, e2, hR8, abs_of_pos (show (0 : ℝ) < 8 * roundAbs 8 w + 8 * η by linarith), abs_le]
    constructor <;> linarith
  rcases lt_or_ge |w| (3 / 16) with h3 | h3
  · -- near the corner
    obtain ⟨ha, hc⟩ := stairCorner_window (lt_trans h3 (by norm_num)) hη
    exact Or.inl (window ha hc)
  · rcases le_abs'.1 h3 with hneg | hpos
    · -- the straight part along the first line
      obtain ⟨ea, ec⟩ := stairCorner_of_neg η hneg
      rcases le_or_gt (-(5 / 16)) (w - η / 2) with h5 | h5
      · refine Or.inl (window ?_ ?_)
        · rw [ea, abs_le]
          constructor <;> linarith
        · rw [ec, abs_le]
          constructor <;> linarith
      · refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · refine lt_abs_offHalf (m₁ - 1) (c := w - η / 2 + 1) ?_ (by linarith) (by linarith)
          rw [hx, ea]
          push_cast
          ring
        · rw [ec] at hy
          rw [offHalf_eq m₂ hy (by rw [abs_lt]; constructor <;> linarith), abs_le]
          constructor <;> linarith
    · -- the straight part along the second line
      obtain ⟨ea, ec⟩ := stairCorner_of_pos η hpos
      rcases le_or_gt (w + η / 2) (5 / 16) with h5 | h5
      · refine Or.inl (window ?_ ?_)
        · rw [ea, abs_le]
          constructor <;> linarith
        · rw [ec, abs_le]
          constructor <;> linarith
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · refine lt_abs_offHalf m₂ (c := w + η / 2) ?_ (by linarith) (by linarith)
          rw [hy, ec]
        · rw [ea] at hx
          rw [offHalf_eq m₁ hx (by rw [abs_lt]; constructor <;> linarith), abs_le]
          constructor <;> linarith

/-- **The standard staircase lies in the plane picture of the standard `0`-smoothing.** -/
theorem stair_mem_planeBand {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    stair 8 1 (1 / 16) p ∈ planeBand zeroSmoothing := by
  have hη : |p.2 / 16| ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
    linarith
  have hη' : |-(p.2 / 16)| ≤ 1 / 16 := by rwa [abs_neg]
  rcases exists_odd_or_even (2 * p.1 + 1) with ⟨n, hn⟩ | ⟨n, hn⟩
  · obtain ⟨ex, ey⟩ := stair_of_odd n rfl (hn.trans (by norm_num))
    rcases stairCorner_cases hn hη n n ex ey with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl ⟨h1, h2, toLp_mem_zeroSmoothing_iff.2 h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · obtain ⟨ex, ey⟩ := stair_of_even n rfl (hn.trans (by norm_num))
    rcases stairCorner_cases hn hη' n (n - 1) (x := (stair 8 1 (1 / 16) p).2)
      (y := (stair 8 1 (1 / 16) p).1) (by rw [ey]; ring) (by rw [ex]; ring) with
      ⟨h1, h2, h3⟩ | h | h
    · refine Or.inl ⟨h2, h1, toLp_mem_zeroSmoothing_iff.2 ?_⟩
      rwa [abs_sub_comm (8 * offHalf (stair 8 1 (1 / 16) p).1), add_comm] at h3
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-! ### The standard staircase sweeps out the picture -/

/-- The inequality of the plane picture of the standard `0`-smoothing in the coordinates about
the centre of a window: on the window it is the inequality of the smoothing, and on the strips
off the window it holds because there the rounded absolute value is the absolute value. -/
theorem abs_abs_sub_sub_roundAbs_le {x' y' : ℝ}
    (h : (|x'| ≤ 5 / 16 ∧ |y'| ≤ 5 / 16 ∧
        |(|8 * y' - 8 * x'|) - smoothAbs (8 * x' + 8 * y')| ≤ 1 / 2) ∨
      (5 / 16 < |x'| ∧ |y'| ≤ 1 / 32) ∨ (5 / 16 < |y'| ∧ |x'| ≤ 1 / 32))
    (hx : |x'| ≤ 1 / 2) (hy : |y'| ≤ 1 / 2) :
    |x' + y'| ≤ 3 / 4 ∧ |(|y' - x'|) - roundAbs 8 (x' + y')| ≤ 1 / 16 := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hx2 := abs_le.1 hx
  have hy2 := abs_le.1 hy
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(abs_add_le _ _).trans (by linarith), ?_⟩
    have e1 : roundAbs 8 (x' + y') = smoothAbs (8 * x' + 8 * y') / 8 := by rw [roundAbs, mul_add]
    have e2 : |8 * y' - 8 * x'| = 8 * |y' - x'| := by rw [← mul_sub, abs_mul, abs_of_pos h8]
    rw [e2] at h3
    have h4 := abs_le.1 h3
    rw [e1, abs_le]
    constructor <;> linarith
  · have h2' := abs_le.1 h2
    rcases lt_abs.1 h1 with hpos | hneg
    · have e1 : |x' + y'| = x' + y' := abs_of_pos (by linarith)
      rw [roundAbs_eq_abs h8 (by rw [e1]; linarith), e1, abs_of_neg (show y' - x' < 0 by linarith),
        abs_le]
      refine ⟨by linarith, by linarith, by linarith⟩
    · have e1 : |x' + y'| = -(x' + y') := abs_of_neg (by linarith)
      rw [roundAbs_eq_abs h8 (by rw [e1]; linarith), e1, abs_of_pos (show 0 < y' - x' by linarith),
        abs_le]
      refine ⟨by linarith, by linarith, by linarith⟩
  · have h2' := abs_le.1 h2
    rcases lt_abs.1 h1 with hpos | hneg
    · have e1 : |x' + y'| = x' + y' := abs_of_pos (by linarith)
      rw [roundAbs_eq_abs h8 (by rw [e1]; linarith), e1, abs_of_pos (show 0 < y' - x' by linarith),
        abs_le]
      refine ⟨by linarith, by linarith, by linarith⟩
    · have e1 : |x' + y'| = -(x' + y') := abs_of_neg (by linarith)
      rw [roundAbs_eq_abs h8 (by rw [e1]; linarith), e1, abs_of_neg (show y' - x' < 0 by linarith),
        abs_le]
      refine ⟨by linarith, by linarith, by linarith⟩

/-- **The standard staircase sweeps out the plane picture of the standard `0`-smoothing**
modulo the lattice. -/
theorem exists_stair_sub_mem_lattice {q : ℝ × ℝ} (hq : q ∈ planeBand zeroSmoothing) :
    ∃ p : ℝ × ℝ, |p.2| ≤ 1 ∧ stair 8 1 (1 / 16) p - q ∈ lattice := by
  have hq' : (|offHalf q.1| ≤ 5 / 16 ∧ |offHalf q.2| ≤ 5 / 16 ∧
        |(|8 * offHalf q.2 - 8 * offHalf q.1|) - smoothAbs (8 * offHalf q.1 + 8 * offHalf q.2)| ≤
          1 / 2) ∨
      (5 / 16 < |offHalf q.1| ∧ |offHalf q.2| ≤ 1 / 32) ∨
      (5 / 16 < |offHalf q.2| ∧ |offHalf q.1| ≤ 1 / 32) := by
    rcases hq with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl ⟨h1, h2, toLp_mem_zeroSmoothing_iff.1 h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨hw, hτ⟩ := abs_abs_sub_sub_roundAbs_le hq' (abs_offHalf_le _) (abs_offHalf_le _)
  have hlat : ∀ {p : ℝ × ℝ} {k l : ℤ}, (stair 8 1 (1 / 16) p).1 = k + 1 / 2 + offHalf q.1 →
      (stair 8 1 (1 / 16) p).2 = l + 1 / 2 + offHalf q.2 →
      stair 8 1 (1 / 16) p - q ∈ lattice := by
    intro p k l h1 h2
    refine Cover.mem_lattice_iff_exists.2
      ⟨k - round (q.1 - 1 / 2), l - round (q.2 - 1 / 2), ?_, ?_⟩
    · rw [Prod.fst_sub, h1]
      simp only [offHalf]
      push_cast
      ring
    · rw [Prod.snd_sub, h2]
      simp only [offHalf]
      push_cast
      ring
  have ht : |16 * (|offHalf q.2 - offHalf q.1| - roundAbs 8 (offHalf q.1 + offHalf q.2))| ≤ 1 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
    linarith
  rcases le_or_gt 0 (offHalf q.2 - offHalf q.1) with hpos | hneg
  · -- the arc through the window from the first line to the second
    refine ⟨((offHalf q.1 + offHalf q.2) / 2,
      16 * (|offHalf q.2 - offHalf q.1| - roundAbs 8 (offHalf q.1 + offHalf q.2))), ht, ?_⟩
    obtain ⟨ex, ey⟩ := stair_of_odd 0 (p := ((offHalf q.1 + offHalf q.2) / 2,
      16 * (|offHalf q.2 - offHalf q.1| - roundAbs 8 (offHalf q.1 + offHalf q.2))))
      (w := offHalf q.1 + offHalf q.2) (by push_cast; ring) hw
    rw [abs_of_nonneg hpos] at ex ey ⊢
    refine hlat (k := 0) (l := 0) ?_ ?_
    · rw [ex]
      dsimp only
      push_cast
      ring
    · rw [ey]
      dsimp only
      push_cast
      ring
  · -- the other arc
    refine ⟨((offHalf q.1 + offHalf q.2 - 1) / 2,
      -(16 * (|offHalf q.2 - offHalf q.1| - roundAbs 8 (offHalf q.1 + offHalf q.2)))),
      by rwa [abs_neg], ?_⟩
    obtain ⟨ex, ey⟩ := stair_of_even 0 (p := ((offHalf q.1 + offHalf q.2 - 1) / 2,
      -(16 * (|offHalf q.2 - offHalf q.1| - roundAbs 8 (offHalf q.1 + offHalf q.2)))))
      (w := offHalf q.1 + offHalf q.2) (by push_cast; ring) hw
    rw [abs_of_neg hneg] at ex ey ⊢
    refine hlat (k := -1) (l := 0) ?_ ?_
    · rw [ex]
      dsimp only
      push_cast
      ring
    · rw [ey]
      dsimp only
      push_cast
      ring

/-! ### The cross-sections of the standard staircase -/

/-- **The cross-sections of the standard staircase, locally.**  Every lengthwise parameter has a
neighbourhood over which all the cross-sections of the standard staircase lie in the same
window, or all lie on the same strip along the first line at distance at least `1/8` from the
centres of the windows, or all lie on the same strip along the second line at distance at least
`1/8` from the centres of the windows. -/
theorem exists_nhds_stair_cases (s₀ : ℝ) : ∃ U ∈ 𝓝 s₀,
    (∃ kx ky : ℤ, ∀ s ∈ U, ∀ t : ℝ, |t| ≤ 1 →
      |(stair 8 1 (1 / 16) (s, t)).1 - 1 / 2 - kx| ≤ 5 / 16 ∧
        |(stair 8 1 (1 / 16) (s, t)).2 - 1 / 2 - ky| ≤ 5 / 16) ∨
    (∃ ky : ℤ, ∀ s ∈ U, ∀ t : ℝ, |t| ≤ 1 →
      1 / 8 ≤ |offHalf (stair 8 1 (1 / 16) (s, t)).1| ∧
        |(stair 8 1 (1 / 16) (s, t)).2 - 1 / 2 - ky| ≤ 1 / 32) ∨
    (∃ kx : ℤ, ∀ s ∈ U, ∀ t : ℝ, |t| ≤ 1 →
      |(stair 8 1 (1 / 16) (s, t)).1 - 1 / 2 - kx| ≤ 1 / 32 ∧
        1 / 8 ≤ |offHalf (stair 8 1 (1 / 16) (s, t)).2|) := by
  have hη : ∀ {t : ℝ}, |t| ≤ 1 → -(1 / 16) ≤ t / 16 ∧ t / 16 ≤ 1 / 16 := fun {t} ht => by
    have ht' := abs_le.1 ht
    constructor <;> linarith
  have hη' : ∀ {t : ℝ}, |t| ≤ 1 → |t / 16| ≤ 1 / 16 := fun ht => abs_le.2 (hη ht)
  have hη'' : ∀ {t : ℝ}, |t| ≤ 1 → |-(t / 16)| ≤ 1 / 16 := fun ht => by
    rw [abs_neg]
    exact hη' ht
  rcases exists_odd_or_even (2 * s₀ + 1) with ⟨n, hn⟩ | ⟨n, hn⟩
  · -- near an odd integer
    have hodd : Continuous fun s : ℝ => 2 * s + 1 - (2 * (n : ℝ) + 1) := by fun_prop
    rcases lt_or_ge |2 * s₀ + 1 - (2 * n + 1)| (9 / 32) with h9 | h9
    · refine ⟨{s | |2 * s + 1 - (2 * n + 1)| < 9 / 32},
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds h9, Or.inl ⟨n, n, fun s hs t ht => ?_⟩⟩
      have hs' : |2 * s + 1 - (2 * n + 1)| < 9 / 32 := hs
      obtain ⟨ex, ey⟩ := stair_of_odd n (p := (s, t)) rfl (hs'.le.trans (by norm_num))
      obtain ⟨ha, hc⟩ := stairCorner_window hs' (hη' ht)
      rw [ex, ey]
      constructor
      · convert ha using 2
        ring
      · convert hc using 2
        ring
    · rcases le_abs'.1 h9 with hneg | hpos
      · refine ⟨(fun s : ℝ => 2 * s + 1 - (2 * (n : ℝ) + 1)) ⁻¹' Ioo (-(3 / 4)) (-(3 / 16)),
          (isOpen_Ioo.preimage hodd).mem_nhds ⟨by linarith [(abs_le.1 hn).1], by linarith⟩,
          Or.inr (Or.inl ⟨n, fun s hs t ht => ?_⟩)⟩
        have hs' : -(3 / 4) < 2 * s + 1 - (2 * n + 1) ∧ 2 * s + 1 - (2 * n + 1) < -(3 / 16) := hs
        obtain ⟨ex, ey⟩ := stair_of_odd n (p := (s, t)) rfl
          (abs_le.2 ⟨hs'.1.le, by linarith [hs'.2]⟩)
        obtain ⟨ea, ec⟩ := stairCorner_of_neg (t / 16) hs'.2.le
        rw [ea] at ex
        rw [ec] at ey
        have ht' := hη ht
        constructor
        · refine (lt_abs_offHalf (n - 1) (c := 2 * s + 1 - (2 * n + 1) - t / 16 / 2 + 1) ?_
            (by linarith [hs'.1]) (by linarith [hs'.2])).le
          rw [ex]
          push_cast
          ring
        · rw [ey, abs_le]
          constructor <;> linarith
      · refine ⟨(fun s : ℝ => 2 * s + 1 - (2 * (n : ℝ) + 1)) ⁻¹' Ioo (3 / 16) (3 / 4),
          (isOpen_Ioo.preimage hodd).mem_nhds ⟨by linarith, by linarith [(abs_le.1 hn).2]⟩,
          Or.inr (Or.inr ⟨n, fun s hs t ht => ?_⟩)⟩
        have hs' : 3 / 16 < 2 * s + 1 - (2 * n + 1) ∧ 2 * s + 1 - (2 * n + 1) < 3 / 4 := hs
        obtain ⟨ex, ey⟩ := stair_of_odd n (p := (s, t)) rfl
          (abs_le.2 ⟨by linarith [hs'.1], hs'.2.le⟩)
        obtain ⟨ea, ec⟩ := stairCorner_of_pos (t / 16) hs'.1.le
        rw [ea] at ex
        rw [ec] at ey
        have ht' := hη ht
        constructor
        · rw [ex, abs_le]
          constructor <;> linarith
        · exact (lt_abs_offHalf n ey (by linarith [hs'.1]) (by linarith [hs'.2])).le
  · -- near an even integer
    have heven : Continuous fun s : ℝ => 2 * s + 1 - 2 * (n : ℝ) := by fun_prop
    rcases lt_or_ge |2 * s₀ + 1 - 2 * n| (9 / 32) with h9 | h9
    · refine ⟨{s | |2 * s + 1 - 2 * n| < 9 / 32},
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds h9,
        Or.inl ⟨n - 1, n, fun s hs t ht => ?_⟩⟩
      have hs' : |2 * s + 1 - 2 * n| < 9 / 32 := hs
      obtain ⟨ex, ey⟩ := stair_of_even n (p := (s, t)) rfl (hs'.le.trans (by norm_num))
      obtain ⟨ha, hc⟩ := stairCorner_window hs' (hη'' ht)
      rw [ex, ey]
      constructor
      · convert hc using 2
        ring
      · convert ha using 2
        ring
    · rcases le_abs'.1 h9 with hneg | hpos
      · refine ⟨(fun s : ℝ => 2 * s + 1 - 2 * (n : ℝ)) ⁻¹' Ioo (-(3 / 4)) (-(3 / 16)),
          (isOpen_Ioo.preimage heven).mem_nhds ⟨by linarith [(abs_le.1 hn).1], by linarith⟩,
          Or.inr (Or.inr ⟨n - 1, fun s hs t ht => ?_⟩)⟩
        have hs' : -(3 / 4) < 2 * s + 1 - 2 * n ∧ 2 * s + 1 - 2 * n < -(3 / 16) := hs
        obtain ⟨ex, ey⟩ := stair_of_even n (p := (s, t)) rfl
          (abs_le.2 ⟨hs'.1.le, by linarith [hs'.2]⟩)
        obtain ⟨ea, ec⟩ := stairCorner_of_neg (-(t / 16)) hs'.2.le
        have ex' : (stair 8 1 (1 / 16) (s, t)).1 = ((n - 1 : ℤ) : ℝ) + 1 / 2 + -(t / 16) / 2 := by
          rw [ex, ← ec]
          ring
        have ey' : (stair 8 1 (1 / 16) (s, t)).2 =
            ((n - 1 : ℤ) : ℝ) + 1 / 2 + (2 * s + 1 - 2 * n + t / 16 / 2 + 1) := by
          rw [ey]
          have := ea
          push_cast
          linarith
        have ht' := hη ht
        constructor
        · rw [ex', abs_le]
          constructor <;> linarith
        · exact (lt_abs_offHalf (n - 1) ey' (by linarith [hs'.1]) (by linarith [hs'.2])).le
      · refine ⟨(fun s : ℝ => 2 * s + 1 - 2 * (n : ℝ)) ⁻¹' Ioo (3 / 16) (3 / 4),
          (isOpen_Ioo.preimage heven).mem_nhds ⟨by linarith, by linarith [(abs_le.1 hn).2]⟩,
          Or.inr (Or.inl ⟨n, fun s hs t ht => ?_⟩)⟩
        have hs' : 3 / 16 < 2 * s + 1 - 2 * n ∧ 2 * s + 1 - 2 * n < 3 / 4 := hs
        obtain ⟨ex, ey⟩ := stair_of_even n (p := (s, t)) rfl
          (abs_le.2 ⟨by linarith [hs'.1], hs'.2.le⟩)
        obtain ⟨ea, ec⟩ := stairCorner_of_pos (-(t / 16)) hs'.1.le
        have ex' : (stair 8 1 (1 / 16) (s, t)).1 =
            ((n - 1 : ℤ) : ℝ) + 1 / 2 + (2 * s + 1 - 2 * n - t / 16 / 2) := by
          rw [ex]
          have := ec
          linarith
        have ey' : (stair 8 1 (1 / 16) (s, t)).2 = n + 1 / 2 + t / 16 / 2 := by
          rw [ey]
          have := ea
          linarith
        have ht' := hη ht
        constructor
        · exact (lt_abs_offHalf (n - 1) ex' (by linarith [hs'.1]) (by linarith [hs'.2])).le
        · rw [ey', abs_le]
          constructor <;> linarith

end Skein.KCF
