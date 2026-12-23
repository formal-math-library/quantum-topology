/-
The two profiles of the flip of a marked corner.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Bigon
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profiles of the flip of a marked corner

The marked corner at a vertex of a marked diagram is replaced by the opposite corner by four
second moves, performed in a vertex frame.  The diagrams in between are grafts of two explicit
profiles:

* `Diagram.profileOne` vanishes for `X ≤ 3 / 4`, is `2 * X - 1` on `[7 / 8, 9 / 8]`, is `3` on
  `[5 / 4, 7 / 2]` and vanishes for `4 ≤ X`; its graph meets the diagonal exactly over `0`, `1`
  and `3`;
* `Diagram.profileTwo` vanishes for `X ≤ -3 / 2`, is `3` on `[-1, 7 / 2]` and vanishes for
  `4 ≤ X`; its graph meets the diagonal exactly over `3`.

The moves take place in the round discs of radius `5 / 2` around `(5 / 2, 3 / 2)` and around
`(0, 3 / 2)`, which meet the graphs over `[1 / 2, 9 / 2]` and over `[-2, 2]`.

## Main results

* `Diagram.isProfile_profileOne`, `Diagram.isProfile_profileTwo`: the two functions are profiles.
* `Diagram.profileOne_eq_self_iff`, `Diagram.profileTwo_eq_self_iff`: where their graphs meet
  the diagonal.
* `Diagram.isDiscFor_right`, `Diagram.isDiscFor_left`: the two discs.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Diagram

/-- A smooth step: a smooth function with values in `[0, 1]` which vanishes for `X ≤ a` and is
`1` for `b ≤ X`, when `a < b`. -/
def smoothStep (a b X : ℝ) : ℝ := Real.smoothTransition ((X - a) / (b - a))

/-- The smooth step vanishes on the left. -/
theorem smoothStep_of_le {a b X : ℝ} (hab : a < b) (h : X ≤ a) : smoothStep a b X = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The smooth step is `1` on the right. -/
theorem smoothStep_of_ge {a b X : ℝ} (hab : a < b) (h : b ≤ X) : smoothStep a b X = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The smooth step is nonnegative. -/
theorem smoothStep_nonneg (a b X : ℝ) : 0 ≤ smoothStep a b X :=
  Real.smoothTransition.nonneg _

/-- The smooth step is at most `1`. -/
theorem smoothStep_le_one (a b X : ℝ) : smoothStep a b X ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The smooth step is smooth. -/
theorem contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

/-! ### The first profile -/

/-- The first profile of the flip: zero up to `3 / 4`, the line `2 * X - 1` on `[7 / 8, 9 / 8]`,
the constant `3` on `[5 / 4, 7 / 2]`, zero from `4` on. -/
def profileOne (X : ℝ) : ℝ :=
  (1 - smoothStep (9 / 8) (5 / 4) X) * (smoothStep (3 / 4) (7 / 8) X * (2 * X - 1)) +
    3 * smoothStep (9 / 8) (5 / 4) X - 3 * smoothStep (7 / 2) 4 X

/-- The first profile vanishes on the left. -/
theorem profileOne_of_le {X : ℝ} (h : X ≤ 3 / 4) : profileOne X = 0 := by
  unfold profileOne
  rw [smoothStep_of_le (by norm_num) (show X ≤ 9 / 8 by linarith),
    smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (show X ≤ 7 / 2 by linarith)]
  ring

/-- The first profile is a line of slope `2` around `1`. -/
theorem profileOne_of_mem_Icc_mid {X : ℝ} (h1 : 7 / 8 ≤ X) (h2 : X ≤ 9 / 8) :
    profileOne X = 2 * X - 1 := by
  unfold profileOne
  rw [smoothStep_of_le (by norm_num) h2, smoothStep_of_ge (by norm_num) h1,
    smoothStep_of_le (by norm_num) (show X ≤ 7 / 2 by linarith)]
  ring

/-- The first profile is constant on a long interval. -/
theorem profileOne_of_mem_Icc {X : ℝ} (h1 : 5 / 4 ≤ X) (h2 : X ≤ 7 / 2) : profileOne X = 3 := by
  unfold profileOne
  rw [smoothStep_of_ge (by norm_num) h1, smoothStep_of_le (by norm_num) h2]
  ring

/-- The first profile vanishes on the right. -/
theorem profileOne_of_ge {X : ℝ} (h : 4 ≤ X) : profileOne X = 0 := by
  unfold profileOne
  rw [smoothStep_of_ge (by norm_num) (show 5 / 4 ≤ X by linarith),
    smoothStep_of_ge (by norm_num) h]
  ring

/-- The first profile is nonnegative. -/
theorem profileOne_nonneg (X : ℝ) : 0 ≤ profileOne X := by
  rcases le_or_gt X (3 / 4) with h1 | h1
  · rw [profileOne_of_le h1]
  rcases le_or_gt X (5 / 4) with h2 | h2
  · unfold profileOne
    rw [smoothStep_of_le (by norm_num) (show X ≤ 7 / 2 by linarith)]
    have h3 := smoothStep_nonneg (9 / 8) (5 / 4) X
    have h4 := smoothStep_le_one (9 / 8) (5 / 4) X
    have h5 := smoothStep_nonneg (3 / 4) (7 / 8) X
    have h6 : 0 ≤ smoothStep (3 / 4) (7 / 8) X * (2 * X - 1) := mul_nonneg h5 (by linarith)
    have h7 : 0 ≤ (1 - smoothStep (9 / 8) (5 / 4) X) *
        (smoothStep (3 / 4) (7 / 8) X * (2 * X - 1)) := mul_nonneg (by linarith) h6
    linarith
  · unfold profileOne
    rw [smoothStep_of_ge (by norm_num) h2.le]
    have h3 := smoothStep_le_one (7 / 2) 4 X
    linarith

/-- The first profile is at most `3`. -/
theorem profileOne_le_three (X : ℝ) : profileOne X ≤ 3 := by
  rcases le_or_gt X (3 / 4) with h1 | h1
  · rw [profileOne_of_le h1]
    norm_num
  rcases le_or_gt X (5 / 4) with h2 | h2
  · unfold profileOne
    rw [smoothStep_of_le (by norm_num) (show X ≤ 7 / 2 by linarith)]
    have h3 := smoothStep_nonneg (9 / 8) (5 / 4) X
    have h4 := smoothStep_le_one (9 / 8) (5 / 4) X
    have h5 := smoothStep_nonneg (3 / 4) (7 / 8) X
    have h5' := smoothStep_le_one (3 / 4) (7 / 8) X
    have h6 : smoothStep (3 / 4) (7 / 8) X * (2 * X - 1) ≤ 1 * (3 / 2) :=
      mul_le_mul h5' (by linarith) (by linarith) zero_le_one
    have h7 : (1 - smoothStep (9 / 8) (5 / 4) X) *
        (smoothStep (3 / 4) (7 / 8) X * (2 * X - 1)) ≤
        (1 - smoothStep (9 / 8) (5 / 4) X) * (1 * (3 / 2)) :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    linarith
  · unfold profileOne
    rw [smoothStep_of_ge (by norm_num) h2.le]
    have h3 := smoothStep_nonneg (7 / 2) 4 X
    linarith

/-- Between `3 / 4` and `7 / 8` the graph of the first profile lies below the diagonal. -/
theorem profileOne_lt {X : ℝ} (h1 : 3 / 4 < X) (h2 : X < 7 / 8) : profileOne X < X := by
  unfold profileOne
  rw [smoothStep_of_le (by norm_num) (show X ≤ 9 / 8 by linarith),
    smoothStep_of_le (by norm_num) (show X ≤ 7 / 2 by linarith)]
  have h5' := smoothStep_le_one (3 / 4) (7 / 8) X
  have h6 : smoothStep (3 / 4) (7 / 8) X * (2 * X - 1) ≤ 1 * (2 * X - 1) :=
    mul_le_mul_of_nonneg_right h5' (by linarith)
  linarith

/-- Between `9 / 8` and `5 / 4` the graph of the first profile lies above the diagonal. -/
theorem lt_profileOne {X : ℝ} (h1 : 9 / 8 < X) (h2 : X < 5 / 4) : X < profileOne X := by
  unfold profileOne
  rw [smoothStep_of_ge (by norm_num) (show 7 / 8 ≤ X by linarith),
    smoothStep_of_le (by norm_num) (show X ≤ 7 / 2 by linarith)]
  have h3 := smoothStep_nonneg (9 / 8) (5 / 4) X
  have h4 := smoothStep_le_one (9 / 8) (5 / 4) X
  nlinarith

/-- The graph of the first profile meets the diagonal exactly over `0`, `1` and `3`. -/
theorem profileOne_eq_self_iff (X : ℝ) : profileOne X = X ↔ X = 0 ∨ X = 1 ∨ X = 3 := by
  constructor
  · intro h
    rcases le_or_gt X (3 / 4) with h1 | h1
    · rw [profileOne_of_le h1] at h
      exact Or.inl h.symm
    rcases lt_or_ge X (7 / 8) with h2 | h2
    · exact absurd h (profileOne_lt h1 h2).ne
    rcases le_or_gt X (9 / 8) with h3 | h3
    · rw [profileOne_of_mem_Icc_mid h2 h3] at h
      exact Or.inr (Or.inl (by linarith))
    rcases lt_or_ge X (5 / 4) with h4 | h4
    · exact absurd h (lt_profileOne h3 h4).ne'
    rcases le_or_gt X (7 / 2) with h5 | h5
    · rw [profileOne_of_mem_Icc h4 h5] at h
      exact Or.inr (Or.inr h.symm)
    · have h6 := profileOne_le_three X
      exact absurd h (by linarith : profileOne X < X).ne
  · rintro (rfl | rfl | rfl)
    · exact profileOne_of_le (by norm_num)
    · rw [profileOne_of_mem_Icc_mid (by norm_num) (by norm_num)]
      norm_num
    · exact profileOne_of_mem_Icc (by norm_num) (by norm_num)

/-- The slope of the first profile at `0`. -/
theorem deriv_profileOne_zero : deriv profileOne 0 = 0 := by
  have h : profileOne =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 3 / 4 by norm_num)] with X hX
    exact profileOne_of_le (le_of_lt hX)
  rw [h.deriv_eq]
  simp

/-- The slope of the first profile at `1`. -/
theorem deriv_profileOne_one : deriv profileOne 1 = 2 := by
  have h : profileOne =ᶠ[𝓝 1] fun X => 2 * X - 1 := by
    filter_upwards [Ioo_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 9 / 8 by norm_num)] with X hX
    exact profileOne_of_mem_Icc_mid hX.1.le hX.2.le
  rw [h.deriv_eq]
  have h1 : HasDerivAt (fun X : ℝ => 2 * X - 1) (2 * 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).const_mul 2).sub_const 1
  rw [h1.deriv]
  norm_num

/-- The slope of the first profile at `3`. -/
theorem deriv_profileOne_three : deriv profileOne 3 = 0 := by
  have h : profileOne =ᶠ[𝓝 3] fun _ => 3 := by
    filter_upwards [Ioo_mem_nhds (show (5 / 4 : ℝ) < 3 by norm_num)
      (show (3 : ℝ) < 7 / 2 by norm_num)] with X hX
    exact profileOne_of_mem_Icc hX.1.le hX.2.le
  rw [h.deriv_eq]
  simp

/-- The first profile is a profile. -/
theorem isProfile_profileOne : IsProfile profileOne where
  contDiff := by
    have h1 := contDiff_smoothStep (9 / 8) (5 / 4)
    have h2 := contDiff_smoothStep (3 / 4) (7 / 8)
    have h3 := contDiff_smoothStep (7 / 2) 4
    unfold profileOne
    fun_prop
  eq_zero X hX := by
    rcases le_abs'.1 hX with h | h
    · exact profileOne_of_le (by linarith)
    · exact profileOne_of_ge (by linarith)
  abs_lt X := abs_lt.2 ⟨by linarith [profileOne_nonneg X], by linarith [profileOne_le_three X]⟩
  deriv_ne_one X hX := by
    rcases (profileOne_eq_self_iff X).1 hX with rfl | rfl | rfl
    · rw [deriv_profileOne_zero]
      norm_num
    · rw [deriv_profileOne_one]
      norm_num
    · rw [deriv_profileOne_three]
      norm_num

/-! ### The second profile -/

/-- The second profile of the flip: zero up to `-3 / 2`, the constant `3` on `[-1, 7 / 2]`, zero
from `4` on. -/
def profileTwo (X : ℝ) : ℝ :=
  3 * smoothStep (-3 / 2) (-1) X - 3 * smoothStep (7 / 2) 4 X

/-- The second profile vanishes on the left. -/
theorem profileTwo_of_le {X : ℝ} (h : X ≤ -3 / 2) : profileTwo X = 0 := by
  unfold profileTwo
  rw [smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (show X ≤ 7 / 2 by linarith)]
  ring

/-- The second profile is constant on a long interval. -/
theorem profileTwo_of_mem_Icc {X : ℝ} (h1 : -1 ≤ X) (h2 : X ≤ 7 / 2) : profileTwo X = 3 := by
  unfold profileTwo
  rw [smoothStep_of_ge (by norm_num) h1, smoothStep_of_le (by norm_num) h2]
  ring

/-- The second profile vanishes on the right. -/
theorem profileTwo_of_ge {X : ℝ} (h : 4 ≤ X) : profileTwo X = 0 := by
  unfold profileTwo
  rw [smoothStep_of_ge (by norm_num) (show -1 ≤ X by linarith), smoothStep_of_ge (by norm_num) h]
  ring

/-- The second profile is nonnegative. -/
theorem profileTwo_nonneg (X : ℝ) : 0 ≤ profileTwo X := by
  rcases le_or_gt X (7 / 2) with h1 | h1
  · unfold profileTwo
    rw [smoothStep_of_le (by norm_num) h1]
    have h3 := smoothStep_nonneg (-3 / 2) (-1) X
    linarith
  · unfold profileTwo
    rw [smoothStep_of_ge (by norm_num) (show -1 ≤ X by linarith)]
    have h3 := smoothStep_le_one (7 / 2) 4 X
    linarith

/-- The second profile is at most `3`. -/
theorem profileTwo_le_three (X : ℝ) : profileTwo X ≤ 3 := by
  unfold profileTwo
  have h3 := smoothStep_le_one (-3 / 2) (-1) X
  have h4 := smoothStep_nonneg (7 / 2) 4 X
  linarith

/-- The graph of the second profile meets the diagonal exactly over `3`. -/
theorem profileTwo_eq_self_iff (X : ℝ) : profileTwo X = X ↔ X = 3 := by
  constructor
  · intro h
    rcases lt_or_ge X (-1) with h1 | h1
    · have h2 := profileTwo_nonneg X
      linarith
    rcases le_or_gt X (7 / 2) with h5 | h5
    · rw [profileTwo_of_mem_Icc h1 h5] at h
      exact h.symm
    · have h6 := profileTwo_le_three X
      linarith
  · rintro rfl
    exact profileTwo_of_mem_Icc (by norm_num) (by norm_num)

/-- The slope of the second profile at `3`. -/
theorem deriv_profileTwo_three : deriv profileTwo 3 = 0 := by
  have h : profileTwo =ᶠ[𝓝 3] fun _ => 3 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 3 by norm_num)
      (show (3 : ℝ) < 7 / 2 by norm_num)] with X hX
    exact profileTwo_of_mem_Icc hX.1.le hX.2.le
  rw [h.deriv_eq]
  simp

/-- The second profile is a profile. -/
theorem isProfile_profileTwo : IsProfile profileTwo where
  contDiff := by
    have h1 := contDiff_smoothStep (-3 / 2) (-1)
    have h3 := contDiff_smoothStep (7 / 2) 4
    unfold profileTwo
    fun_prop
  eq_zero X hX := by
    rcases le_abs'.1 hX with h | h
    · exact profileTwo_of_le (by linarith)
    · exact profileTwo_of_ge (by linarith)
  abs_lt X := abs_lt.2 ⟨by linarith [profileTwo_nonneg X], by linarith [profileTwo_le_three X]⟩
  deriv_ne_one X hX := by
    rw [(profileTwo_eq_self_iff X).1 hX, deriv_profileTwo_three]
    norm_num

/-- The two profiles agree outside the interval from `-2` to `2`. -/
theorem profileOne_eq_profileTwo {X : ℝ} (h : X ∉ Ioo (-2 : ℝ) 2) :
    profileOne X = profileTwo X := by
  rcases le_or_gt X (-2) with h1 | h1
  · rw [profileOne_of_le (by linarith), profileTwo_of_le (by linarith)]
  · have h2 : 2 ≤ X := le_of_not_gt fun h2 => h ⟨h1, h2⟩
    unfold profileOne profileTwo
    rw [smoothStep_of_ge (by norm_num) (show 5 / 4 ≤ X by linarith),
      smoothStep_of_ge (by norm_num) (show -1 ≤ X by linarith)]
    ring

/-! ### The two discs -/

/-- A round disc of radius `5 / 2` around a point `(c₀, 3 / 2)` with `|c₀| ≤ 5 / 2` is adapted
to a function which takes values between `0` and `3` on `[c₀ - 2, c₀ + 2]` and the value `0` or
`3` at the other points within `5 / 2` of `c₀`: a right triangle with sides `3 / 2`, `2` and
`5 / 2`. -/
theorem isDiscFor_of_forall {G : ℝ → ℝ} {c₀ r : ℝ} (hc : |c₀| ≤ 5 / 2) (hr : 0 ≤ r)
    (hr2 : r ^ 2 = 25 / 8 - (c₀ - 3 / 2) ^ 2 / 4)
    (h1 : ∀ X, |X - c₀| ≤ 2 → 0 ≤ G X ∧ G X ≤ 3)
    (h2 : ∀ X, 2 < |X - c₀| → |X - c₀| ≤ 5 / 2 → G X = 0 ∨ G X = 3) :
    IsDiscFor G c₀ (3 / 2) (c₀ - 2) (c₀ + 2) ((c₀ + 3 / 2) / 2 - r) ((c₀ + 3 / 2) / 2 + r) where
  subset x y h := by
    have hc' := abs_le.1 hc
    have h3 : (x - c₀) ^ 2 ≤ (5 / 2) ^ 2 := by nlinarith [sq_nonneg (y - 3 / 2)]
    have h4 : (y - 3 / 2) ^ 2 ≤ (5 / 2) ^ 2 := by nlinarith [sq_nonneg (x - c₀)]
    have h5 := abs_le_of_sq_le_sq' h3 (by norm_num)
    have h6 := abs_le_of_sq_le_sq' h4 (by norm_num)
    exact ⟨abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩,
      abs_lt.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩⟩
  lt_fst := by linarith [(abs_le.1 hc).1]
  fst_lt := by linarith [(abs_le.1 hc).2]
  lt_snd := by
    have hc' := abs_le.1 hc
    have h3 : r < 2 := by nlinarith [sq_nonneg (c₀ - 3 / 2)]
    linarith
  snd_lt := by
    have hc' := abs_le.1 hc
    have h3 : r < 2 := by nlinarith [sq_nonneg (c₀ - 3 / 2)]
    linarith
  graph X _ := by
    constructor
    · intro h
      by_contra hX
      have h3 : 2 < |X - c₀| := by
        by_contra h3
        have h4 := abs_le.1 (not_lt.1 h3)
        exact hX ⟨by linarith [h4.1], by linarith [h4.2]⟩
      have h4 := sq_abs (X - c₀)
      have h5 := abs_nonneg (X - c₀)
      by_cases h6 : |X - c₀| ≤ 5 / 2
      · rcases h2 X h3 h6 with h7 | h7 <;> rw [h7] at h <;> nlinarith
      · have h7 := not_le.1 h6
        nlinarith [sq_nonneg (G X - 3 / 2)]
    · rintro ⟨h3, h4⟩
      have h5 : |X - c₀| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨h6, h7⟩ := h1 X h5
      have h8 : (X - c₀) ^ 2 ≤ 4 := by nlinarith
      have h9 : (G X - 3 / 2) ^ 2 ≤ 9 / 4 := by nlinarith
      linarith
  diagonal T _ := by
    have h3 : (T - c₀) ^ 2 + (T - 3 / 2) ^ 2 =
        2 * (T - (c₀ + 3 / 2) / 2) ^ 2 + (c₀ - 3 / 2) ^ 2 / 2 := by ring
    rw [h3]
    constructor
    · intro h
      have h4 : (T - (c₀ + 3 / 2) / 2) ^ 2 ≤ r ^ 2 := by
        rw [hr2]
        linarith
      have h5 := abs_le_of_sq_le_sq' h4 hr
      exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
    · rintro ⟨h4, h5⟩
      have h6 : (T - (c₀ + 3 / 2) / 2) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) (by linarith)
      rw [hr2] at h6
      linarith

/-- The round disc of radius `5 / 2` around `(5 / 2, 3 / 2)` is adapted to a function which
takes values between `0` and `3` on `[1 / 2, 9 / 2]` and vanishes outside. -/
theorem isDiscFor_right {G : ℝ → ℝ} (h1 : ∀ X, 1 / 2 ≤ X → X ≤ 9 / 2 → 0 ≤ G X ∧ G X ≤ 3)
    (h2 : ∀ X, X < 1 / 2 ∨ 9 / 2 < X → G X = 0) :
    IsDiscFor G (5 / 2) (3 / 2) (1 / 2) (9 / 2) (2 - √(23 / 8)) (2 + √(23 / 8)) := by
  have h := isDiscFor_of_forall (G := G) (c₀ := 5 / 2) (r := √(23 / 8))
    (by rw [abs_of_pos (by norm_num)]) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (fun X hX => h1 X (by linarith [(abs_le.1 hX).1]) (by linarith [(abs_le.1 hX).2]))
    (fun X hX _ => Or.inl (h2 X (by
      rcases lt_abs.1 hX with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith))))
  have e1 : (5 / 2 : ℝ) - 2 = 1 / 2 := by norm_num
  have e2 : (5 / 2 : ℝ) + 2 = 9 / 2 := by norm_num
  have e3 : ((5 / 2 : ℝ) + 3 / 2) / 2 = 2 := by norm_num
  rwa [e1, e2, e3] at h

/-- The round disc of radius `5 / 2` around `(0, 3 / 2)` is adapted to a function which takes
values between `0` and `3` on `[-2, 2]`, vanishes on the left of this interval and is `3` on the
right of it up to `5 / 2`. -/
theorem isDiscFor_left {G : ℝ → ℝ} (h1 : ∀ X, -2 ≤ X → X ≤ 2 → 0 ≤ G X ∧ G X ≤ 3)
    (h2 : ∀ X, X < -2 → G X = 0) (h3 : ∀ X, 2 < X → X ≤ 5 / 2 → G X = 3) :
    IsDiscFor G 0 (3 / 2) (-2) 2 (3 / 4 - √(41 / 16)) (3 / 4 + √(41 / 16)) := by
  have h := isDiscFor_of_forall (G := G) (c₀ := 0) (r := √(41 / 16))
    (by rw [abs_zero]; norm_num) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (fun X hX => h1 X (by linarith [(abs_le.1 hX).1]) (by linarith [(abs_le.1 hX).2]))
    (fun X hX hX' => by
      rcases lt_abs.1 hX with h | h
      · exact Or.inr (h3 X (by linarith) (by linarith [(abs_le.1 hX').2]))
      · exact Or.inl (h2 X (by linarith)))
  have e1 : (0 : ℝ) - 2 = -2 := by norm_num
  have e2 : (0 : ℝ) + 2 = 2 := by norm_num
  have e3 : ((0 : ℝ) + 3 / 2) / 2 = 3 / 4 := by norm_num
  rwa [e1, e2, e3] at h

/-- The disc on the right is adapted to the zero profile. -/
theorem isDiscFor_right_zero :
    IsDiscFor (fun _ => 0) (5 / 2) (3 / 2) (1 / 2) (9 / 2) (2 - √(23 / 8)) (2 + √(23 / 8)) :=
  isDiscFor_right (fun _ _ _ => ⟨le_rfl, by norm_num⟩) fun _ _ => rfl

/-- The disc on the right is adapted to the first profile. -/
theorem isDiscFor_right_profileOne :
    IsDiscFor profileOne (5 / 2) (3 / 2) (1 / 2) (9 / 2) (2 - √(23 / 8)) (2 + √(23 / 8)) :=
  isDiscFor_right (fun X _ _ => ⟨profileOne_nonneg X, profileOne_le_three X⟩) fun X h => by
    rcases h with h | h
    · exact profileOne_of_le (by linarith)
    · exact profileOne_of_ge (by linarith)

/-- The disc on the left is adapted to the first profile. -/
theorem isDiscFor_left_profileOne :
    IsDiscFor profileOne 0 (3 / 2) (-2) 2 (3 / 4 - √(41 / 16)) (3 / 4 + √(41 / 16)) :=
  isDiscFor_left (fun X _ _ => ⟨profileOne_nonneg X, profileOne_le_three X⟩)
    (fun X h => profileOne_of_le (by linarith))
    fun X h h' => profileOne_of_mem_Icc (by linarith) (by linarith)

/-- The disc on the left is adapted to the second profile. -/
theorem isDiscFor_left_profileTwo :
    IsDiscFor profileTwo 0 (3 / 2) (-2) 2 (3 / 4 - √(41 / 16)) (3 / 4 + √(41 / 16)) :=
  isDiscFor_left (fun X _ _ => ⟨profileTwo_nonneg X, profileTwo_le_three X⟩)
    (fun X h => profileTwo_of_le (by linarith))
    fun X h h' => profileTwo_of_mem_Icc (by linarith) (by linarith)

/-- The half-width of the interval over which the disc on the right meets the diagonal is
greater than `1`. -/
theorem one_lt_sqrt_right : 1 < √(23 / 8 : ℝ) := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- The half-width of the interval over which the disc on the left meets the diagonal is greater
than `3 / 4`. -/
theorem lt_sqrt_left : 3 / 4 < √(41 / 16 : ℝ) := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

end Diagram
