/-
The collars and the images of the two cells of the curl of the corner model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcWindow
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlPlan

/-!
# The collars and the images of the two cells of the curl of the corner model

The two cells of the curl of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel`) are the triangular charts over the plans
`Skein.KCF.curlPlanOne` and `Skein.KCF.curlPlanTwo` around the south-western and the
north-eastern corner of the cube, with the height `Skein.KCF.curlHeight`.  A point of the plane
has two coordinates `A`, `B` along the two directions of a plan around a corner; its *place* is
`B - A` and its *level* is `A + B - ε * smoothAbs ((B - A) / ε)`.  The plan sends the parameter
`(X, Y)` to the point of the level `-2 * Ω Y` at the place `lam * X + turnStep (X / 2) * P Y`:
the levels increase with `Y`, and on each level the place increases with `X`.  So the image of
the square `[-3, 3]²` is the region between two levels, cut on each level at its two ends.
Where `X ≤ -2` or `2 ≤ X` the plan is affine on the band of the levels near `0`: the two collars
of a cell are flat pieces of the arms of the standard crossing.

## Main results

* `Skein.KCF.curlCellOne_of_le`, `Skein.KCF.curlCellOne_of_ge`, `Skein.KCF.curlCellTwo_of_le`,
  `Skein.KCF.curlCellTwo_of_ge`: the collars of the two cells; `Skein.KCF.curlCellOne_entry`,
  `Skein.KCF.curlCellOne_exit`, `Skein.KCF.curlCellTwo_entry`, `Skein.KCF.curlCellTwo_exit`:
  the collars as affine pieces of the two bands of the standard crossing.
* `Skein.KCF.exists_cornerPlace_iff`, `Skein.KCF.exists_cornerPlace_lt_iff`: the places and
  levels of the points over the square of the parameters, and over the open square.
* `Skein.KCF.curlPlanOne_eq_iff`, `Skein.KCF.curlPlanTwo_eq_iff`: the plans of the two cells in
  terms of place and level.
* `Skein.KCF.mem_curlCellOne_image`, `Skein.KCF.mem_curlCellTwo_image`: the two cells in the
  cube; `Skein.KCF.mem_curlCellOne_image_open`, `Skein.KCF.mem_curlCellTwo_image_open`: the
  images of the open cube.
* `Skein.KCF.abs_snd_le_of_curlPlanOne_eq`, `Skein.KCF.abs_snd_le_of_curlPlanTwo_eq`: a plan
  point over a point of a cell has its parameters in the square.
* `Skein.KCF.curlCellOne_image_subset`, `Skein.KCF.curlCellTwo_image_subset`: the two cells lie
  in the cube.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The plan around a corner in the coordinates along its two directions -/

/-- The place of the point `cornerPlan v v' ε lam Ω P q` on its level: the difference `B - A` of
its coordinates along the directions `v'` and `v`. -/
def cornerPlace (lam : ℝ) (P : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  lam * q.1 + turnStep (q.1 / 2) * P q.2

/-- The two coordinates of a point of the plan around a corner, in terms of its place and of
its level. -/
theorem cornerCoords_iff {ε u w a b : ℝ} :
    (ε * smoothAbs (u / ε) - 2 * w - u) / 2 = a ∧ (ε * smoothAbs (u / ε) - 2 * w + u) / 2 = b ↔
      u = b - a ∧ -(2 * w) = a + b - ε * smoothAbs ((b - a) / ε) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u = b - a := by linarith
    refine ⟨hu, ?_⟩
    rw [← hu]
    linarith
  · rintro ⟨rfl, h2⟩
    constructor <;> linarith

/-- **The square of the parameters of a plan around a corner**, in terms of the place `d` and
of the level `L` of a point: the levels of the square are those between the levels of its two
sides, and on each level the places are those between the two ends of the level. -/
theorem exists_cornerPlace_iff {lam p₀ : ℝ} {Ω P : ℝ → ℝ} (hlam : 0 ≤ lam) (hΩc : Continuous Ω)
    (hΩm : Monotone Ω) (hP : ∀ Y ∈ Icc (-3 : ℝ) 3, P Y = p₀ + Ω Y) (hP0 : 0 ≤ p₀ + Ω (-3))
    {d L : ℝ} :
    (∃ q : ℝ × ℝ, |q.1| ≤ 3 ∧ |q.2| ≤ 3 ∧ cornerPlace lam P q = d ∧ -(2 * Ω q.2) = L) ↔
      -(2 * Ω 3) ≤ L ∧ L ≤ -(2 * Ω (-3)) ∧ |d| ≤ 3 * lam + p₀ - L / 2 := by
  constructor
  · rintro ⟨q, h1, h2, rfl, rfl⟩
    have hq2 := abs_le.1 h2
    have hm1 := hΩm hq2.1
    have hm2 := hΩm hq2.2
    have hPq : P q.2 = p₀ + Ω q.2 := hP _ ⟨hq2.1, hq2.2⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have hPnn : 0 ≤ P q.2 := by rw [hPq]; linarith
    have ht : |turnStep (q.1 / 2) * P q.2| ≤ P q.2 := by
      rw [abs_mul, abs_of_nonneg hPnn]
      exact mul_le_of_le_one_left hPnn (abs_turnStep_le _)
    have hl : |lam * q.1| ≤ 3 * lam := by
      rw [abs_mul, abs_of_nonneg hlam, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hlam
    calc |cornerPlace lam P q| ≤ |lam * q.1| + |turnStep (q.1 / 2) * P q.2| := abs_add_le _ _
      _ ≤ 3 * lam + P q.2 := add_le_add hl ht
      _ = 3 * lam + p₀ - -(2 * Ω q.2) / 2 := by rw [hPq]; ring
  · rintro ⟨hlo, hhi, hd⟩
    obtain ⟨Y, hY, hΩY⟩ : -L / 2 ∈ Ω '' Icc (-3 : ℝ) 3 :=
      intermediate_value_Icc (by norm_num) hΩc.continuousOn ⟨by linarith, by linarith⟩
    have hPY : P Y = p₀ + Ω Y := hP Y hY
    have hc : Continuous fun X : ℝ => lam * X + turnStep (X / 2) * P Y := by
      have h1 : Continuous turnStep := (hasDerivAt_turnStep · |>.1.continuousAt) |>
        continuous_iff_continuousAt.2
      fun_prop
    have hm3 : lam * (-3) + turnStep (-3 / 2) * P Y = -(3 * lam + P Y) := by
      rw [turnStep_of_le_neg_one (by norm_num)]
      ring
    have h3 : lam * 3 + turnStep (3 / 2) * P Y = 3 * lam + P Y := by
      rw [turnStep_of_one_le (by norm_num)]
      ring
    have hd' := abs_le.1 hd
    obtain ⟨X, hX, hfX⟩ :
        d ∈ (fun X : ℝ => lam * X + turnStep (X / 2) * P Y) '' Icc (-3 : ℝ) 3 := by
      refine intermediate_value_Icc (by norm_num) hc.continuousOn ⟨?_, ?_⟩
      · rw [hm3, hPY, hΩY]
        linarith
      · rw [h3, hPY, hΩY]
        linarith
    exact ⟨(X, Y), abs_le.2 ⟨hX.1, hX.2⟩, abs_le.2 ⟨hY.1, hY.2⟩, hfX, by
      show -(2 * Ω Y) = L
      rw [hΩY]
      ring⟩

/-- The open square of the parameters of a plan around a corner, in terms of the place `d` and
of the level `L` of a point. -/
theorem exists_cornerPlace_lt_iff {lam p₀ : ℝ} {Ω P : ℝ → ℝ} (hlam : 0 < lam) (hΩc : Continuous Ω)
    (hΩm : StrictMono Ω) (hP : ∀ Y ∈ Icc (-3 : ℝ) 3, P Y = p₀ + Ω Y) (hP0 : 0 ≤ p₀ + Ω (-3))
    {d L : ℝ} :
    (∃ q : ℝ × ℝ, |q.1| < 3 ∧ |q.2| < 3 ∧ cornerPlace lam P q = d ∧ -(2 * Ω q.2) = L) ↔
      -(2 * Ω 3) < L ∧ L < -(2 * Ω (-3)) ∧ |d| < 3 * lam + p₀ - L / 2 := by
  constructor
  · rintro ⟨q, h1, h2, rfl, rfl⟩
    have hq2 := abs_lt.1 h2
    have hm1 := hΩm hq2.1
    have hm2 := hΩm hq2.2
    have hPq : P q.2 = p₀ + Ω q.2 := hP _ ⟨hq2.1.le, hq2.2.le⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have hPnn : 0 ≤ P q.2 := by rw [hPq]; linarith
    have ht : |turnStep (q.1 / 2) * P q.2| ≤ P q.2 := by
      rw [abs_mul, abs_of_nonneg hPnn]
      exact mul_le_of_le_one_left hPnn (abs_turnStep_le _)
    have hl : |lam * q.1| < 3 * lam := by
      rw [abs_mul, abs_of_pos hlam, mul_comm]
      exact mul_lt_mul_of_pos_right h1 hlam
    calc |cornerPlace lam P q| ≤ |lam * q.1| + |turnStep (q.1 / 2) * P q.2| := abs_add_le _ _
      _ < 3 * lam + P q.2 := add_lt_add_of_lt_of_le hl ht
      _ = 3 * lam + p₀ - -(2 * Ω q.2) / 2 := by rw [hPq]; ring
  · rintro ⟨hlo, hhi, hd⟩
    obtain ⟨q, h1, h2, rfl, rfl⟩ :=
      (exists_cornerPlace_iff hlam.le hΩc hΩm.monotone hP hP0).2 ⟨hlo.le, hhi.le, hd.le⟩
    have hq2 := abs_le.1 h2
    have hPq : P q.2 = p₀ + Ω q.2 := hP _ ⟨hq2.1, hq2.2⟩
    have hPnn : 0 ≤ P q.2 := by
      rw [hPq]
      linarith [hΩm.monotone hq2.1]
    refine ⟨q, lt_of_le_of_ne h1 fun h => ?_, lt_of_le_of_ne h2 fun h => ?_, rfl, rfl⟩
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 h with h | h
      · have e : cornerPlace lam P q = 3 * lam + P q.2 := by
          rw [cornerPlace, h, turnStep_of_one_le (by norm_num)]
          ring
        rw [e, abs_of_nonneg (by linarith), hPq] at hd
        linarith
      · have e : cornerPlace lam P q = -(3 * lam + P q.2) := by
          rw [cornerPlace, h, turnStep_of_le_neg_one (by norm_num)]
          ring
        rw [e, abs_neg, abs_of_nonneg (by linarith), hPq] at hd
        linarith
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 h with h | h
      · rw [h] at hlo
        exact lt_irrefl _ hlo
      · rw [h] at hhi
        exact lt_irrefl _ hhi

/-- The rounded absolute value at the scale `1 / c`: it is at least the absolute value, and it
is the absolute value except near `0`, where it exceeds it by at most `1 / c`. -/
theorem smoothAbs_mul_div {c : ℝ} (hc : 0 < c) (d : ℝ) :
    |d| ≤ smoothAbs (c * d) / c ∧
      (smoothAbs (c * d) / c = |d| ∨
        (|d| < 3 / 2 * (1 / c) ∧ smoothAbs (c * d) / c ≤ |d| + 1 / c)) := by
  have habs : |c * d| = c * |d| := by rw [abs_mul, abs_of_pos hc]
  have h1 := abs_le_smoothAbs (c * d)
  rw [habs] at h1
  refine ⟨(le_div_iff₀ hc).2 (by linarith), ?_⟩
  by_cases h : 3 / 2 ≤ |c * d|
  · left
    rw [smoothAbs_eq_abs_of_le h, habs]
    field_simp
  · right
    rw [not_le, habs] at h
    have h2 := smoothAbs_le (c * d)
    rw [habs] at h2
    refine ⟨?_, ?_⟩
    · rw [← div_eq_mul_one_div, lt_div_iff₀ hc]
      linarith
    · rw [div_le_iff₀ hc, add_mul, one_div, inv_mul_cancel₀ hc.ne']
      linarith

/-- The two coordinates of a point of a plan around a corner between two levels, on each level
between its two ends, are at most `3` in absolute value. -/
theorem abs_le_three_of_corner {a b s e lo hi : ℝ} (hs1 : |b - a| ≤ s)
    (hs2 : s = |b - a| ∨ (|b - a| < 3 / 2 * e ∧ s ≤ |b - a| + e))
    (hlo : -(2 * hi) ≤ a + b - s) (hhi : a + b - s ≤ -(2 * lo))
    (hd : |b - a| ≤ 3 - (a + b - s) / 2) (h3 : hi ≤ 3) (hm : 2 * e - 3 ≤ lo) :
    |a| ≤ 3 ∧ |b| ≤ 3 := by
  have h1 := le_abs_self (b - a)
  have h2 := neg_abs_le (b - a)
  rcases hs2 with h | ⟨h, h'⟩
  · constructor <;> rw [abs_le] <;> constructor <;> linarith
  · constructor <;> rw [abs_le] <;> constructor <;> linarith

/-! ### The plans of the two cells in coordinates -/

/-- The plan of the first cell: a point of the plane lies over `q` exactly when its place on its
level and its level are those of `q`. -/
theorem curlPlanOne_eq_iff {q : ℝ × ℝ} {x y : ℝ} :
    curlPlanOne q = (x, y) ↔
      cornerPlace (1 / 20) (cornerSpread (57 / 20) (15 / 16) curlLevelOne) q = x - y ∧
        -(2 * curlLevelOne q.2) = -x - y - smoothAbs (20 * (x - y)) / 20 := by
  have e : curlPlanOne q =
      (-((1 / 20 * smoothAbs (cornerPlace (1 / 20)
            (cornerSpread (57 / 20) (15 / 16) curlLevelOne) q / (1 / 20)) -
          2 * curlLevelOne q.2 -
          cornerPlace (1 / 20) (cornerSpread (57 / 20) (15 / 16) curlLevelOne) q) / 2),
        -((1 / 20 * smoothAbs (cornerPlace (1 / 20)
            (cornerSpread (57 / 20) (15 / 16) curlLevelOne) q / (1 / 20)) -
          2 * curlLevelOne q.2 +
          cornerPlace (1 / 20) (cornerSpread (57 / 20) (15 / 16) curlLevelOne) q) / 2)) := by
    have h2 : axis 2 = (-1, 0) := rfl
    have h3 : axis 3 = (0, -1) := rfl
    simp only [curlPlanOne, cornerPlan, cornerPlace, h2, h3]
    ext <;> simp
  rw [e, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, cornerCoords_iff,
    show -y - -x = x - y by ring, show (x - y) / (1 / 20 : ℝ) = 20 * (x - y) by ring]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The plan of the second cell: a point of the plane lies over `q` exactly when its place on
its level and its level are those of `q`. -/
theorem curlPlanTwo_eq_iff {q : ℝ × ℝ} {x y : ℝ} :
    curlPlanTwo q = (x, y) ↔
      cornerPlace (1 / 20) (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) q = y - x ∧
        -(2 * curlLevelTwo q.2) = x + y - smoothAbs (80 * (y - x)) / 80 := by
  have e : curlPlanTwo q =
      ((1 / 80 * smoothAbs (cornerPlace (1 / 20)
            (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) q / (1 / 80)) -
          2 * curlLevelTwo q.2 -
          cornerPlace (1 / 20) (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) q) / 2,
        (1 / 80 * smoothAbs (cornerPlace (1 / 20)
            (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) q / (1 / 80)) -
          2 * curlLevelTwo q.2 +
          cornerPlace (1 / 20) (cornerSpread (57 / 20) (1 / 6) curlLevelTwo) q) / 2) := by
    have h0 : axis 0 = (1, 0) := rfl
    have h1 : axis 1 = (0, 1) := rfl
    simp only [curlPlanTwo, cornerPlan, cornerPlace, h0, h1]
    ext <;> simp
  rw [e, Prod.mk.injEq, cornerCoords_iff,
    show (y - x) / (1 / 80 : ℝ) = 80 * (y - x) by ring]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The height of the two cells at a point of the cube. -/
theorem curlHeight_mk (a b c : ℝ) : curlHeight !₂[a, b, c] = c / 30 := by
  simp [curlHeight]


/-! ### The collars of the two cells -/

/-- A triangular chart with the height of the two cells, at a point of the cube. -/
theorem triangularChart_curlHeight_mk (R : ℝ × ℝ → ℝ × ℝ) (a b c : ℝ) :
    triangularChart R curlHeight !₂[a, b, c] = !₂[(R (a, b)).1, (R (a, b)).2, c / 30] := by
  ext i
  fin_cases i <;> simp [triangularChart, curlHeight]

/-- A quarter of a number of absolute value at most `26/25` lies where the levels of the two
cells are the identity. -/
theorem abs_div_four_le {s : ℝ} (hs : |s| ≤ 26 / 25) : |s / 4| ≤ 13 / 50 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- The entry collar of cell 1 is the western stub. -/
theorem curlCellOne_of_le {t s : ℝ} (ht : t ≤ -2) (hs : |s| ≤ 26 / 25) :
    triangularChart curlPlanOne curlHeight !₂[t, s / 4, 0] = !₂[-3 + (t + 3) / 20, s / 4, 0] := by
  have hs' := abs_div_four_le hs
  rw [triangularChart_curlHeight_mk, curlPlanOne_of_le ht (by linarith [(abs_le.1 hs').1]),
    curlLevelOne_of_abs_le hs']
  ext i
  fin_cases i <;> simp
  ring

/-- The exit collar of cell 1 is the southern stub. -/
theorem curlCellOne_of_ge {t s : ℝ} (ht : 2 ≤ t) (hs : |s| ≤ 26 / 25) :
    triangularChart curlPlanOne curlHeight !₂[t, s / 4, 0] = !₂[s / 4, -3 + (3 - t) / 20, 0] := by
  have hs' := abs_div_four_le hs
  rw [triangularChart_curlHeight_mk, curlPlanOne_of_ge ht (by linarith [(abs_le.1 hs').1]),
    curlLevelOne_of_abs_le hs']
  ext i
  fin_cases i <;> simp
  ring

/-- The entry collar of cell 2 is the eastern stub. -/
theorem curlCellTwo_of_le {t s : ℝ} (ht : t ≤ -2) (hs : |s| ≤ 26 / 25) :
    triangularChart curlPlanTwo curlHeight !₂[t, s / 4, 0] = !₂[3 - (t + 3) / 20, -(s / 4), 0] := by
  have hs' := abs_div_four_le hs
  rw [triangularChart_curlHeight_mk, curlPlanTwo_of_le ht (by linarith [(abs_le.1 hs').1]),
    curlLevelTwo_of_abs_le hs']
  ext i
  fin_cases i <;> simp
  ring

/-- The exit collar of cell 2 is the northern stub. -/
theorem curlCellTwo_of_ge {t s : ℝ} (ht : 2 ≤ t) (hs : |s| ≤ 26 / 25) :
    triangularChart curlPlanTwo curlHeight !₂[t, s / 4, 0] = !₂[-(s / 4), 3 - (3 - t) / 20, 0] := by
  have hs' := abs_div_four_le hs
  rw [triangularChart_curlHeight_mk, curlPlanTwo_of_ge ht (by linarith [(abs_le.1 hs').1]),
    curlLevelTwo_of_abs_le hs']
  ext i
  fin_cases i <;> simp
  ring

/-- A number of `[-1, 1]` has absolute value at most `26/25`. -/
theorem abs_le_of_mem_Icc_one {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : |s| ≤ 26 / 25 :=
  abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The entry collar of cell 1 is an affine piece of the upper band of the standard crossing,
on its western arm. -/
theorem curlCellOne_entry {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) (-2)) (hs : s ∈ Icc (-1 : ℝ) 1) :
    triangularChart curlPlanOne curlHeight !₂[t, s / 4, 0] =
      overStrip (-(57 / 20) + 1 / 20 * t, 1 * s) := by
  rw [curlCellOne_of_le ht.2 (abs_le_of_mem_Icc_one hs), overStrip,
    hill_of_one_le (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])]
  ext i
  fin_cases i <;> simp
  ring

/-- The exit collar of cell 1 is an affine piece of the lower band of the standard crossing, on
its southern arm. -/
theorem curlCellOne_exit {t s : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    triangularChart curlPlanOne curlHeight !₂[t, s / 4, 0] =
      underStrip (-(57 / 20) + -(1 / 20) * t, 1 * s) := by
  rw [curlCellOne_of_ge ht.1 (abs_le_of_mem_Icc_one hs), underStrip,
    hill_of_one_le (by rw [abs_of_nonpos (by linarith [ht.1])]; linarith [ht.1])]
  ext i
  fin_cases i <;> simp
  ring

/-- The entry collar of cell 2 is an affine piece of the upper band of the standard crossing,
on its eastern arm. -/
theorem curlCellTwo_entry {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) (-2)) (hs : s ∈ Icc (-1 : ℝ) 1) :
    triangularChart curlPlanTwo curlHeight !₂[t, s / 4, 0] =
      overStrip (57 / 20 + -(1 / 20) * t, -1 * s) := by
  rw [curlCellTwo_of_le ht.2 (abs_le_of_mem_Icc_one hs), overStrip,
    hill_of_one_le (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2])]
  ext i
  fin_cases i <;> simp <;> ring

/-- The exit collar of cell 2 is an affine piece of the lower band of the standard crossing, on
its northern arm. -/
theorem curlCellTwo_exit {t s : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    triangularChart curlPlanTwo curlHeight !₂[t, s / 4, 0] =
      underStrip (57 / 20 + 1 / 20 * t, -1 * s) := by
  rw [curlCellTwo_of_ge ht.1 (abs_le_of_mem_Icc_one hs), underStrip,
    hill_of_one_le (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])]
  ext i
  fin_cases i <;> simp <;> ring

/-! ### The images of the two cells -/

/-- The image of the open cube under a triangular chart with the height of the two cells. -/
theorem mem_triangularChart_curlHeight_image_open {R : ℝ × ℝ → ℝ × ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart R curlHeight '' {p | ∀ k, |p k| < 3} ↔
      |x 2| < 1 / 10 ∧ ∃ q : ℝ × ℝ, |q.1| < 3 ∧ |q.2| < 3 ∧ R q = (x 0, x 1) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h2 := abs_lt.1 (hp 2)
    refine ⟨?_, (p 0, p 1), hp 0, hp 1, rfl⟩
    rw [triangularChart_apply_two, curlHeight]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rintro ⟨hz, q, h1, h2, hR⟩
    have hz' := abs_lt.1 hz
    refine ⟨!₂[q.1, q.2, 30 * x 2], fun k => ?_, ?_⟩
    · fin_cases k
      · exact h1
      · exact h2
      · exact abs_lt.2 ⟨by show -3 < 30 * x 2; linarith, by show 30 * x 2 < 3; linarith⟩
    · ext i
      fin_cases i
      · exact congrArg Prod.fst hR
      · exact congrArg Prod.snd hR
      · show 30 * x 2 / 30 = x 2
        ring

/-- **The first cell in the cube**: the slab `|z| ≤ 1/10` over the region of the plan between
the levels `-(27273/50000)` and `4527/800` of `-x - y - smoothAbs (20 (x - y)) / 20`, cut by the
two faces of the cube. -/
theorem mem_curlCellOne_image {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart curlPlanOne curlHeight '' standardBall ↔
      |x 2| ≤ 1 / 10 ∧
        -(27273 / 50000) ≤ -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20 ∧
        -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20 ≤ 4527 / 800 ∧
        |x 0 - x 1| ≤ 3 - (-x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20) / 2 := by
  rw [mem_triangularChart_image contDiff_curlHeight fderiv_curlHeight_pos]
  simp only [curlHeight_mk, curlPlanOne_eq_iff]
  have key := exists_cornerPlace_iff (lam := 1 / 20) (p₀ := 57 / 20) (Ω := curlLevelOne)
    (P := cornerSpread (57 / 20) (15 / 16) curlLevelOne) (by norm_num)
    contDiff_curlLevelOne.continuous
    strictMono_curlLevelOne.monotone (fun Y hY => cornerSpread_of_ge hY.1)
    (by rw [curlLevelOne_neg_three]; norm_num) (d := x 0 - x 1)
    (L := -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20)
  rw [curlLevelOne_three, curlLevelOne_neg_three] at key
  constructor
  · rintro ⟨q, h1, h2, ⟨hd, hL⟩, h3, h4⟩
    obtain ⟨k1, k2, k3⟩ := key.1 ⟨q, h1, h2, hd, hL⟩
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨hz, h1, h2, h3⟩
    obtain ⟨q, hq1, hq2, hd, hL⟩ := key.2 ⟨by linarith, by linarith, by linarith⟩
    have hz' := abs_le.1 hz
    exact ⟨q, hq1, hq2, ⟨hd, hL⟩, by linarith, by linarith⟩

/-- **The second cell in the cube**: the slab `|z| ≤ 1/10` over the region of the plan between
the levels `-(449/80)` and `8/5` of `x + y - smoothAbs (80 (y - x)) / 80`, cut by the two faces
of the cube. -/
theorem mem_curlCellTwo_image {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart curlPlanTwo curlHeight '' standardBall ↔
      |x 2| ≤ 1 / 10 ∧
        -(449 / 80) ≤ x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80 ∧
        x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80 ≤ 8 / 5 ∧
        |x 1 - x 0| ≤ 3 - (x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80) / 2 := by
  rw [mem_triangularChart_image contDiff_curlHeight fderiv_curlHeight_pos]
  simp only [curlHeight_mk, curlPlanTwo_eq_iff]
  have key := exists_cornerPlace_iff (lam := 1 / 20) (p₀ := 57 / 20) (Ω := curlLevelTwo)
    (P := cornerSpread (57 / 20) (1 / 6) curlLevelTwo) (by norm_num)
    contDiff_curlLevelTwo.continuous
    strictMono_curlLevelTwo.monotone (fun Y hY => cornerSpread_of_ge hY.1)
    (by rw [curlLevelTwo_neg_three]; norm_num) (d := x 1 - x 0)
    (L := x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80)
  rw [curlLevelTwo_three, curlLevelTwo_neg_three] at key
  constructor
  · rintro ⟨q, h1, h2, ⟨hd, hL⟩, h3, h4⟩
    obtain ⟨k1, k2, k3⟩ := key.1 ⟨q, h1, h2, hd, hL⟩
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨hz, h1, h2, h3⟩
    obtain ⟨q, hq1, hq2, hd, hL⟩ := key.2 ⟨by linarith, by linarith, by linarith⟩
    have hz' := abs_le.1 hz
    exact ⟨q, hq1, hq2, ⟨hd, hL⟩, by linarith, by linarith⟩

/-- The image of the open cube under the first cell: the same with strict inequalities. -/
theorem mem_curlCellOne_image_open {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart curlPlanOne curlHeight '' {p | ∀ k, |p k| < 3} ↔
      |x 2| < 1 / 10 ∧
        -(27273 / 50000) < -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20 ∧
        -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20 < 4527 / 800 ∧
        |x 0 - x 1| < 3 - (-x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20) / 2 := by
  rw [mem_triangularChart_curlHeight_image_open]
  simp only [curlPlanOne_eq_iff]
  have key := exists_cornerPlace_lt_iff (lam := 1 / 20) (p₀ := 57 / 20) (Ω := curlLevelOne)
    (P := cornerSpread (57 / 20) (15 / 16) curlLevelOne) (by norm_num)
    contDiff_curlLevelOne.continuous
    strictMono_curlLevelOne (fun Y hY => cornerSpread_of_ge hY.1)
    (by rw [curlLevelOne_neg_three]; norm_num) (d := x 0 - x 1)
    (L := -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20)
  rw [curlLevelOne_three, curlLevelOne_neg_three] at key
  constructor
  · rintro ⟨hz, q, h1, h2, hd, hL⟩
    obtain ⟨k1, k2, k3⟩ := key.1 ⟨q, h1, h2, hd, hL⟩
    exact ⟨hz, by linarith, by linarith, by linarith⟩
  · rintro ⟨hz, h1, h2, h3⟩
    obtain ⟨q, hq1, hq2, hd, hL⟩ := key.2 ⟨by linarith, by linarith, by linarith⟩
    exact ⟨hz, q, hq1, hq2, hd, hL⟩

/-- The image of the open cube under the second cell. -/
theorem mem_curlCellTwo_image_open {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart curlPlanTwo curlHeight '' {p | ∀ k, |p k| < 3} ↔
      |x 2| < 1 / 10 ∧
        -(449 / 80) < x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80 ∧
        x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80 < 8 / 5 ∧
        |x 1 - x 0| < 3 - (x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80) / 2 := by
  rw [mem_triangularChart_curlHeight_image_open]
  simp only [curlPlanTwo_eq_iff]
  have key := exists_cornerPlace_lt_iff (lam := 1 / 20) (p₀ := 57 / 20) (Ω := curlLevelTwo)
    (P := cornerSpread (57 / 20) (1 / 6) curlLevelTwo) (by norm_num)
    contDiff_curlLevelTwo.continuous
    strictMono_curlLevelTwo (fun Y hY => cornerSpread_of_ge hY.1)
    (by rw [curlLevelTwo_neg_three]; norm_num) (d := x 1 - x 0)
    (L := x 0 + x 1 - smoothAbs (80 * (x 1 - x 0)) / 80)
  rw [curlLevelTwo_three, curlLevelTwo_neg_three] at key
  constructor
  · rintro ⟨hz, q, h1, h2, hd, hL⟩
    obtain ⟨k1, k2, k3⟩ := key.1 ⟨q, h1, h2, hd, hL⟩
    exact ⟨hz, by linarith, by linarith, by linarith⟩
  · rintro ⟨hz, h1, h2, h3⟩
    obtain ⟨q, hq1, hq2, hd, hL⟩ := key.2 ⟨by linarith, by linarith, by linarith⟩
    exact ⟨hz, q, hq1, hq2, hd, hL⟩

/-- The plan point of the first cell over a point of the square has its parameters in
`[-3, 3]`. -/
theorem abs_snd_le_of_curlPlanOne_eq {q : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ triangularChart curlPlanOne curlHeight '' standardBall)
    (hq : curlPlanOne q = (x 0, x 1)) : |q.1| ≤ 3 ∧ |q.2| ≤ 3 := by
  obtain ⟨q', h1, h2, hR, -, -⟩ :=
    (mem_triangularChart_image contDiff_curlHeight fderiv_curlHeight_pos).1 hx
  rw [injective_curlPlanOne (hq.trans hR.symm)]
  exact ⟨h1, h2⟩

/-- The plan point of the second cell over a point of the square has its parameters in
`[-3, 3]`. -/
theorem abs_snd_le_of_curlPlanTwo_eq {q : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ triangularChart curlPlanTwo curlHeight '' standardBall)
    (hq : curlPlanTwo q = (x 0, x 1)) : |q.1| ≤ 3 ∧ |q.2| ≤ 3 := by
  obtain ⟨q', h1, h2, hR, -, -⟩ :=
    (mem_triangularChart_image contDiff_curlHeight fderiv_curlHeight_pos).1 hx
  rw [injective_curlPlanTwo (hq.trans hR.symm)]
  exact ⟨h1, h2⟩

/-- The first cell lies in the cube. -/
theorem curlCellOne_image_subset :
    triangularChart curlPlanOne curlHeight '' standardBall ⊆ standardBall := by
  intro x hx
  obtain ⟨hz, h1, h2, h3⟩ := mem_curlCellOne_image.1 hx
  obtain ⟨hs1, hs2⟩ := smoothAbs_mul_div (by norm_num : (0 : ℝ) < 20) (x 0 - x 1)
  have hab : -x 1 - -x 0 = x 0 - x 1 := by ring
  obtain ⟨ha, hb⟩ := abs_le_three_of_corner (a := -x 0) (b := -x 1)
    (s := smoothAbs (20 * (x 0 - x 1)) / 20) (e := 1 / 20) (lo := -(4527 / 1600))
    (hi := 27273 / 100000) (by rw [hab]; exact hs1) (by rw [hab]; exact hs2) (by linarith)
    (by linarith) (by rw [hab]; linarith) (by norm_num) (by norm_num)
  rw [abs_neg] at ha hb
  intro k
  fin_cases k
  · exact ha
  · exact hb
  · exact hz.trans (by norm_num)

/-- The second cell lies in the cube. -/
theorem curlCellTwo_image_subset :
    triangularChart curlPlanTwo curlHeight '' standardBall ⊆ standardBall := by
  intro x hx
  obtain ⟨hz, h1, h2, h3⟩ := mem_curlCellTwo_image.1 hx
  obtain ⟨hs1, hs2⟩ := smoothAbs_mul_div (by norm_num : (0 : ℝ) < 80) (x 1 - x 0)
  obtain ⟨ha, hb⟩ := abs_le_three_of_corner (a := x 0) (b := x 1)
    (s := smoothAbs (80 * (x 1 - x 0)) / 80) (e := 1 / 80) (lo := -(4 / 5))
    (hi := 449 / 160) hs1 hs2 (by linarith) (by linarith) (by linarith) (by norm_num)
    (by norm_num)
  intro k
  fin_cases k
  · exact ha
  · exact hb
  · exact hz.trans (by norm_num)

end Skein.KCF
