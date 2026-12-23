/-
The bands of the two smoothings of a turned resolution, in polar coordinates.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Stages
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.SmoothAbsSlope

/-!
# The bands of the smoothings

The crossing of a turned resolution is read in coordinates in which the radius is
`1 / 2 + crossScale * (X - Y)` and the angle against the second axis is
`crossAngle (crossScale * X) + crossAngle (crossScale * Y)`.  Along a turning ribbon these are
functions of its lengthwise variable `t`: the legs are `X, Y = (t ± smoothAbs t) / 2`.  One
smoothing is an outer band and a loop inside the radius `1 / 2`, the other one is the band whose
angle bends back at the crossing.

## Main definitions

* `Skein.RogerYang.Quantum.crossScale`, `turnAngle`, `bendAngle`, `turnHeight`.
* `Skein.RogerYang.Quantum.periodicGlue`: two local formulas glued periodically.
* `Skein.RogerYang.Quantum.outerBand`, `innerLoop`: the pieces of the first smoothing.
-/

open scoped ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

/-- The scale of the chart at the crossing. -/
def crossScale : ℝ :=
  1 / 64

theorem crossScale_pos : 0 < crossScale := by norm_num [crossScale]

/-! ### The legs of a turning ribbon -/

/-- The nonnegative leg. -/
def upLeg (t : ℝ) : ℝ :=
  (t + smoothAbs t) / 2

/-- The nonpositive leg. -/
def downLeg (t : ℝ) : ℝ :=
  (t - smoothAbs t) / 2

theorem contDiff_upLeg : ContDiff ℝ ∞ upLeg :=
  (contDiff_id.add contDiff_smoothAbs).div_const 2

theorem contDiff_downLeg : ContDiff ℝ ∞ downLeg :=
  (contDiff_id.sub contDiff_smoothAbs).div_const 2

theorem upLeg_neg (t : ℝ) : upLeg (-t) = -downLeg t := by
  rw [upLeg, downLeg, smoothAbs_neg]
  ring

theorem downLeg_neg (t : ℝ) : downLeg (-t) = -upLeg t := by
  rw [upLeg, downLeg, smoothAbs_neg]
  ring

theorem upLeg_nonneg (t : ℝ) : 0 ≤ upLeg t := by
  have := abs_le_smoothAbs t
  rw [upLeg]
  linarith [neg_abs_le t]

theorem downLeg_nonpos (t : ℝ) : downLeg t ≤ 0 := by
  have := abs_le_smoothAbs t
  rw [downLeg]
  linarith [le_abs_self t]

theorem legs_sum (t : ℝ) : upLeg t + downLeg t = t := by
  rw [upLeg, downLeg]
  ring

theorem legs_sub (t : ℝ) : upLeg t - downLeg t = smoothAbs t := by
  rw [upLeg, downLeg]
  ring

theorem legs_of_ge {t : ℝ} (ht : 3 / 2 ≤ t) : upLeg t = t ∧ downLeg t = 0 := by
  rw [upLeg, downLeg, smoothAbs_eq_abs_of_le (le_abs.2 (Or.inl ht)), abs_of_nonneg (by linarith)]
  constructor <;> ring

theorem legs_of_le {t : ℝ} (ht : t ≤ -(3 / 2)) : upLeg t = 0 ∧ downLeg t = t := by
  rw [upLeg, downLeg, smoothAbs_eq_abs_of_le (le_abs.2 (Or.inr (by linarith))),
    abs_of_nonpos (by linarith)]
  constructor <;> ring

/-! ### Angle and height along a turning ribbon -/

/-- The angle against the second axis along the turning ribbons of the first smoothing. -/
def turnAngle (t : ℝ) : ℝ :=
  crossAngle (crossScale * upLeg t) + crossAngle (crossScale * downLeg t)

/-- The angle against the second axis along the turning ribbons of the second smoothing. -/
def bendAngle (t : ℝ) : ℝ :=
  crossAngle (crossScale * upLeg t) - crossAngle (crossScale * downLeg t)

/-- The height of the middle line along the turning ribbons. -/
def turnHeight (t : ℝ) : ℝ :=
  hill (downLeg t) - hill (upLeg t)

theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  (contDiff_crossAngle.comp (contDiff_const.mul contDiff_upLeg)).add
    (contDiff_crossAngle.comp (contDiff_const.mul contDiff_downLeg))

theorem contDiff_bendAngle : ContDiff ℝ ∞ bendAngle :=
  (contDiff_crossAngle.comp (contDiff_const.mul contDiff_upLeg)).sub
    (contDiff_crossAngle.comp (contDiff_const.mul contDiff_downLeg))

theorem contDiff_turnHeight : ContDiff ℝ ∞ turnHeight :=
  (contDiff_hill.comp contDiff_downLeg).sub (contDiff_hill.comp contDiff_upLeg)

theorem turnAngle_neg (t : ℝ) : turnAngle (-t) = -turnAngle t := by
  rw [turnAngle, turnAngle, upLeg_neg, downLeg_neg, mul_neg, mul_neg, crossAngle_neg,
    crossAngle_neg]
  ring

theorem turnHeight_neg (t : ℝ) : turnHeight (-t) = -turnHeight t := by
  rw [turnHeight, turnHeight, upLeg_neg, downLeg_neg, hill_neg, hill_neg, neg_sub]

theorem turnAngle_of_abs_ge {t : ℝ} (ht : 3 / 2 ≤ |t|) : turnAngle t = crossAngle (crossScale * t) := by
  rcases le_abs.1 ht with h | h
  · simp [turnAngle, (legs_of_ge h).1, (legs_of_ge h).2]
  · simp [turnAngle, (legs_of_le (by linarith : t ≤ -(3 / 2))).1,
      (legs_of_le (by linarith : t ≤ -(3 / 2))).2]

theorem bendAngle_of_abs_ge {t : ℝ} (ht : 3 / 2 ≤ |t|) :
    bendAngle t = crossAngle (crossScale * |t|) := by
  rcases le_abs.1 ht with h | h
  · simp [bendAngle, (legs_of_ge h).1, (legs_of_ge h).2, abs_of_nonneg (by linarith : 0 ≤ t)]
  · simp [bendAngle, (legs_of_le (by linarith : t ≤ -(3 / 2))).1,
      (legs_of_le (by linarith : t ≤ -(3 / 2))).2, abs_of_nonpos (by linarith : t ≤ 0)]

theorem turnHeight_of_ge {t : ℝ} (ht : 3 / 2 ≤ t) : turnHeight t = 1 := by
  rw [turnHeight, (legs_of_ge ht).1, (legs_of_ge ht).2, hill_zero,
    hill_of_one_le (le_abs.2 (Or.inl (by linarith))), sub_zero]

theorem turnHeight_of_le {t : ℝ} (ht : t ≤ -(3 / 2)) : turnHeight t = -1 := by
  rw [turnHeight, (legs_of_le ht).1, (legs_of_le ht).2, hill_zero,
    hill_of_one_le (le_abs.2 (Or.inr (by linarith))), zero_sub]

theorem abs_turnHeight_le (t : ℝ) : |turnHeight t| ≤ 1 := by
  have := hill_nonneg (downLeg t)
  have := hill_nonneg (upLeg t)
  have := hill_le_one (downLeg t)
  have := hill_le_one (upLeg t)
  rw [turnHeight, abs_le]
  constructor <;> linarith

theorem hasDerivAt_legs (t : ℝ) : HasDerivAt upLeg ((1 + deriv smoothAbs t) / 2) t ∧
    HasDerivAt downLeg ((1 - deriv smoothAbs t) / 2) t :=
  ⟨((hasDerivAt_id t).add (contDiff_smoothAbs.differentiable (by simp) t).hasDerivAt).div_const 2,
    ((hasDerivAt_id t).sub (contDiff_smoothAbs.differentiable (by simp) t).hasDerivAt).div_const 2⟩

theorem deriv_turnAngle_nonneg (t : ℝ) : 0 ≤ deriv turnAngle t := by
  obtain ⟨d1, d2⟩ := hasDerivAt_legs t
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_deriv_smoothAbs_le t)
  have hf := fun x => (contDiff_crossAngle.differentiable (by simp) x).hasDerivAt
  have h : HasDerivAt turnAngle _ t :=
    ((hf _).comp t (d1.const_mul crossScale)).add ((hf _).comp t (d2.const_mul crossScale))
  rw [h.deriv]
  have := crossScale_pos
  refine add_nonneg (mul_nonneg (deriv_crossAngle_nonneg _) (mul_nonneg this.le ?_))
    (mul_nonneg (deriv_crossAngle_nonneg _) (mul_nonneg this.le ?_)) <;> linarith

theorem deriv_turnAngle_pos {t : ℝ} (ht : |t| < 4) : 0 < deriv turnAngle t := by
  obtain ⟨d1, d2⟩ := hasDerivAt_legs t
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_deriv_smoothAbs_le t)
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  have hf := fun x => (contDiff_crossAngle.differentiable (by simp) x).hasDerivAt
  have h : HasDerivAt turnAngle _ t :=
    ((hf _).comp t (d1.const_mul crossScale)).add ((hf _).comp t (d2.const_mul crossScale))
  rw [h.deriv]
  have hs := smoothAbs_le t
  have hu := upLeg_nonneg t
  have hd := downLeg_nonpos t
  have hu4 : upLeg t ≤ 5 := by rw [upLeg]; linarith [abs_lt.2 ⟨t1, t2⟩]
  have hd4 : -5 ≤ downLeg t := by rw [downLeg]; linarith [abs_lt.2 ⟨t1, t2⟩]
  have p1 : 0 < deriv crossAngle (crossScale * upLeg t) :=
    deriv_crossAngle_pos (abs_lt.2 ⟨by simp only [crossScale]; linarith,
      by simp only [crossScale]; linarith⟩)
  have p2 : 0 < deriv crossAngle (crossScale * downLeg t) :=
    deriv_crossAngle_pos (abs_lt.2 ⟨by simp only [crossScale]; linarith,
      by simp only [crossScale]; linarith⟩)
  simp only [crossScale] at p1 p2 ⊢
  nlinarith [mul_nonneg p1.le (show 0 ≤ (1 + deriv smoothAbs t) / 2 by linarith),
    mul_nonneg p2.le (show 0 ≤ (1 - deriv smoothAbs t) / 2 by linarith)]

theorem abs_turnAngle_le (t : ℝ) : |turnAngle t| ≤ π / 2 := by
  have h1 := monotone_crossAngle (mul_nonneg crossScale_pos.le (upLeg_nonneg t))
  have h2 := monotone_crossAngle
    (mul_nonpos_of_nonneg_of_nonpos crossScale_pos.le (downLeg_nonpos t))
  rw [crossAngle_zero] at h1 h2
  have h3 := abs_le.1 (abs_crossAngle_le (crossScale * upLeg t))
  have h4 := abs_le.1 (abs_crossAngle_le (crossScale * downLeg t))
  rw [turnAngle, abs_le]
  constructor <;> linarith

theorem turnAngle_zero : turnAngle 0 = 0 := by
  have := turnAngle_neg 0
  rw [neg_zero] at this
  linarith

theorem turnAngle_pos {t : ℝ} (ht : 0 < t) : 0 < turnAngle t := by
  have hsm : StrictMonoOn turnAngle (Icc 0 (7 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_turnAngle.continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact deriv_turnAngle_pos (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hm : Monotone turnAngle :=
    monotone_of_deriv_nonneg (contDiff_turnAngle.differentiable (by simp)) deriv_turnAngle_nonneg
  have h := hsm (left_mem_Icc.2 (by norm_num)) ⟨le_min ht.le (by norm_num), min_le_right _ _⟩
    (lt_min ht (by norm_num : (0 : ℝ) < 7 / 2))
  rw [turnAngle_zero] at h
  exact h.trans_le (hm (min_le_left _ _))

theorem bendAngle_mem (t : ℝ) : bendAngle t ∈ Ioo 0 π := by
  have hc := crossScale_pos
  have hu := upLeg_nonneg t
  have hd := downLeg_nonpos t
  have hs := legs_sub t
  have h1 := monotone_crossAngle (mul_nonneg hc.le hu)
  have h2 := monotone_crossAngle (mul_nonpos_of_nonneg_of_nonpos hc.le hd)
  rw [crossAngle_zero] at h1 h2
  have h3 := abs_le.1 (abs_crossAngle_le (crossScale * upLeg t))
  have h4 := abs_le.1 (abs_crossAngle_le (crossScale * downLeg t))
  have hpos : ∀ u, 0 < u → 0 < crossAngle u := fun u hu => by
    rcases le_or_gt (1 / 4) u with h | h
    · rw [crossAngle_of_ge h]
      positivity
    · rw [← crossAngle_zero]
      exact strictMonoOn_crossAngle (by constructor <;> norm_num) ⟨by linarith, h.le⟩ hu
  have hp := smoothAbs_pos t
  constructor
  · rcases hu.eq_or_lt with h | h
    · have := hpos (crossScale * -downLeg t) (mul_pos hc (by linarith))
      rw [mul_neg, crossAngle_neg] at this
      rw [bendAngle]
      linarith
    · have := hpos (crossScale * upLeg t) (mul_pos hc h)
      rw [bendAngle]
      linarith
  · rcases le_or_gt |t| (3 / 2) with h | h
    · have hle := smoothAbs_le t
      obtain ⟨t1, t2⟩ := abs_le.1 h
      have e1 : |crossAngle (crossScale * upLeg t)| < π / 2 := abs_crossAngle_lt (abs_lt.2
        ⟨by simp only [crossScale]; linarith, by simp only [crossScale]; linarith⟩)
      rw [bendAngle]
      linarith [(abs_lt.1 e1).2]
    · rw [bendAngle_of_abs_ge h.le]
      linarith [(abs_le.1 (abs_crossAngle_le (crossScale * |t|))).2, pi_pos]

/-! ### Periodic gluing -/

/-- Two local formulas, `f` around the integers and `g` around the half-integers, glued to a
function which grows by `d` over a period. -/
def periodicGlue (d : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  if |u - ⌊u + 1 / 2⌋| ≤ 1 / 4 then f (u - ⌊u + 1 / 2⌋) + ⌊u + 1 / 2⌋ * d
  else g (u - ⌊u⌋ - 1 / 2) + ⌊u⌋ * d

/-- The two formulas agree where both are used. -/
structure IsGlueable (d : ℝ) (f g : ℝ → ℝ) : Prop where
  pos : ∀ w ∈ Ioo (1 / 8 : ℝ) (3 / 8), f w = g (w - 1 / 2)
  neg : ∀ w ∈ Ioo (-(3 / 8) : ℝ) (-(1 / 8)), f w = g (w + 1 / 2) - d

variable {d : ℝ} {f g : ℝ → ℝ}

theorem periodicGlue_add_one (u : ℝ) : periodicGlue d f g (u + 1) = periodicGlue d f g u + d := by
  have e : u + 1 + 1 / 2 = u + 1 / 2 + 1 := by ring
  rw [periodicGlue, periodicGlue, e, Int.floor_add_one, Int.floor_add_one]
  push_cast
  rw [show u + 1 - (⌊u + 1 / 2⌋ + 1 : ℝ) = u - ⌊u + 1 / 2⌋ by ring,
    show u + 1 - (⌊u⌋ + 1 : ℝ) - 1 / 2 = u - ⌊u⌋ - 1 / 2 by ring]
  split_ifs <;> ring

theorem periodicGlue_near (hg : IsGlueable d f g) {n : ℤ} {u : ℝ}
    (h : |u - n| < 3 / 8) : periodicGlue d f g u = f (u - n) + n * d := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have en : ⌊u + 1 / 2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [periodicGlue, en]
  split_ifs with hq
  · rfl
  · rcases lt_abs.1 (not_le.1 hq) with hq | hq
    · have em : ⌊u⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [em, hg.pos (u - n) ⟨by linarith, h2⟩]
    · have em : ⌊u⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [em, hg.neg (u - n) ⟨h1, by linarith⟩]
      push_cast
      rw [show u - (n - 1 : ℝ) - 1 / 2 = u - n + 1 / 2 by ring]
      ring

theorem periodicGlue_far (hg : IsGlueable d f g) {n : ℤ} {u : ℝ}
    (h : |u - n - 1 / 2| < 3 / 8) : periodicGlue d f g u = g (u - n - 1 / 2) + n * d := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have em : ⌊u⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rcases le_or_gt |u - ⌊u + 1 / 2⌋| (1 / 4) with hq | hq
  · rw [periodicGlue, if_pos hq]
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rcases lt_or_ge u (n + 1 / 2 : ℝ) with hu | hu
    · have en : ⌊u + 1 / 2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [en, hg.pos (u - n) ⟨by linarith, by rw [en] at q2; linarith⟩]
    · have en : ⌊u + 1 / 2⌋ = n + 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [en] at q1 ⊢
      push_cast at q1 ⊢
      rw [hg.neg (u - (n + 1)) ⟨by linarith, by linarith⟩,
        show u - (n + 1 : ℝ) + 1 / 2 = u - n - 1 / 2 by ring]
      ring
  · rw [periodicGlue, if_neg (not_le.2 hq), em]

theorem periodicGlue_cases (u : ℝ) :
    (∃ n : ℤ, |u - n| < 3 / 8) ∨ ∃ n : ℤ, |u - n - 1 / 2| < 3 / 8 := by
  have h1 := Int.floor_le (u + 1 / 2)
  have h2 := Int.lt_floor_add_one (u + 1 / 2)
  by_cases h : |u - ⌊u + 1 / 2⌋| < 3 / 8
  · exact Or.inl ⟨_, h⟩
  · rcases le_abs.1 (not_lt.1 h) with h | h
    · exact Or.inr ⟨⌊u + 1 / 2⌋, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · refine Or.inr ⟨⌊u + 1 / 2⌋ - 1, abs_lt.2 ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

theorem contDiff_periodicGlue (hg : IsGlueable d f g) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (periodicGlue d f g) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases periodicGlue_cases u with ⟨n, hn⟩ | ⟨n, hn⟩
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun v => f (v - n) + n * d)
      ((hf.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun v : ℝ => |v - n|)
      continuous_const).mem_nhds hn] with v hv
    exact periodicGlue_near hg hv
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun v => g (v - n - 1 / 2) + n * d)
      ((hh.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).add
        contDiff_const).contDiffAt ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun v : ℝ => |v - n - 1 / 2|)
      continuous_const).mem_nhds hn] with v hv
    exact periodicGlue_far hg hv

theorem periodicGlue_neg (hg : IsGlueable d f g) (hf : ∀ w, f (-w) = -f w)
    (hh : ∀ v, g (-v) = d - g v) (u : ℝ) : periodicGlue d f g (-u) = -periodicGlue d f g u := by
  rcases periodicGlue_cases u with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [periodicGlue_near hg hn, periodicGlue_near hg (n := -n) (by
      rw [Int.cast_neg, ← neg_sub, abs_neg] ; simpa [neg_add_eq_sub] using hn),
      show -u - ((-n : ℤ) : ℝ) = -(u - n) by push_cast; ring, hf]
    push_cast
    ring
  · rw [periodicGlue_far hg hn, periodicGlue_far hg (n := -n - 1) (by
      rw [show -u - ((-n - 1 : ℤ) : ℝ) - 1 / 2 = -(u - n - 1 / 2) by push_cast; ring, abs_neg]
      exact hn),
      show -u - ((-n - 1 : ℤ) : ℝ) - 1 / 2 = -(u - n - 1 / 2) by push_cast; ring, hh]
    push_cast
    ring

theorem periodicGlue_neg_even (hg : IsGlueable 0 f g) (hf : ∀ w, f (-w) = f w)
    (hh : ∀ v, g (-v) = g v) (u : ℝ) : periodicGlue 0 f g (-u) = periodicGlue 0 f g u := by
  rcases periodicGlue_cases u with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [periodicGlue_near hg hn, periodicGlue_near hg (n := -n) (by
      rw [Int.cast_neg, ← neg_sub, abs_neg] ; simpa [neg_add_eq_sub] using hn),
      show -u - ((-n : ℤ) : ℝ) = -(u - n) by push_cast; ring, hf]
    simp
  · rw [periodicGlue_far hg hn, periodicGlue_far hg (n := -n - 1) (by
      rw [show -u - ((-n - 1 : ℤ) : ℝ) - 1 / 2 = -(u - n - 1 / 2) by push_cast; ring, abs_neg]
      exact hn),
      show -u - ((-n - 1 : ℤ) : ℝ) - 1 / 2 = -(u - n - 1 / 2) by push_cast; ring, hh]
    simp

/-! ### The outer band -/

/-- The share of the distance from the middle at which the outer band leaves the crossing. -/
def outerShare (x : ℝ) : ℝ :=
  1 / 64 + smoothTransition ((innerRadius x - 33 / 64) * 64) *
    (1 - 1 / 2 / innerRadius x - 1 / 64)

/-- The lengthwise variable of the turning ribbon at the parameter `x` of the outer band. -/
def outerTime (x : ℝ) : ℝ :=
  -(x * outerShare x) / crossScale

theorem contDiff_outerShare : ContDiff ℝ ∞ outerShare :=
  contDiff_const.add ((smoothTransition.contDiff.comp
    ((contDiff_innerRadius.sub contDiff_const).mul contDiff_const)).mul
      ((contDiff_const.sub (contDiff_const.div contDiff_innerRadius
        fun x => (innerRadius_pos x).ne')).sub contDiff_const))

theorem contDiff_outerTime : ContDiff ℝ ∞ outerTime :=
  ((contDiff_id.mul contDiff_outerShare).neg).div_const _

theorem outerShare_neg (x : ℝ) : outerShare (-x) = outerShare x := by
  simp [outerShare]

theorem outerTime_neg (x : ℝ) : outerTime (-x) = -outerTime x := by
  rw [outerTime, outerTime, outerShare_neg]
  ring

theorem outerTime_of_ge {x : ℝ} (hx : 17 / 32 ≤ x) : outerTime x = (1 / 2 - x) / crossScale := by
  have hr : innerRadius x = x := by
    rw [innerRadius_of_le (le_abs.2 (Or.inl (by linarith))), abs_of_nonneg (by linarith)]
  rw [outerTime, outerShare, hr, smoothTransition.one_of_one_le (by linarith)]
  congr 1
  have : x ≠ 0 := by linarith
  field_simp
  ring

theorem outerTime_of_le {x : ℝ} (hx : x ≤ -(17 / 32)) :
    outerTime x = (-x - 1 / 2) / crossScale := by
  have h := outerTime_of_ge (x := -x) (by linarith)
  rw [outerTime_neg] at h
  rw [← neg_neg (outerTime x), h]
  ring

theorem deriv_outerTime_neg (x : ℝ) : deriv outerTime x < 0 := by
  have d1 := (contDiff_innerRadius.differentiable (by simp) x).hasDerivAt
  have hp := innerRadius_pos x
  set r := innerRadius x
  set r' := deriv innerRadius x
  set S := smoothTransition ((r - 33 / 64) * 64)
  set S' := deriv smoothTransition ((r - 33 / 64) * 64)
  have hS : HasDerivAt (fun y => smoothTransition ((innerRadius y - 33 / 64) * 64))
      (S' * (r' * 64)) x :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp x
      ((d1.sub_const _).mul_const 64)
  have hq : HasDerivAt (fun y => 1 - 1 / 2 / innerRadius y - 1 / 64) (1 / 2 * r' / r ^ 2) x := by
    have := ((((hasDerivAt_const x (1 / 2 : ℝ)).div d1 hp.ne')).const_sub 1).sub_const (1 / 64)
    exact this.congr_deriv (by simp only [r, r']; ring)
  have hT : HasDerivAt outerTime (-(1 * outerShare x + x * (S' * (r' * 64) *
      (1 - 1 / 2 / r - 1 / 64) + S * (1 / 2 * r' / r ^ 2))) / crossScale) x :=
    (((hasDerivAt_id x).mul ((hS.mul hq).const_add (1 / 64))).neg).div_const _
  rw [hT.deriv, neg_div]
  refine neg_neg_of_pos (div_pos ?_ crossScale_pos)
  have hxr : 0 ≤ x * r' := mul_deriv_innerRadius_nonneg x
  have hS0 : 0 ≤ S := smoothTransition.nonneg _
  have hS1 : S ≤ 1 := smoothTransition.le_one _
  have hS'0 : 0 ≤ S' := deriv_smoothTransition_nonneg _
  have key : 0 ≤ S' * (1 - 1 / 2 / r - 1 / 64) ∧ (1 : ℝ) / 2048 ≤ outerShare x := by
    rcases le_or_gt r (33 / 64) with h | h
    · have e1 : S' = 0 := deriv_smoothTransition_of_nonpos (by linarith)
      have e2 : S = 0 := smoothTransition.zero_of_nonpos (by linarith)
      constructor
      · rw [e1, zero_mul]
      · show (1 : ℝ) / 2048 ≤ 1 / 64 + S * _
        rw [e2, zero_mul]
        norm_num
    · have e : (0 : ℝ) ≤ 1 - 1 / 2 / r - 1 / 64 := by
        have : 1 / 2 / r ≤ 32 / 33 := by
          rw [div_le_iff₀ hp]
          linarith
        linarith
      constructor
      · exact mul_nonneg hS'0 (by linarith)
      · show (1 : ℝ) / 2048 ≤ 1 / 64 + S * _
        have := mul_nonneg hS0 (show (0 : ℝ) ≤ 1 - 1 / 2 / r - 1 / 64 by linarith)
        linarith
  have h2 : 0 ≤ x * (S' * (r' * 64) * (1 - 1 / 2 / r - 1 / 64) + S * (1 / 2 * r' / r ^ 2)) := by
    rw [show x * (S' * (r' * 64) * (1 - 1 / 2 / r - 1 / 64) + S * (1 / 2 * r' / r ^ 2)) =
      64 * (x * r') * (S' * (1 - 1 / 2 / r - 1 / 64)) + S * (x * r') * (1 / 2 / r ^ 2) by ring]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hxr) key.1)
      (mul_nonneg (mul_nonneg hS0 hxr) (by positivity))
  linarith [key.2]

theorem strictAnti_outerTime : StrictAnti outerTime :=
  strictAnti_of_deriv_neg deriv_outerTime_neg

theorem outerTime_zero : outerTime 0 = 0 := by
  simp [outerTime]

/-- The radius of the outer band. -/
def outerRadius (x : ℝ) : ℝ :=
  1 / 2 + crossScale * smoothAbs (outerTime x)

/-- The outer band of the first smoothing. -/
def outerBand (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (outerRadius p.1) (π / 2 + turnAngle (outerTime p.1))
    (turnHeight (outerTime p.1) + p.2 / 4)

/-! ### The loop -/

/-- The shift of the angle of the loop over a period, in half turns: the loop goes around the
axis for the side `1` only. -/
def loopShift (e : ℝ) : ℝ :=
  (1 + e) / 2 * π

/-- The radius of the loop. -/
def loopRadius : ℝ → ℝ :=
  periodicGlue 0 innerRadius fun v => 1 / 2 - crossScale * smoothAbs (v / crossScale)

/-- The angle of the middle of the loop, measured from the angle `loopBase e`. -/
def loopMiddle (e w : ℝ) : ℝ :=
  -(e * (π / 2 * middleStep w)) + (spiralTurn w - π)

/-- The angle of the loop, measured from the angle `loopBase e`. -/
def loopAngle (e : ℝ) : ℝ → ℝ :=
  periodicGlue (-(2 * loopShift e)) (loopMiddle e)
    fun v => -turnAngle (v / crossScale) - loopShift e

/-- The height of the middle line of the loop. -/
def loopHeight : ℝ → ℝ :=
  periodicGlue 0 (fun w => -middleStep w) fun v => turnHeight (v / crossScale)

/-- The angle of the middle of the loop. -/
def loopBase (e : ℝ) : ℝ :=
  e * (π / 2) + π

/-- The loop of the first smoothing. -/
def innerLoop (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (loopRadius p.1) (loopBase e + loopAngle e p.1) (loopHeight p.1 + p.2 / 4)

theorem div_crossScale_ge {v : ℝ} (hv : 3 / 128 ≤ v) : 3 / 2 ≤ v / crossScale := by
  rw [le_div_iff₀ crossScale_pos, crossScale]
  linarith

theorem isGlueable_loopRadius :
    IsGlueable 0 innerRadius fun v => 1 / 2 - crossScale * smoothAbs (v / crossScale) := by
  have hc := crossScale_pos
  have key : ∀ v : ℝ, 3 / 128 ≤ |v| → crossScale * smoothAbs (v / crossScale) = |v| := by
    intro v hv
    rw [smoothAbs_eq_abs_of_le (by rw [abs_div, abs_of_pos hc]; exact div_crossScale_ge hv),
      abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne']
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [innerRadius_of_le (le_abs.2 (Or.inl (by linarith [hw.1]))),
      abs_of_nonneg (by linarith [hw.1] : (0 : ℝ) ≤ w),
      key _ (le_abs.2 (Or.inr (by linarith [hw.2]))),
      abs_of_nonpos (by linarith [hw.2] : w - 1 / 2 ≤ 0)]
    ring
  · rw [innerRadius_of_le (le_abs.2 (Or.inr (by linarith [hw.2]))),
      abs_of_nonpos (by linarith [hw.2] : w ≤ 0),
      key _ (le_abs.2 (Or.inl (by linarith [hw.1]))),
      abs_of_nonneg (by linarith [hw.1] : (0 : ℝ) ≤ w + 1 / 2)]
    ring

theorem isGlueable_loopAngle (e : ℝ) :
    IsGlueable (-(2 * loopShift e)) (loopMiddle e)
      fun v => -turnAngle (v / crossScale) - loopShift e := by
  have hc := crossScale_pos
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have h : 3 / 2 ≤ |(w - 1 / 2) / crossScale| := by
      rw [abs_div, abs_of_pos hc]
      exact div_crossScale_ge (le_abs.2 (Or.inr (by linarith [hw.2])))
    rw [loopMiddle, middleStep_of_ge hw.1.le, spiralTurn_of_nonneg (by linarith [hw.1]),
      turnAngle_of_abs_ge h, mul_div_cancel₀ _ hc.ne', loopShift]
    ring
  · have h : 3 / 2 ≤ |(w + 1 / 2) / crossScale| := by
      rw [abs_div, abs_of_pos hc]
      exact div_crossScale_ge (le_abs.2 (Or.inl (by linarith [hw.1])))
    rw [loopMiddle, middleStep_of_le hw.2.le, spiralTurn_of_nonpos (by linarith [hw.2]),
      turnAngle_of_abs_ge h, mul_div_cancel₀ _ hc.ne', loopShift,
      show -w - 1 / 2 = -(w + 1 / 2) by ring, crossAngle_neg]
    ring

theorem isGlueable_loopHeight :
    IsGlueable 0 (fun w => -middleStep w) fun v => turnHeight (v / crossScale) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [middleStep_of_ge hw.1.le, turnHeight_of_le]
    rw [div_le_iff₀ crossScale_pos, crossScale]
    linarith [hw.2]
  · rw [middleStep_of_le hw.2.le, turnHeight_of_ge (div_crossScale_ge (by linarith [hw.1])),
      neg_neg, sub_zero]

end Skein.RogerYang.Quantum
