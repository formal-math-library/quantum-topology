/-
A function cutting out the reference solid torus with tunnels.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceConstants
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A defining function of the reference configuration

The reference configuration with `t` tunnels is the part of `ℝ³` over the unit disc where
`refFn t (x, y, z²) ≥ 0`.  The function `u ↦ refFn t (x, y, u)` decreases, strictly where it is
nonnegative, so the configuration is a thickening of a planar domain.

## Main definitions and results

* `Manifold3.TunnelFilling.refFn`: the function.
* `Manifold3.TunnelFilling.contDiff_refFn`: it is smooth.
* `Manifold3.TunnelFilling.deriv_refFn_nonpos`, `Manifold3.TunnelFilling.deriv_refFn_neg`: it
  decreases in the last variable.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.TunnelFilling

variable {t : ℕ}

/-- The reference solid torus is `z² ≤ torusFn t x y²`. -/
def torusFn (t : ℕ) (x s : ℝ) : ℝ := (1 - (x ^ 2 + s)) * ((x ^ 2 + s) - inner t ^ 2)

/-- Minus the value of `torusFn` on the axis. -/
def drop (t : ℕ) (x : ℝ) : ℝ := (1 - x ^ 2) * (inner t ^ 2 - x ^ 2)

/-- The sum of the two roots of `s ↦ torusFn t x s + drop t x`. -/
def span (t : ℕ) (x : ℝ) : ℝ := 1 + inner t ^ 2 - 2 * x ^ 2

/-- The cutoff at the ends of the hole along the axis. -/
def cutX (t : ℕ) (x : ℝ) : ℝ :=
  1 - Real.smoothTransition
    ((x ^ 2 - (1 - 3 * rad t) ^ 2) / (inner t ^ 2 - (1 - 3 * rad t) ^ 2))

/-- A positive function which is `drop t` across the tunnels. -/
def base (t : ℕ) (x : ℝ) : ℝ := cutX t x * drop t x + (1 - cutX t x)

/-- A positive function which is `base t x + u` for nonnegative `u`. -/
def depth (t : ℕ) (x u : ℝ) : ℝ :=
  base t x + u * (1 - Real.smoothTransition (-2 * u / base t x))

/-- The cutoff near the inner circle. -/
def cutR (t : ℕ) (v : ℝ) : ℝ :=
  1 - Real.smoothTransition ((v - (inner t ^ 2 + margin t / 4)) / (margin t / 4))

/-- The profile of a tunnel in terms of the squared length of the bent transverse coordinates. -/
def cover (r : ℝ) : ℝ :=
  if r ^ 2 < (5 / 4) ^ 2 then 1 - Real.smoothTransition (unbendSq (5 / 4) r)
  else if r < 0 then 1 else 0

/-- The profiles of all the tunnels. -/
def coverSum (t : ℕ) (x u : ℝ) : ℝ :=
  ∑ i, cover ((x - gap t i) ^ 2 / widthSq t + u / heightSq t)

/-- The squared longitudinal coordinate on the boundary of a tunnel. -/
def level (t : ℕ) (x s u : ℝ) : ℝ := 1 - 2 * cutR t (x ^ 2 + s) * coverSum t x u

/-- **The defining function** of the reference configuration, at `(x, y, z²)`. -/
def refFn (t : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (torusFn t p.1 (p.2.1 ^ 2) + base t p.1 +
      Real.smoothTransition (-2 * level t p.1 (p.2.1 ^ 2) p.2.2 - 1)) / depth t p.1 p.2.2 -
    bendSq (reach t) (level t p.1 (p.2.1 ^ 2) p.2.2)

/-- The two functions of the torus differ by a product. -/
theorem torusFn_add_drop (t : ℕ) (x s : ℝ) : torusFn t x s + drop t x = s * (span t x - s) := by
  unfold torusFn drop span
  ring

/-! ### The profile of one tunnel -/

/-- Inside its range the profile is given by the formula. -/
theorem cover_eq {r : ℝ} (h : r ^ 2 < (5 / 4) ^ 2) :
    cover r = 1 - Real.smoothTransition (unbendSq (5 / 4) r) := if_pos h

/-- The inverse of the bend preserves the sides of `1`. -/
theorem one_le_unbendSq_iff {r : ℝ} (h : r ^ 2 < (5 / 4) ^ 2) :
    1 ≤ unbendSq (5 / 4) r ↔ 1 ≤ r := by
  conv_rhs => rw [← bendSq_unbendSq (by norm_num) h, one_le_bendSq_iff (by norm_num)]

/-- The inverse of the bend preserves the signs. -/
theorem unbendSq_nonneg_iff {r : ℝ} (h : r ^ 2 < (5 / 4) ^ 2) :
    0 ≤ unbendSq (5 / 4) r ↔ 0 ≤ r := by
  conv_rhs => rw [← bendSq_unbendSq (by norm_num) h, bendSq_nonneg_iff (by norm_num)]

/-- Beyond `1` the profile vanishes. -/
theorem cover_eq_zero {r : ℝ} (h : 1 ≤ r) : cover r = 0 := by
  unfold cover
  split_ifs with h1 h2
  · rw [Real.smoothTransition.one_of_one_le ((one_le_unbendSq_iff h1).2 h), sub_self]
  · linarith
  · rfl

/-- Below `0` the profile is one. -/
theorem cover_eq_one {r : ℝ} (h : r ≤ 0) : cover r = 1 := by
  unfold cover
  split_ifs with h1 h2
  · rw [Real.smoothTransition.zero_of_nonpos ?_, sub_zero]
    by_contra h2
    rw [not_le] at h2
    have := (unbendSq_nonneg_iff h1).1 h2.le
    rw [le_antisymm h this, unbendSq, zero_mul] at h2
    exact lt_irrefl _ h2
  · rfl
  · exfalso
    apply h1
    rw [le_antisymm h (not_lt.1 h2)]
    norm_num

/-- The profile is smooth. -/
theorem contDiff_cover : ContDiff ℝ ∞ cover := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases h : r ^ 2 < (5 / 4) ^ 2
  · refine (((contDiffAt_const (c := (1 : ℝ))).sub
      (Real.smoothTransition.contDiffAt.comp r (contDiffAt_unbendSq (by norm_num) h)))
      ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds h] with x hx
    exact cover_eq hx
  · rcases lt_or_ge r 0 with h0 | h0
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h0] with x hx
      exact cover_eq_one (le_of_lt hx)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : 1 < r := by nlinarith
      filter_upwards [Ioi_mem_nhds h1] with x hx
      exact cover_eq_zero (le_of_lt hx)

/-- The profile has values between `0` and `1`. -/
theorem cover_mem_Icc (r : ℝ) : cover r ∈ Icc (0 : ℝ) 1 := by
  unfold cover
  split_ifs
  · exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · simp
  · simp

/-- The profile decreases. -/
theorem antitone_cover : Antitone cover := by
  intro a b hab
  rcases le_or_gt 1 b with hb | hb
  · rw [cover_eq_zero hb]
    exact (cover_mem_Icc a).1
  rcases le_or_gt a 0 with ha | ha
  · rw [cover_eq_one ha]
    exact (cover_mem_Icc b).2
  have h1 : a ^ 2 < (5 / 4) ^ 2 := by nlinarith
  have h2 : b ^ 2 < (5 / 4) ^ 2 := by nlinarith
  rw [cover_eq h1, cover_eq h2, sub_le_sub_iff_left]
  refine Real.smoothTransition.monotone
    ((strictMono_bendSq (by norm_num : (1 : ℝ) < 5 / 4)).le_iff_le.1 ?_)
  rwa [bendSq_unbendSq (by norm_num) h1, bendSq_unbendSq (by norm_num) h2]

/-- The profile decreases strictly between `0` and `1`. -/
theorem deriv_cover_neg {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : deriv cover r < 0 := by
  have h : r ^ 2 < (5 / 4) ^ 2 := by nlinarith
  have hu : HasDerivAt (unbendSq (5 / 4)) (deriv (unbendSq (5 / 4)) r) r :=
    ((contDiffAt_unbendSq (by norm_num) h).differentiableAt (by simp)).hasDerivAt
  have hb : HasDerivAt (bendSq (5 / 4) ∘ unbendSq (5 / 4))
      (deriv (bendSq (5 / 4)) (unbendSq (5 / 4) r) * deriv (unbendSq (5 / 4)) r) r :=
    ((contDiff_bendSq (by norm_num)).differentiable (by simp) _).hasDerivAt.comp r hu
  have hid : HasDerivAt (bendSq (5 / 4) ∘ unbendSq (5 / 4)) 1 r := by
    refine (hasDerivAt_id r).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds h] with x hx
    exact bendSq_unbendSq (by norm_num) hx
  have hpos : 0 < deriv (unbendSq (5 / 4)) r :=
    (mul_pos_iff_of_pos_left (deriv_bendSq_pos (by norm_num) _)).1 (hb.unique hid ▸ one_pos)
  have hu0 : 0 < unbendSq (5 / 4) r := by
    unfold unbendSq
    have : 0 < (5 / 4 : ℝ) ^ 2 - r ^ 2 := by linarith
    positivity
  have hu1 : unbendSq (5 / 4) r < 1 := not_le.1 fun h2 =>
    absurd ((one_le_unbendSq_iff h).1 h2) (not_le.2 h1)
  have hc : HasDerivAt cover
      (-(deriv Real.smoothTransition (unbendSq (5 / 4) r) * deriv (unbendSq (5 / 4)) r)) r := by
    refine ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      _).hasDerivAt.comp r hu).const_sub 1).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds h] with x hx
    exact cover_eq hx
  rw [hc.deriv, neg_lt_zero]
  exact mul_pos (Real.deriv_smoothTransition_pos hu0 hu1) hpos

/-! ### The profiles of all tunnels -/

/-- Where a tunnel is felt, the point is near its chord. -/
theorem near_of_cover_ne_zero {x u : ℝ} (hu : 0 ≤ u) {i : Fin t}
    (h : cover ((x - gap t i) ^ 2 / widthSq t + u / heightSq t) ≠ 0) :
    (x - gap t i) ^ 2 < widthSq t ∧ u < heightSq t ∧ |x - gap t i| < 5 / 2 * rad t := by
  have hw := widthSq_pos t
  have hh := heightSq_pos t
  have h1 : (x - gap t i) ^ 2 / widthSq t + u / heightSq t < 1 :=
    not_le.1 fun h1 => h (cover_eq_zero h1)
  have ha : 0 ≤ (x - gap t i) ^ 2 / widthSq t := by positivity
  have hb : 0 ≤ u / heightSq t := by positivity
  have h2 : (x - gap t i) ^ 2 / widthSq t < 1 := by linarith
  rw [div_lt_one hw] at h2
  refine ⟨h2, (div_lt_one hh).1 (by linarith), abs_lt_of_sq_lt_sq ?_ ?_⟩
  · nlinarith [widthSq_le t, sq_nonneg (rad t)]
  · have := rad_pos t
    positivity

/-- At most one tunnel is felt at a point. -/
theorem coverSum_eq {x u : ℝ} (hu : 0 ≤ u) {i : Fin t}
    (h : cover ((x - gap t i) ^ 2 / widthSq t + u / heightSq t) ≠ 0) :
    coverSum t x u = cover ((x - gap t i) ^ 2 / widthSq t + u / heightSq t) := by
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)
  by_contra hne
  have h1 := (near_of_cover_ne_zero hu h).2.2
  have h2 := (near_of_cover_ne_zero hu hne).2.2
  have h3 := le_abs_gap_sub hj
  have h4 := abs_sub_le (gap t j) x (gap t i)
  rw [abs_sub_comm (gap t j) x] at h4
  linarith [rad_pos t]

/-- The sum of the profiles is between `0` and `1`. -/
theorem coverSum_mem_Icc {x u : ℝ} (hu : 0 ≤ u) : coverSum t x u ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ i, cover ((x - gap t i) ^ 2 / widthSq t + u / heightSq t) ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [coverSum_eq hu hi]
    exact cover_mem_Icc _
  · simp only [not_exists, not_not] at h
    simp [coverSum, h]

/-- Where some tunnel is felt. -/
theorem exists_of_coverSum_ne_zero {x u : ℝ} (h : coverSum t x u ≠ 0) :
    ∃ i, cover ((x - gap t i) ^ 2 / widthSq t + u / heightSq t) ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi⟩

/-- Where a tunnel is felt, the point is across the middle of the hole. -/
theorem abs_le_of_coverSum_ne_zero {x u : ℝ} (hu : 0 ≤ u) (h : coverSum t x u ≠ 0) :
    |x| ≤ 1 - 3 * rad t ∧ u < heightSq t := by
  obtain ⟨i, hi⟩ := exists_of_coverSum_ne_zero h
  obtain ⟨-, h1, h2⟩ := near_of_cover_ne_zero hu hi
  have h3 := abs_gap_le i
  have h4 := abs_add_le (x - gap t i) (gap t i)
  rw [sub_add_cancel] at h4
  exact ⟨by linarith [rad_pos t], h1⟩

/-! ### The base and the depth -/

/-- The cutoff along the axis has values between `0` and `1`. -/
theorem cutX_mem_Icc (t : ℕ) (x : ℝ) : cutX t x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The squared inner radius exceeds the square of the reach of the tunnels along the axis. -/
theorem reach_sq_lt_inner_sq (t : ℕ) : (1 - 3 * rad t) ^ 2 < inner t ^ 2 := by
  have := rad_le t
  exact pow_lt_pow_left₀ (by unfold inner; linarith [rad_pos t]) (by linarith) two_ne_zero

/-- Outside the inner circle the cutoff along the axis vanishes. -/
theorem cutX_eq_zero {x : ℝ} (h : inner t ≤ |x|) : cutX t x = 0 := by
  have hd := sub_pos.2 (reach_sq_lt_inner_sq t)
  have : inner t ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (inner_pos t).le h 2
  rw [cutX, Real.smoothTransition.one_of_one_le, sub_self]
  rw [one_le_div hd]
  exact sub_le_sub this le_rfl

/-- Across the tunnels the cutoff along the axis is one. -/
theorem cutX_eq_one {x : ℝ} (h : |x| ≤ 1 - 3 * rad t) : cutX t x = 1 := by
  have hd := sub_pos.2 (reach_sq_lt_inner_sq t)
  have : x ^ 2 ≤ (1 - 3 * rad t) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [cutX, Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) hd.le

/-- Across the tunnels the base is the drop. -/
theorem base_eq_drop {x : ℝ} (h : |x| ≤ 1 - 3 * rad t) : base t x = drop t x := by
  rw [base, cutX_eq_one h]
  ring

/-- Inside the inner circle the drop is positive. -/
theorem drop_pos {x : ℝ} (h : |x| < inner t) : 0 < drop t x := by
  have h1 : x ^ 2 < inner t ^ 2 := by
    rw [← sq_abs x]
    exact pow_lt_pow_left₀ h (abs_nonneg x) two_ne_zero
  have h2 : inner t ^ 2 < 1 := pow_lt_one₀ (inner_pos t).le (inner_lt_one t) two_ne_zero
  unfold drop
  exact mul_pos (sub_pos.2 (h1.trans_le h2.le)) (sub_pos.2 h1)

/-- The base is positive. -/
theorem base_pos (t : ℕ) (x : ℝ) : 0 < base t x := by
  obtain ⟨h0, h1⟩ := cutX_mem_Icc t x
  rcases lt_or_ge |x| (inner t) with h | h
  · have := drop_pos h
    unfold base
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2]
      norm_num
    · have := mul_pos h2 this
      exact add_pos_of_pos_of_nonneg this (sub_nonneg.2 h1)
  · rw [base, cutX_eq_zero h]
    norm_num

/-- The depth at nonnegative `u`. -/
theorem depth_eq {x u : ℝ} (hu : 0 ≤ u) : depth t x u = base t x + u := by
  rw [depth, Real.smoothTransition.zero_of_nonpos]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu)
      (base_pos t x).le

/-- The depth is positive. -/
theorem depth_pos (t : ℕ) (x u : ℝ) : 0 < depth t x u := by
  have hb := base_pos t x
  rcases le_or_gt 0 u with hu | hu
  · rw [depth_eq hu]
    exact add_pos_of_pos_of_nonneg hb hu
  · rcases le_or_gt u (-(base t x) / 2) with h | h
    · rw [depth, Real.smoothTransition.one_of_one_le]
      · linarith
      · rw [one_le_div hb]
        linarith
    · have h1 := Real.smoothTransition.nonneg (-2 * u / base t x)
      unfold depth
      nlinarith

/-- The cutoff near the inner circle has values between `0` and `1`. -/
theorem cutR_mem_Icc (t : ℕ) (v : ℝ) : cutR t v ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- Near and inside the inner circle the cutoff is one. -/
theorem cutR_eq_one {v : ℝ} (h : v ≤ inner t ^ 2 + margin t / 4) : cutR t v = 1 := by
  rw [cutR, Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by linarith [margin_pos t])

/-- Away from the inner circle the cutoff vanishes. -/
theorem cutR_eq_zero {v : ℝ} (h : inner t ^ 2 + margin t / 2 ≤ v) : cutR t v = 0 := by
  rw [cutR, Real.smoothTransition.one_of_one_le, sub_self]
  rw [one_le_div (by linarith [margin_pos t])]
  linarith

/-- The level lies between `-1` and `1`. -/
theorem level_mem_Icc {x s u : ℝ} (hu : 0 ≤ u) : level t x s u ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := cutR_mem_Icc t (x ^ 2 + s)
  obtain ⟨b0, b1⟩ := coverSum_mem_Icc (t := t) (x := x) hu
  unfold level
  constructor <;> nlinarith [mul_nonneg a0 b0, mul_le_mul a1 b1 b0 zero_le_one]

/-- In the unit disc the numerator of the defining function is nonnegative. -/
theorem torusFn_add_base_nonneg {x s : ℝ} (hs : 0 ≤ s) (h : x ^ 2 + s ≤ 1) :
    0 ≤ torusFn t x s + base t x := by
  obtain ⟨h0, h1⟩ := cutX_mem_Icc t x
  have hi : inner t ^ 2 ≤ 1 := (pow_le_one₀ (inner_pos t).le (inner_lt_one t).le)
  have hA : -1 ≤ torusFn t x s := by
    unfold torusFn
    nlinarith [sq_nonneg x, mul_nonneg (show 0 ≤ 1 - (x ^ 2 + s) from sub_nonneg.2 h)
      (show 0 ≤ x ^ 2 + s by positivity), sq_nonneg (inner t)]
  rcases lt_or_ge |x| (inner t) with hx | hx
  · have hx2 : x ^ 2 < inner t ^ 2 := by
      rw [← sq_abs x]
      exact pow_lt_pow_left₀ hx (abs_nonneg x) two_ne_zero
    have hB : 0 ≤ torusFn t x s + drop t x := by
      rw [torusFn_add_drop]
      refine mul_nonneg hs ?_
      unfold span
      linarith
    unfold base
    nlinarith [mul_nonneg h0 hB, mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ torusFn t x s + 1 from
        neg_le_iff_add_nonneg.1 hA)]
  · rw [base, cutX_eq_zero hx]
    linarith

/-! ### Smoothness and derivative -/

/-- The defining function is smooth. -/
theorem contDiff_refFn (t : ℕ) : ContDiff ℝ ∞ (refFn t) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 :=
    (contDiff_fst.comp contDiff_snd).pow 2
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcX : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => cutX t p.1 :=
    contDiff_const.sub (hT.comp (((hx.pow 2).sub contDiff_const).div_const _))
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => base t p.1 :=
    (hcX.mul ((contDiff_const.sub (hx.pow 2)).mul (contDiff_const.sub (hx.pow 2)))).add
      (contDiff_const.sub hcX)
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => depth t p.1 p.2.2 :=
    hb.add (hu.mul (contDiff_const.sub (hT.comp ((contDiff_const.mul hu).div hb
      fun p => (base_pos t _).ne'))))
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => torusFn t p.1 (p.2.1 ^ 2) :=
    (contDiff_const.sub ((hx.pow 2).add hs)).mul (((hx.pow 2).add hs).sub contDiff_const)
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => level t p.1 (p.2.1 ^ 2) p.2.2 :=
    contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub
      (hT.comp ((((hx.pow 2).add hs).sub contDiff_const).div_const _)))).mul
      (ContDiff.sum fun i _ => contDiff_cover.comp
        ((((hx.sub contDiff_const).pow 2).div_const _).add (hu.div_const _))))
  exact (((hA.add hb).add (hT.comp ((contDiff_const.mul hw).sub contDiff_const))).div hd
    fun p => (depth_pos t _ _).ne').sub ((contDiff_bendSq (one_lt_reach t)).comp hw)

/-- The smooth transition has vanishing derivative where it vanishes. -/
theorem deriv_smoothTransition_eq_zero {v : ℝ} (hv : v ≤ 0) :
    deriv Real.smoothTransition v = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
  rw [Real.smoothTransition.zero_of_nonpos hv]
  exact Real.smoothTransition.nonneg y

/-- The derivative of the defining function in the last variable, on the half-line `0 ≤ u`. -/
theorem exists_hasDerivAt_refFn {x y u : ℝ} (hu : 0 ≤ u) :
    ∃ W, 0 ≤ W ∧ (∀ i, 0 < (x - gap t i) ^ 2 / widthSq t + u / heightSq t →
        (x - gap t i) ^ 2 / widthSq t + u / heightSq t < 1 → 0 < cutR t (x ^ 2 + y ^ 2) → 0 < W) ∧
      HasDerivAt (fun v => refFn t (x, y, v))
        (-(torusFn t x (y ^ 2) + base t x +
            Real.smoothTransition (-2 * level t x (y ^ 2) u - 1)) / depth t x u ^ 2 +
          W * (-2 * deriv Real.smoothTransition (-2 * level t x (y ^ 2) u - 1) / depth t x u -
            deriv (bendSq (reach t)) (level t x (y ^ 2) u))) u := by
  set c := cutR t (x ^ 2 + y ^ 2)
  set r : Fin t → ℝ := fun i => (x - gap t i) ^ 2 / widthSq t + u / heightSq t
  have hh := heightSq_pos t
  set W := -2 * c * ∑ i, deriv cover (r i) * (1 / heightSq t)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin t)), deriv cover (r i) * (1 / heightSq t) ≤ 0 :=
    fun i _ => mul_nonpos_of_nonpos_of_nonneg antitone_cover.deriv_nonpos (by positivity)
  have hsum := Finset.sum_nonpos hterm
  have hc0 := (cutR_mem_Icc t (x ^ 2 + y ^ 2)).1
  refine ⟨W, by simp only [W]; nlinarith, fun i hi0 hi1 hc => ?_, ?_⟩
  · have h1 : deriv cover (r i) * (1 / heightSq t) < 0 :=
      mul_neg_of_neg_of_pos (deriv_cover_neg hi0 hi1) (by positivity)
    have h2 : ∑ i, deriv cover (r i) * (1 / heightSq t) < 0 := by
      refine (Finset.sum_lt_sum (g := fun _ => (0 : ℝ)) hterm
        ⟨i, Finset.mem_univ i, h1⟩).trans_le ?_
      simp
    simp only [W]
    nlinarith
  have hw : HasDerivAt (fun v => level t x (y ^ 2) v) W u := by
    have h1 : HasDerivAt (fun v => coverSum t x v)
        (∑ i, deriv cover (r i) * (1 / heightSq t)) u :=
      HasDerivAt.fun_sum fun i _ =>
        ((contDiff_cover.differentiable (by simp) _).hasDerivAt).comp u
          (((hasDerivAt_id u).div_const (heightSq t)).const_add _)
    refine ((h1.const_mul (2 * c)).const_sub 1).congr_deriv ?_
    simp only [W]
    ring
  have hd : HasDerivAt (fun v => depth t x v) 1 u := by
    have h1 : HasDerivAt (fun v => Real.smoothTransition (-2 * v / base t x)) 0 u := by
      have h2 : HasDerivAt (fun v : ℝ => -2 * v / base t x) (-2 * 1 / base t x) u :=
        ((hasDerivAt_id u).const_mul (-2 : ℝ)).div_const _
      have h3 : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (-2 * u / base t x)) (-2 * u / base t x) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      refine (h3.comp u h2).congr_deriv ?_
      rw [deriv_smoothTransition_eq_zero
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu)
            (base_pos t x).le), zero_mul]
    refine (((hasDerivAt_id u).mul (h1.const_sub 1)).const_add (base t x)).congr_deriv ?_
    simp only [id_eq, neg_zero, mul_zero, add_zero, one_mul]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu)
          (base_pos t x).le), sub_zero]
  have hz : HasDerivAt (fun v => Real.smoothTransition (-2 * level t x (y ^ 2) v - 1))
      (deriv Real.smoothTransition (-2 * level t x (y ^ 2) u - 1) * (-2 * W)) u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp u
      ((hw.const_mul (-2 : ℝ)).sub_const 1)
  have hb : HasDerivAt (fun v => bendSq (reach t) (level t x (y ^ 2) v))
      (deriv (bendSq (reach t)) (level t x (y ^ 2) u) * W) u :=
    ((contDiff_bendSq (one_lt_reach t)).differentiable (by simp) _).hasDerivAt.comp u hw
  have hdne := (depth_pos t x u).ne'
  refine (((hz.const_add (torusFn t x (y ^ 2) + base t x)).div hd hdne).sub hb).congr_deriv ?_
  field_simp
  ring

/-- The defining function decreases in the last variable over the unit disc. -/
theorem deriv_refFn_nonpos {x y u : ℝ} (hu : 0 ≤ u) (h : x ^ 2 + y ^ 2 ≤ 1) :
    deriv (fun v => refFn t (x, y, v)) u ≤ 0 := by
  obtain ⟨W, hW, -, hd⟩ := exists_hasDerivAt_refFn (t := t) (x := x) (y := y) hu
  rw [hd.deriv]
  have h1 := torusFn_add_base_nonneg (t := t) (sq_nonneg y) h
  have h2 := Real.smoothTransition.nonneg (-2 * level t x (y ^ 2) u - 1)
  have h3 : 0 ≤ deriv Real.smoothTransition (-2 * level t x (y ^ 2) u - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h4 := deriv_bendSq_pos (one_lt_reach t) (level t x (y ^ 2) u)
  have h5 := depth_pos t x u
  refine add_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    (mul_nonpos_of_nonneg_of_nonpos hW ?_)
  have : -2 * deriv Real.smoothTransition (-2 * level t x (y ^ 2) u - 1) / depth t x u ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h3) h5.le
  linarith

/-- Where it is nonnegative, the defining function decreases strictly in the last variable. -/
theorem deriv_refFn_neg {x y u : ℝ} (hu : 0 ≤ u) (h : x ^ 2 + y ^ 2 ≤ 1)
    (hf : 0 ≤ refFn t (x, y, u)) : deriv (fun v => refFn t (x, y, v)) u < 0 := by
  obtain ⟨W, hW, hWpos, hd⟩ := exists_hasDerivAt_refFn (t := t) (x := x) (y := y) hu
  rw [hd.deriv]
  have h1 := torusFn_add_base_nonneg (t := t) (sq_nonneg y) h
  have h2 := Real.smoothTransition.nonneg (-2 * level t x (y ^ 2) u - 1)
  have h3 : 0 ≤ deriv Real.smoothTransition (-2 * level t x (y ^ 2) u - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h4 := deriv_bendSq_pos (one_lt_reach t) (level t x (y ^ 2) u)
  have h5 := depth_pos t x u
  have h6 : -2 * deriv Real.smoothTransition (-2 * level t x (y ^ 2) u - 1) / depth t x u ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h3) h5.le
  by_cases hN : 0 < torusFn t x (y ^ 2) + base t x +
      Real.smoothTransition (-2 * level t x (y ^ 2) u - 1)
  · exact add_neg_of_neg_of_nonpos (div_neg_of_neg_of_pos (neg_neg_of_pos hN) (pow_pos h5 2))
      (mul_nonpos_of_nonneg_of_nonpos hW (sub_nonpos.2 (h6.trans h4.le)))
  have hN0 : torusFn t x (y ^ 2) + base t x = 0 := by linarith
  have hζ : Real.smoothTransition (-2 * level t x (y ^ 2) u - 1) = 0 := by linarith
  have hlev : -(1 / 2) ≤ level t x (y ^ 2) u := by
    linarith [Real.smoothTransition.zero_iff_nonpos.1 hζ]
  simp only [refFn, hN0, hζ, add_zero, zero_div, zero_sub, neg_nonneg] at hf
  have hlev0 : level t x (y ^ 2) u ≤ 0 := by
    rw [← (strictMono_bendSq (one_lt_reach t)).le_iff_le, bendSq_zero]
    exact hf
  have hc : cutR t (x ^ 2 + y ^ 2) = 1 := by
    refine cutR_eq_one (not_lt.1 fun hlt => ?_)
    rcases lt_or_ge (x ^ 2 + y ^ 2) (inner t ^ 2 + margin t / 2) with h7 | h7
    · have : 0 < torusFn t x (y ^ 2) :=
        mul_pos (by unfold margin at h7; nlinarith [inner_lt_one t, inner_pos t])
          (by linarith [margin_pos t])
      linarith [base_pos t x]
    · rw [level, cutR_eq_zero h7] at hlev0
      linarith
  rw [level, hc, mul_one] at hlev hlev0
  have hne : coverSum t x u ≠ 0 := fun h0 => by rw [h0] at hlev0; linarith
  obtain ⟨i, hi⟩ := exists_of_coverSum_ne_zero hne
  rw [coverSum_eq hu hi] at hlev hlev0
  have hW' : 0 < W := hWpos i
    (not_le.1 fun h0 => by rw [cover_eq_one h0] at hlev; exact hlev.not_gt (by norm_num))
    (not_le.1 fun h0 => hi (cover_eq_zero h0)) (by rw [hc]; exact one_pos)
  rw [hN0, hζ, add_zero, neg_zero, zero_div, zero_add]
  exact mul_neg_of_pos_of_neg hW' (sub_neg.2 (h6.trans_lt h4))

end Manifold3.TunnelFilling
