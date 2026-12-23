/-
The turns of a smoothing in the sphere coordinates of a box.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SphereChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The turns in sphere coordinates

With `W = v ^ 2` the turns are `(± √D, ± v / √D)` for a profile `D` which follows the great circle
`ζ.re = 0` through `(± i, 0)` near `W = 0`, is `1` up to `15 / 16` and `W` from `17 / 16` on.
Along such a turn the height `ζ.im` decreases, and from `17 / 16` on the share of `ζ.re` among the
two other coordinates increases.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.turnSq`: the profile.
* `SeibergWitten.TorsionSide.BallCut.turnHeightSq`: the square of the height at the parameter `W`.

## Main results

* `SeibergWitten.TorsionSide.BallCut.toBall_turn`: the turns in sphere coordinates.
* `SeibergWitten.TorsionSide.BallCut.exists_deriv_turnHeightSq_neg`: the height decreases.
-/

open Set Filter Complex MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The primitive of the step. -/
def stepPrimitive (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.smoothTransition t

theorem hasDerivAt_stepPrimitive (x : ℝ) :
    HasDerivAt stepPrimitive (Real.smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    Real.smoothTransition.continuousAt

theorem contDiff_stepPrimitive : ContDiff ℝ ∞ stepPrimitive := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_stepPrimitive x).differentiableAt, ?_⟩
  rw [show deriv stepPrimitive = Real.smoothTransition from
    funext fun x => (hasDerivAt_stepPrimitive x).deriv]
  exact Real.smoothTransition.contDiff

theorem stepPrimitive_of_nonpos {x : ℝ} (hx : x ≤ 0) : stepPrimitive x = 0 := by
  rw [stepPrimitive, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge hx] at ht
  exact Real.smoothTransition.zero_of_nonpos ht.2

theorem stepPrimitive_of_one_le {x : ℝ} (hx : 1 ≤ x) : stepPrimitive x = x - 1 / 2 := by
  have hi : ∀ a b, IntervalIntegrable Real.smoothTransition volume a b := fun a b =>
    Real.smoothTransition.continuous.intervalIntegrable a b
  have h1 : ∫ t in (0 : ℝ)..1, Real.smoothTransition t = 1 / 2 := by
    have hsymm : ∀ t : ℝ, Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := fun t => by
      have := Real.smoothTransition.pos_denom t
      rw [Real.smoothTransition, Real.smoothTransition, show 1 - (1 - t) = t by ring,
        add_comm (expNegInvGlue (1 - t))]
      field_simp
      ring
    have h := intervalIntegral.integral_comp_sub_left Real.smoothTransition (1 : ℝ)
      (a := 0) (b := 1)
    simp only [hsymm, sub_self, sub_zero] at h
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi 0 1),
      intervalIntegral.integral_const] at h
    simp at h
    linarith
  rw [stepPrimitive, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 x), h1,
    intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_,
    intervalIntegral.integral_const]
  · simp
    ring
  · rw [uIcc_of_le hx] at ht
    exact Real.smoothTransition.one_of_one_le ht.1

theorem stepPrimitive_nonneg (x : ℝ) : 0 ≤ stepPrimitive x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [stepPrimitive_of_nonpos hx]
  · exact intervalIntegral.integral_nonneg hx.le fun t _ => Real.smoothTransition.nonneg t

/-- Not more than the parameter past `0`. -/
theorem stepPrimitive_le {x : ℝ} (hx : 0 ≤ x) : stepPrimitive x ≤ x := by
  refine (intervalIntegral.integral_mono_on hx
    (Real.smoothTransition.continuous.intervalIntegrable _ _) intervalIntegrable_const
    fun t _ => Real.smoothTransition.le_one t).trans (le_of_eq ?_)
  simp

/-- It dominates the shift of the parameter. -/
theorem sub_le_stepPrimitive (x : ℝ) : x - 1 / 2 ≤ stepPrimitive x := by
  have h : Antitone fun y => stepPrimitive y - (y - 1 / 2) := by
    refine antitone_of_deriv_nonpos
      ((contDiff_stepPrimitive.differentiable (by simp)).sub (differentiable_id.sub_const _))
      fun y => ?_
    have hd : HasDerivAt (fun t => stepPrimitive t - (t - 1 / 2))
        (Real.smoothTransition y - 1) y :=
      (hasDerivAt_stepPrimitive y).fun_sub ((hasDerivAt_id y).sub_const (1 / 2))
    rw [hd.deriv]
    linarith [Real.smoothTransition.le_one y]
  rcases le_or_gt 1 x with hx | hx
  · rw [stepPrimitive_of_one_le hx]
  · have := h hx.le
    simp only [stepPrimitive_of_one_le le_rfl] at this
    linarith

/-- The rounded maximum of `1` and `W`. -/
def roundMax (W : ℝ) : ℝ :=
  1 + 1 / 8 * stepPrimitive (8 * (W - 15 / 16))

/-- The profile of the turns: on `[0, e]` that of the great circle. -/
def turnSq (e W : ℝ) : ℝ :=
  if W < 1 / 2 then
    (1 - Real.smoothTransition ((W - e) / e)) * ((1 + √(1 - W)) / 2) +
      Real.smoothTransition ((W - e) / e)
  else roundMax W

theorem roundMax_of_le {W : ℝ} (hW : W ≤ 15 / 16) : roundMax W = 1 := by
  rw [roundMax, stepPrimitive_of_nonpos (by linarith), mul_zero, add_zero]

theorem roundMax_of_ge {W : ℝ} (hW : 17 / 16 ≤ W) : roundMax W = W := by
  rw [roundMax, stepPrimitive_of_one_le (by linarith)]
  ring

theorem hasDerivAt_roundMax (W : ℝ) :
    HasDerivAt roundMax (Real.smoothTransition (8 * (W - 15 / 16))) W := by
  have h := (((hasDerivAt_stepPrimitive (8 * (W - 15 / 16))).comp W
    (((hasDerivAt_id W).sub_const (15 / 16)).const_mul 8)).const_mul (1 / 8)).const_add 1
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

theorem one_le_roundMax (W : ℝ) : 1 ≤ roundMax W := by
  have := stepPrimitive_nonneg (8 * (W - 15 / 16))
  simp only [roundMax]
  linarith

theorem self_le_roundMax (W : ℝ) : W ≤ roundMax W := by
  have := sub_le_stepPrimitive (8 * (W - 15 / 16))
  simp only [roundMax]
  linarith

theorem roundMax_le {W : ℝ} (hW : W ≤ 17 / 16) : roundMax W ≤ 9 / 8 := by
  rcases le_or_gt W (15 / 16) with h | h
  · rw [roundMax_of_le h]
    norm_num
  · have := stepPrimitive_le (show 0 ≤ 8 * (W - 15 / 16) by linarith)
    simp only [roundMax]
    linarith

variable {e : ℝ}

theorem turnSq_eventuallyEq_roundMax (he : 0 < e) (he4 : e ≤ 1 / 5) {W : ℝ} (hW : 2 * e < W) :
    turnSq e =ᶠ[𝓝 W] roundMax := by
  filter_upwards [Ioi_mem_nhds hW] with y hy
  rw [turnSq]
  split_ifs with h
  · rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ he]; linarith [mem_Ioi.1 hy]),
      roundMax_of_le (by linarith)]
    ring
  · rfl

theorem turnSq_of_le {W : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 5) (hW : W ≤ e) :
    turnSq e W = (1 + √(1 - W)) / 2 := by
  rw [turnSq, if_pos (by linarith), Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
  ring

theorem turnSq_of_ge {W : ℝ} (hW : 17 / 16 ≤ W) : turnSq e W = W := by
  rw [turnSq, if_neg (by linarith), roundMax_of_ge hW]

theorem contDiff_turnSq (he : 0 < e) (he4 : e ≤ 1 / 5) : ContDiff ℝ ∞ (turnSq e) := by
  refine contDiff_iff_contDiffAt.2 fun W => ?_
  rcases lt_or_ge W (1 / 2) with h | h
  · have hst : ContDiffAt ℝ ∞ (fun y => Real.smoothTransition ((y - e) / e)) W :=
      Real.smoothTransition.contDiffAt.comp W ((contDiffAt_id.sub contDiffAt_const).div_const _)
    have hf : ContDiffAt ℝ ∞ (fun y => (1 - Real.smoothTransition ((y - e) / e)) *
        ((1 + √(1 - y)) / 2) + Real.smoothTransition ((y - e) / e)) W :=
      ((contDiffAt_const.sub hst).mul ((contDiffAt_const.add
        ((contDiffAt_const.sub contDiffAt_id).sqrt (by
          show 1 - W ≠ 0
          linarith))).div_const _)).add hst
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_pos hy
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_stepPrimitive.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))).contDiffAt.congr_of_eventuallyEq
      (turnSq_eventuallyEq_roundMax he he4 (by linarith))

/-- On `[0, 1 / 2)` the profile lies between the great circle and `1`. -/
theorem turnSq_low_bounds {W : ℝ} (hW : 0 ≤ W) (hW2 : W < 1 / 2) :
    (1 + √(1 - W)) / 2 ≤ turnSq e W ∧ turnSq e W ≤ 1 := by
  have h1 : √(1 - W) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have ht := Real.smoothTransition.nonneg ((W - e) / e)
  have ht1 := Real.smoothTransition.le_one ((W - e) / e)
  rw [turnSq, if_pos hW2]
  constructor <;> nlinarith

theorem one_sub_le_sqrt {W : ℝ} (hW : 0 ≤ W) (hW1 : W ≤ 1) : 1 - W ≤ √(1 - W) :=
  Real.le_sqrt_of_sq_le (by nlinarith)

theorem turnSq_ge (W : ℝ) (hW : 0 ≤ W) : 3 / 4 ≤ turnSq e W ∧ W ≤ turnSq e W := by
  rcases lt_or_ge W (1 / 2) with h | h
  · have h1 := one_sub_le_sqrt hW (by linarith)
    have h2 := (turnSq_low_bounds (e := e) hW h).1
    constructor <;> linarith
  · rw [turnSq, if_neg (not_lt.2 h)]
    exact ⟨by linarith [one_le_roundMax W], self_le_roundMax W⟩

theorem turnSq_le {W : ℝ} (hW : 0 ≤ W) (hW1 : W ≤ 17 / 16) : turnSq e W ≤ 9 / 8 := by
  rcases lt_or_ge W (1 / 2) with h | h
  · linarith [(turnSq_low_bounds (e := e) hW h).2]
  · rw [turnSq, if_neg (not_lt.2 h)]
    exact roundMax_le hW1

/-- `4 D (D - 1) + W`, which is the numerator of the first coordinate, is not negative, and is
zero on `[0, e]`. -/
theorem turnNum_nonneg {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ 4 * turnSq e W * (turnSq e W - 1) + W := by
  rcases lt_or_ge W (1 / 2) with h | h
  · obtain ⟨h2, -⟩ := turnSq_low_bounds (e := e) hW h
    have hs := Real.sq_sqrt (show 0 ≤ 1 - W by linarith)
    nlinarith [Real.sqrt_nonneg (1 - W)]
  · rw [turnSq, if_neg (not_lt.2 h)]
    nlinarith [one_le_roundMax W]

theorem turnNum_of_le (he : 0 < e) (he4 : e ≤ 1 / 5) {W : ℝ} (hWe : W ≤ e) :
    4 * turnSq e W * (turnSq e W - 1) + W = 0 := by
  rw [turnSq_of_le he he4 hWe]
  linear_combination Real.sq_sqrt (show 0 ≤ 1 - W by linarith)

/-- The point of a turn in sphere coordinates. -/
theorem toBall_turn {D W v σ : ℝ} (hD : 0 < D) (hW : v ^ 2 = W) (hWD : W ≤ 2 * D)
    (hσ : σ = 1 ∨ σ = -1) :
    toBall (σ * √D, ((σ * (v / √D) : ℝ) : ℂ)) =
      ((((4 * D * (D - 1) + W) / (4 * D * (1 + D)) : ℝ) : ℂ) +
          ((σ * √D * ((8 * D - W) / (4 * D * (1 + D))) : ℝ) : ℂ) * I,
        ((σ * (√((8 * D - W) / (4 * D * (1 + D))) / 2) * (v / √D) : ℝ) : ℂ)) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hz : ‖((σ * (v / √D) : ℝ) : ℂ)‖ ^ 2 = W / D := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt hD.le, hσ2, hW,
      one_mul]
  have hWD' : W / D ≤ 2 := (div_le_iff₀ hD).2 hWD
  have hW0 : 0 ≤ W := hW ▸ sq_nonneg v
  have hlev : levelOf (W / D) = W / D + 5 := by
    have := levelOf_levelHeight (q := W / D + 5) (by linarith)
    rwa [levelHeight_of_le (by linarith), add_sub_cancel_right] at this
  have hk : levelRatio (W / D + 5) = 1 := by
    simp [levelRatio, Real.smoothTransition.zero_of_nonpos (show W / D + 5 - 7 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show W / D + 5 - 10 ≤ 0 by linarith)]
  have hu : (σ * √D) ^ 2 = D := by rw [mul_pow, Real.sq_sqrt hD.le, hσ2, one_mul]
  have ha : (13 - (W / D + 5)) / (4 * (1 + D)) = (8 * D - W) / (4 * D * (1 + D)) := by
    field_simp
    ring
  simp only [toBall, hz, hlev, hk, hu, ha]
  refine Prod.mk.injEq _ _ _ _ ▸ ⟨?_, ?_⟩
  · rw [mul_comm _ (σ * √D)]
    congr 2
    field_simp
    ring
  · show √((8 * D - W) / (4 * D * (1 + D)) / (4 * 1)) • ((σ * (v / √D) : ℝ) : ℂ) = _
    rw [Complex.real_smul, ← ofReal_mul, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num,
      Real.sqrt_div' _ (sq_nonneg 2), Real.sqrt_sq two_pos.le]
    congr 1
    ring

/-- The square of the height along a turn. -/
def turnHeightSq (e W : ℝ) : ℝ :=
  (8 * turnSq e W - W) ^ 2 / (16 * turnSq e W * (1 + turnSq e W) ^ 2)

/-- The sign of the derivative of the height along a turn. -/
theorem bracket_neg {D d W : ℝ} (hD : 1 ≤ D) (hWD : W ≤ D) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hor : 1 < D ∨ W < 1) :
    d * (8 * D - 8 * D ^ 2 + W * (1 + 3 * D)) - 2 * D * (1 + D) < 0 := by
  have hb : 8 * D - 8 * D ^ 2 + W * (1 + 3 * D) - 2 * D * (1 + D) ≤ 7 * D * (1 - D) := by
    nlinarith
  have hb' : 8 * D - 8 * D ^ 2 + W * (1 + 3 * D) - 2 * D * (1 + D) < 0 := by
    rcases hor with h | h <;> nlinarith
  rcases hd1.eq_or_lt with rfl | hlt
  · linarith
  · nlinarith [mul_nonneg hd (sub_nonneg.2 hb'.le)]

/-- For a small bound of the great circle the height decreases along the turns. -/
theorem exists_deriv_turnHeightSq_neg : ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 / 5 ∧
    ∀ e, 0 < e → e ≤ e₀ → ∀ W, 0 ≤ W → deriv (turnHeightSq e) W < 0 := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
    have hc : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    rcases lt_or_ge t (-1) with h | h
    · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) (eventually_of_mem (Iio_mem_nhds h)
        fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hs])), deriv_const]
      simp
    rcases lt_or_ge 2 t with h' | h'
    · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (eventually_of_mem (Ioi_mem_nhds h')
        fun s hs => Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs])), deriv_const]
      simp
    exact (hC t ⟨h, h'⟩).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨1 / (10 * (C + 1)), by positivity,
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith), fun e he hee W hW => ?_⟩
  have hee' : e * (10 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hee
  have he4 : e ≤ 1 / 5 := by nlinarith
  set D := turnSq e W with hD
  have hD0 : 3 / 4 ≤ D := (turnSq_ge W hW).1
  obtain ⟨d, hd, hsign⟩ : ∃ d, HasDerivAt (turnSq e) d W ∧
      d * (8 * D - 8 * D ^ 2 + W * (1 + 3 * D)) - 2 * D * (1 + D) < 0 := by
    rcases lt_or_ge (2 * e) W with h | h
    · have heq := turnSq_eventuallyEq_roundMax he he4 h
      refine ⟨_, (hasDerivAt_roundMax W).congr_of_eventuallyEq heq, ?_⟩
      rw [hD, heq.self_of_nhds]
      refine bracket_neg (one_le_roundMax W) (self_le_roundMax W)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_
      rcases lt_or_ge W 1 with h1 | h1
      · exact Or.inr h1
      · refine Or.inl ?_
        rcases le_or_gt (17 / 16) W with h2 | h2
        · rw [roundMax_of_ge h2]
          linarith
        · have := sub_le_stepPrimitive (8 * (W - 15 / 16))
          simp only [roundMax]
          have : 0 < stepPrimitive (8 * (W - 15 / 16)) := by
            refine intervalIntegral.intervalIntegral_pos_of_pos_on
              (Real.smoothTransition.continuous.intervalIntegrable _ _) (fun t ht => ?_)
              (by linarith)
            exact Real.smoothTransition.pos_of_pos ht.1
          linarith
    · have hW2 : W < 1 / 2 := by linarith
      have h1W : 0 < 1 - W := by linarith
      set τ := fun y => Real.smoothTransition ((y - e) / e) with hτdef
      have hτ : HasDerivAt τ (deriv Real.smoothTransition ((W - e) / e) * (1 / e)) W :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp W
          (((hasDerivAt_id W).sub_const e).div_const e)
      have hs : HasDerivAt (fun y => (1 + √(1 - y)) / 2) (-1 / (4 * √(1 - W))) W :=
        ((((hasDerivAt_id W).const_sub 1).sqrt h1W.ne').const_add 1 |>.div_const 2).congr_deriv
          (by simp; ring)
      have hd : HasDerivAt (turnSq e)
          (-(deriv Real.smoothTransition ((W - e) / e) * (1 / e)) * ((1 + √(1 - W)) / 2) +
            (1 - τ W) * (-1 / (4 * √(1 - W))) +
            deriv Real.smoothTransition ((W - e) / e) * (1 / e)) W :=
        (((hτ.const_sub 1).mul hs).add hτ).congr_of_eventuallyEq
          (eventually_of_mem (Iio_mem_nhds hW2) fun y hy => if_pos hy)
      refine ⟨_, hd, ?_⟩
      obtain ⟨hlo, hhi⟩ := turnSq_low_bounds (e := e) hW hW2
      have hsqrt := one_sub_le_sqrt hW (by linarith : W ≤ 1)
      have hs1 : √(1 - W) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      rw [← hD] at hlo hhi
      set t' := deriv Real.smoothTransition ((W - e) / e)
      set y := t' * (1 / e) * (1 - (1 + √(1 - W)) / 2) with hy
      have hyC : y ≤ C := by
        have h1 : 0 ≤ 1 - (1 + √(1 - W)) / 2 := by linarith
        have h2 : 1 / e * (1 - (1 + √(1 - W)) / 2) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one he]
          linarith
        have h3 : 0 ≤ 1 / e * (1 - (1 + √(1 - W)) / 2) := by positivity
        rw [hy, mul_assoc]
        calc t' * _ ≤ C * _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC _)) h3
          _ ≤ C := mul_le_of_le_one_right hC0 h2
      have hneg : (1 - τ W) * (-1 / (4 * √(1 - W))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.smoothTransition.le_one _))
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have hbr : 0 ≤ 8 * D - 8 * D ^ 2 + W * (1 + 3 * D) := by nlinarith
      have hbr' : 8 * D - 8 * D ^ 2 + W * (1 + 3 * D) ≤ 8 * W := by nlinarith
      have hsum : -(t' * (1 / e)) * ((1 + √(1 - W)) / 2) + (1 - τ W) * (-1 / (4 * √(1 - W))) +
          t' * (1 / e) ≤ C := by
        have : y = t' * (1 / e) - t' * (1 / e) * ((1 + √(1 - W)) / 2) := by rw [hy]; ring
        linarith
      refine sub_neg.2 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum hbr) ?_)
      nlinarith [mul_le_mul_of_nonneg_left hbr' hC0, mul_le_mul_of_nonneg_left h hC0]
  have hden : 16 * D * (1 + D) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y => (8 * turnSq e y - y) ^ 2)
      (2 * (8 * D - W) * (8 * d - 1)) W := by
    simpa using ((hd.const_mul 8).fun_sub (hasDerivAt_id W)).fun_pow 2
  have h2 : HasDerivAt (fun y => 16 * turnSq e y * (1 + turnSq e y) ^ 2)
      (16 * d * (1 + D) ^ 2 + 16 * D * (2 * (1 + D) * d)) W := by
    simpa using (hd.const_mul 16).fun_mul ((hd.const_add 1).fun_pow 2)
  have h3 : HasDerivAt (turnHeightSq e) _ W := h1.fun_div h2 hden
  rw [h3.deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h8 : 0 < 8 * D - W := by
    have := (turnSq_ge (e := e) W hW).2
    linarith
  have key : 2 * (8 * D - W) * (8 * d - 1) * (16 * D * (1 + D) ^ 2) -
      (8 * D - W) ^ 2 * (16 * d * (1 + D) ^ 2 + 16 * D * (2 * (1 + D) * d)) =
      16 * (8 * D - W) * (1 + D) *
        (d * (8 * D - 8 * D ^ 2 + W * (1 + 3 * D)) - 2 * D * (1 + D)) := by
    ring
  rw [key]
  exact mul_neg_of_pos_of_neg (by positivity) hsign

end SeibergWitten.TorsionSide.BallCut

end
