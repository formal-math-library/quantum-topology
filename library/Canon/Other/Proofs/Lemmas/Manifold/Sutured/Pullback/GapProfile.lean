import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightCap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The profile of a child in a gap

The height of a capped handle, scaled to squared radius `r`, is at least `r - 1` exactly off a
circle: in the middle by the inverse of the increasing height `s - 1 + capGain s` on the axis, at
the ends by the profile of the handle. This gives the profile of a child of a straight cap.

## Main definitions

* `Canon.Sutured.capLevel`, `Canon.Sutured.gapFactor`, `Canon.Sutured.gapProfile`

## Main results

* `Canon.Sutured.deriv_gapFactor_neg`, `Canon.Sutured.le_cappedHeight_iff`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff

namespace Canon.Sutured

theorem contDiff_capGain : ContDiff ℝ ∞ capGain :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem capGain_nonneg (s : ℝ) : 0 ≤ capGain s :=
  mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)

theorem capGain_eq_zero_iff {s : ℝ} : capGain s = 0 ↔ 4 ≤ s := by
  refine ⟨fun h => not_lt.1 fun hs => ?_, fun h => ?_⟩
  · have := expNegInvGlue.pos_of_pos (sub_pos.2 hs)
    rw [capGain] at h
    linarith
  · rw [capGain, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The gain is at least nine eighths at zero. -/
theorem le_capGain_zero : 9 / 8 ≤ capGain 0 := by
  have h := add_one_le_exp (-(4 : ℝ)⁻¹)
  simp only [capGain, expNegInvGlue, sub_zero, if_neg (show ¬(4 : ℝ) ≤ 0 by norm_num)]
  linarith

private theorem capGain_le (s : ℝ) : capGain s ≤ 3 / 2 := by
  have h : expNegInvGlue (4 - s) ≤ 1 := by
    unfold expNegInvGlue
    split_ifs with hs
    · exact zero_le_one
    · exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 hs).le))
  rw [capGain]
  linarith

private theorem hasDerivAt_capGain {s : ℝ} (hs : s < 4) :
    HasDerivAt capGain (-(capGain s / (4 - s) ^ 2)) s := by
  have h4 : 0 < 4 - s := sub_pos.2 hs
  have he : HasDerivAt (fun y : ℝ => exp (-y⁻¹)) (exp (-(4 - s)⁻¹) * ((4 - s) ^ 2)⁻¹) (4 - s) := by
    simpa using (hasDerivAt_inv h4.ne').neg.exp
  have h := ((he.congr_of_eventuallyEq (f₁ := expNegInvGlue) (by
    filter_upwards [eventually_gt_nhds h4] with y hy
    simp [expNegInvGlue, not_le.2 hy])).comp s
      ((hasDerivAt_id s).const_sub 4)).const_mul (3 / 2 : ℝ)
  refine h.congr_deriv ?_
  simp only [capGain, expNegInvGlue, not_le.2 h4, if_false]
  field_simp

private theorem deriv_capGain_gt (s : ℝ) : -1 < deriv capGain s := by
  rcases lt_or_ge s 4 with hs | hs
  · rw [(hasDerivAt_capGain hs).deriv, neg_lt_neg_iff, capGain, expNegInvGlue,
      if_neg (by linarith)]
    set u := 4 - s
    have hu : 0 < u := sub_pos.2 hs
    have h1 : 27 / 10 * (u⁻¹ / 2) ≤ exp (u⁻¹ / 2) := by
      have h := mul_le_mul (show (27 / 10 : ℝ) ≤ exp 1 by linarith [exp_one_gt_d9])
        (add_one_le_exp (u⁻¹ / 2 - 1)) (by rw [sub_add_cancel]; positivity) (exp_pos 1).le
      rwa [sub_add_cancel, ← exp_add, add_sub_cancel] at h
    have h2 : (27 / 20) ^ 2 * u⁻¹ ^ 2 ≤ exp u⁻¹ := by
      have h := pow_le_pow_left₀ (by positivity) h1 2
      rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (u⁻¹ / 2) = u⁻¹ by push_cast; ring] at h
      linarith
    rw [exp_neg, show 3 / 2 * (exp u⁻¹)⁻¹ / u ^ 2 = 3 / 2 * u⁻¹ ^ 2 / exp u⁻¹ by field_simp,
      div_lt_one (exp_pos _)]
    nlinarith [pow_pos (inv_pos.2 hu) 2]
  · rw [IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y =>
      (capGain_eq_zero_iff.2 hs).trans_le (capGain_nonneg y))]
    norm_num

private theorem contDiff_level : ContDiff ℝ ∞ fun s => s - 1 + capGain s :=
  (contDiff_id.sub contDiff_const).add contDiff_capGain

private theorem hasDerivAt_level (s : ℝ) :
    HasDerivAt (fun s => s - 1 + capGain s) (1 + deriv capGain s) s :=
  ((hasDerivAt_id s).sub_const 1).add ((contDiff_capGain.differentiable (by simp)) s).hasDerivAt

private theorem strictMono_level : StrictMono fun s => s - 1 + capGain s :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_level s).deriv]
    linarith [deriv_capGain_gt s]

/-- The height on the axis of a capped handle as a function of the squared radius. -/
def capLevel : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective _ strictMono_level (contDiff_level.continuous.surjective
    (tendsto_atTop_mono (fun s => (by linarith [capGain_nonneg s] : s + -1 ≤ s - 1 + capGain s))
      (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    (tendsto_atBot_mono (fun s => (by linarith [capGain_le s] : s - 1 + capGain s ≤ s + 1 / 2))
      (tendsto_atBot_add_const_right _ (1 / 2) tendsto_id)))).toHomeomorph

theorem capLevel_apply (s : ℝ) : capLevel s = s - 1 + capGain s := rfl

theorem strictMono_capLevel : StrictMono capLevel := strictMono_level

theorem contDiff_capLevel_symm : ContDiff ℝ ∞ capLevel.symm :=
  capLevel.contDiff_symm_deriv (f' := fun s => 1 + deriv capGain s)
    (fun s => by linarith [deriv_capGain_gt s]) hasDerivAt_level contDiff_level

/-- The profile in the middle for the squared radius `r`. -/
def gapFactor (r : ℝ) : ℝ := 1 - capLevel.symm (r - 1) / r

theorem contDiffOn_gapFactor : ContDiffOn ℝ ∞ gapFactor (Ioi 0) :=
  contDiffOn_const.sub ((contDiff_capLevel_symm.comp
    (contDiff_id.sub contDiff_const)).contDiffOn.div contDiffOn_id fun _ h => ne_of_gt h)

theorem gapFactor_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ gapFactor r := by
  rw [gapFactor, sub_nonneg, div_le_one hr, ← strictMono_capLevel.le_iff_le,
    Homeomorph.apply_symm_apply, capLevel_apply]
  linarith [capGain_nonneg r]

theorem gapFactor_eq_zero_iff {r : ℝ} (hr : 0 < r) : gapFactor r = 0 ↔ 4 ≤ r := by
  rw [gapFactor, sub_eq_zero, eq_comm, div_eq_one_iff_eq hr.ne', ← capLevel.injective.eq_iff,
    Homeomorph.apply_symm_apply, capLevel_apply, left_eq_add, capGain_eq_zero_iff]

theorem one_lt_gapFactor {r : ℝ} (hr : 0 < r) (h : r ≤ 11 / 10) : 1 < gapFactor r := by
  have : capLevel.symm (r - 1) < 0 := by
    rw [← strictMono_capLevel.lt_iff_lt, Homeomorph.apply_symm_apply, capLevel_apply]
    linarith [le_capGain_zero]
  rw [gapFactor]
  linarith [div_neg_of_neg_of_pos this hr]

/-- Above squared radius one the profile in the middle falls until it vanishes. -/
theorem deriv_gapFactor_neg {r : ℝ} (h1 : 1 < r) (h4 : r < 4) : deriv gapFactor r < 0 := by
  obtain ⟨hr, y, hy⟩ : 0 < r ∧ ∃ y, y = capLevel.symm (r - 1) := ⟨by linarith, _, rfl⟩
  have hy' : capLevel y = r - 1 := by rw [hy, Homeomorph.apply_symm_apply]
  have hy4 : y < 4 := by
    rw [← strictMono_capLevel.lt_iff_lt, hy', capLevel_apply, capGain_eq_zero_iff.2 le_rfl]
    linarith
  set Y' := deriv capLevel.symm (r - 1)
  have hY : HasDerivAt capLevel.symm Y' (r - 1) :=
    ((contDiff_capLevel_symm.differentiable (by simp)) _).hasDerivAt
  have hinv : (1 + deriv capGain y) * Y' = 1 := by
    have h := (hasDerivAt_level y).comp_of_eq (r - 1) hY hy
    rw [show (fun s => s - 1 + capGain s) ∘ capLevel.symm = id from
      funext capLevel.apply_symm_apply] at h
    exact h.unique (hasDerivAt_id _)
  have hk := (hasDerivAt_capGain hy4).deriv
  have hpos : 0 < capGain y - y * deriv capGain y := by
    have hk0 : 0 < capGain y :=
      (capGain_nonneg y).lt_of_ne fun h => (capGain_eq_zero_iff.1 h.symm).not_gt hy4
    have h4 : 0 < (4 - y) ^ 2 := by have := sub_pos.2 hy4; positivity
    rw [hk, show capGain y - y * -(capGain y / (4 - y) ^ 2) =
      capGain y * ((4 - y) ^ 2 + y) / (4 - y) ^ 2 by
        rw [eq_div_iff h4.ne', sub_mul, mul_assoc, neg_mul, div_mul_cancel₀ _ h4.ne']; ring]
    exact div_pos (mul_pos hk0 (by nlinarith [sq_nonneg (2 * y - 7)])) h4
  have hd : HasDerivAt gapFactor (-((Y' * r - y) / r ^ 2)) r := by
    refine (((hY.comp_sub_const r 1).div (hasDerivAt_id r) hr.ne').const_sub 1).congr_deriv ?_
    rw [← hy, id_eq, mul_one]
  rw [hd.deriv, neg_lt_zero]
  refine div_pos ?_ (by positivity)
  have hY0 : 0 < Y' := by
    rcases le_or_gt Y' 0 with h | h
    · nlinarith [deriv_capGain_gt y, mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 1 + deriv capGain y by linarith [deriv_capGain_gt y]) h]
    · exact h
  have hr' : r = y + capGain y := by rw [capLevel_apply] at hy'; linarith
  calc Y' * r - y = Y' * (capGain y - y * deriv capGain y) +
        y * ((1 + deriv capGain y) * Y' - 1) := by rw [hr']; ring
    _ > 0 := by rw [hinv, sub_self, mul_zero, add_zero]; exact mul_pos hY0 hpos

/-- The profile of a child at level `t` and squared radius `r`: in the middle that of the gain,
at the ends that of the handle. -/
def gapProfile (τ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  (1 - smoothTransition ((t ^ 2 - 9 / 25) * 8)) * gapFactor r +
    smoothTransition ((t ^ 2 - 9 / 25) * 8) * τ t / r

theorem gapProfile_of_le {τ : ℝ → ℝ} {t : ℝ} (ht : t ^ 2 ≤ 9 / 25) (r : ℝ) :
    gapProfile τ t r = gapFactor r := by
  rw [gapProfile, smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem gapProfile_of_ge {τ : ℝ → ℝ} {t : ℝ} (ht : 97 / 200 ≤ t ^ 2) (r : ℝ) :
    gapProfile τ t r = τ t / r := by
  rw [gapProfile, smoothTransition.one_of_one_le (by linarith)]
  simp

/-- The capped height at the scaled radius is at least `r - 1` exactly off the circle of the
profile, if `r` is near one off the middle and below the handle there. -/
theorem le_cappedHeight_iff {τ : ℝ → ℝ} {t r : ℝ} (hr : 1 < r)
    (hout : 9 / 25 < t ^ 2 → r ≤ 11 / 10 ∧ (t ^ 2 < 97 / 200 → r < τ t)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    r - 1 ≤ cappedHeight τ ((√r : ℂ) * z, t) ↔ 0 ≤ ‖z‖ ^ 2 - 1 + gapProfile τ t r := by
  have hr0 : 0 < r := by linarith
  have hn : ‖(√r : ℂ) * z‖ ^ 2 = r * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt hr0.le]
  obtain ⟨w, hw, hw0, hw1⟩ : ∃ w, ‖z‖ ^ 2 = w ∧ 0 ≤ w ∧ w ≤ 1 :=
    ⟨_, rfl, sq_nonneg _, pow_le_one₀ (norm_nonneg z) hz⟩
  simp only [cappedHeight, hn, hw]
  rcases le_or_gt (t ^ 2) (9 / 25) with h | h
  · rw [gapProfile_of_le h, smoothTransition.zero_of_nonpos (show (t ^ 2 - 9 / 25) * 8 ≤ 0 by
      linarith), sub_zero, one_mul, zero_mul, zero_mul, add_zero, ← capLevel_apply,
      ← capLevel.apply_symm_apply (r - 1), strictMono_capLevel.le_iff_le, gapFactor,
      show w - 1 + (1 - capLevel.symm (r - 1) / r) = w - capLevel.symm (r - 1) / r by ring,
      sub_nonneg, div_le_iff₀ hr0, mul_comm r w]
  obtain ⟨hr11, hτ⟩ := hout h
  have hs : r * w ≤ 2 := by nlinarith
  rw [smoothTransition.one_of_one_le (show 1 ≤ (4 - r * w) / 2 by linarith), mul_one]
  rcases le_or_gt (97 / 200) (t ^ 2) with h' | h'
  · rw [gapProfile_of_ge h', smoothTransition.one_of_one_le (show 1 ≤ (t ^ 2 - 9 / 25) * 8 by
      linarith), sub_self, zero_mul, add_zero, one_mul,
      show w - 1 + τ t / r = (r * w - r + τ t) / r by field_simp, le_div_iff₀ hr0, zero_mul]
    constructor <;> intro <;> linarith
  have hτr := hτ h'
  obtain ⟨β, hβ, hβ0, hβ1⟩ : ∃ β, smoothTransition ((t ^ 2 - 9 / 25) * 8) = β ∧ 0 ≤ β ∧ β ≤ 1 :=
    ⟨_, rfl, smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hq : r - 1 ≤ r * w - 1 + capGain (r * w) := by
    have := strictMono_capLevel.monotone (show 0 ≤ r * w by positivity)
    rw [capLevel_apply, capLevel_apply] at this
    linarith [le_capGain_zero]
  rw [gapProfile, hβ]
  refine iff_of_true ?_ ?_
  · have hrw : 0 ≤ r * w := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.2 hβ1),
      mul_le_mul_of_nonneg_left (show r - 1 ≤ r * w - 1 + τ t by linarith) hβ0]
  · have h1 := mul_le_mul_of_nonneg_left (one_lt_gapFactor hr0 hr11).le (sub_nonneg.2 hβ1)
    have h2 : β ≤ β * τ t / r := by rw [le_div_iff₀ hr0]; gcongr
    linarith

end Canon.Sutured

end
