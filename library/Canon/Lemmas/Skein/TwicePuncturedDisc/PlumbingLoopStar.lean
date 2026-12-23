/-
The image of the lift of the curve of slope (0, 1) in the plumbing turns about the centre of the
right hole.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingLoops
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingStar
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingStarCore

/-!
# The first loop of the plumbing turns about the right hole

The image in the plane of the lift `Skein.TwicePuncturedDisc.Plumbing.loopY` of the curve of
slope `(0, 1)` turns in the positive sense about the centre `(2, 0)` of the right hole: along it
`(x - 2) y' - y x' > 0`.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.star_loopY`: the angular velocity of the image of the first
  loop about `(2, 0)` is positive.
-/

open Real Filter
open scoped Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- Where a curve of the plane is given near a parameter by the fold of a path of the cylinder,
it turns in the positive sense about `(2, 0)` as soon as the form in the velocity of the path is
positive. -/
theorem star_pos_of_eventuallyEq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {μ ϑ : ℝ → ℝ} {μ' ϑ' s : ℝ}
    (hγ : γ =ᶠ[𝓝 s] fun t => !₂[foldX (μ t) (ϑ t), foldY (μ t) (ϑ t)])
    (hμ : HasDerivAt μ μ' s) (hϑ : HasDerivAt ϑ ϑ' s)
    (h : 0 < cos (ϑ s) * nrm (sin (ϑ s)) *
          (10 / 3 * nrm (μ s) ^ 3 * sin (ϑ s) - 2 * (2 * nrm (μ s) ^ 2 - 1) * nrm (sin (ϑ s))) *
            μ' -
        10 / 3 * nrm (μ s) ^ 2 * μ s * (nrm (μ s) * nrm (sin (ϑ s)) - 5 / 3 * sin (ϑ s)) * ϑ') :
    0 < (γ s 0 - 2) * deriv (fun t => γ t 1) s - γ s 1 * deriv (fun t => γ t 0) s := by
  have h0 : (fun t => γ t 0) =ᶠ[𝓝 s] fun t => foldX (μ t) (ϑ t) :=
    hγ.mono fun t ht => by simp [ht]
  have h1 : (fun t => γ t 1) =ᶠ[𝓝 s] fun t => foldY (μ t) (ϑ t) :=
    hγ.mono fun t ht => by simp [ht]
  rw [h0.deriv_eq, h1.deriv_eq, h0.eq_of_nhds, h1.eq_of_nhds]
  exact star_fold_pos hμ hϑ h

/-- The signed distance to the nearest half-integer has derivative `1` away from the integers. -/
theorem hasDerivAt_offHalf {s : ℝ} (h : |offHalf s| < 1 / 2) : HasDerivAt offHalf 1 s :=
  (((hasDerivAt_id s).sub_const (1 / 2)).sub_const _).congr_of_eventuallyEq
    (offHalf_eventuallyEq h)

/-- The signed distance to the nearest integer has derivative `1` away from the
half-integers. -/
theorem hasDerivAt_offInt {s : ℝ} (h : |offInt s| < 1 / 2) : HasDerivAt offInt 1 s :=
  ((hasDerivAt_id s).sub_const _).congr_of_eventuallyEq (offInt_eventuallyEq h)

/-! ### The part of the loop on the band -/

/-- Near a parameter of the band, the image of the first loop is the fold of the coordinates of
the band. -/
theorem planeMap_loopY_eventuallyEq_band {s : ℝ} (h : |offHalf s| < 1 / 4) :
    (fun t => planeMap (loopY t)) =ᶠ[𝓝 s] fun t =>
      !₂[foldX (bandMu (loopY t)) (bandAngle (loopY t)),
        foldY (bandMu (loopY t)) (bandAngle (loopY t))] := by
  have h1 : ∀ᶠ t in 𝓝 s, |offHalf t| < 1 / 4 :=
    ((contDiffAt_offHalf (h.trans (by norm_num))).continuousAt.abs).eventually_lt
      continuousAt_const h
  filter_upwards [h1] with t ht
  exact planeMap_of_mem_band (loopY_mem_band_iff.2 ht)

/-- The derivative of the angle of the band along the first loop: at most `-1/8`. -/
theorem hasDerivAt_bandAngle_loopY {s : ℝ} (h : |offHalf s| < 1 / 4) :
    HasDerivAt (fun t => bandAngle (loopY t))
      (-(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s)) s := by
  have h1 := hasDerivAt_offHalf (h.trans (by norm_num))
  have h2 : HasDerivAt shear (deriv shear (offHalf s)) (offHalf s) :=
    (contDiff_shear.differentiable (by simp)).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun t => shear (offHalf t)) (deriv shear (offHalf s) * 1) s :=
    h2.comp s h1
  have h4 := (((h1.div_const 8).const_sub (2 / 5 + 1 / 16)).fun_add (h3.const_mul (π - 1 / 8)))
  refine (h4.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact bandAngle_loopY t

/-- The derivative of the transverse coordinate of the band along the first loop. -/
theorem hasDerivAt_bandMu_loopY {s : ℝ} (h : |offHalf s| < 1 / 4) :
    HasDerivAt (fun t => bandMu (loopY t))
      (cos (bandAngle (loopY s)) * (-(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s)) +
        π / 40 * cos (π * offHalf s)) s := by
  have h1 := hasDerivAt_offHalf (h.trans (by norm_num))
  have h2 := (hasDerivAt_bandAngle_loopY h).sin
  have h3 : HasDerivAt (fun t => sin (π * offHalf t)) (cos (π * offHalf s) * (π * 1)) s :=
    (h1.const_mul π).sin
  have h4 := h2.fun_add (h3.const_mul (1 / 40))
  refine (h4.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  rfl

/-- The first loop turns about `(2, 0)` on the upper foot of the band: there the angle of the
band and its transverse coordinate both decrease. -/
theorem star_loopY_of_ge {s : ℝ} (h1 : 1 / 100 ≤ offHalf s) (h2 : offHalf s < 1 / 4) :
    0 < (planeMap (loopY s) 0 - 2) * deriv (fun t => planeMap (loopY t) 1) s -
      planeMap (loopY s) 1 * deriv (fun t => planeMap (loopY t) 0) s := by
  have hb : |offHalf s| < 1 / 4 := abs_lt.2 ⟨by linarith, h2⟩
  refine star_pos_of_eventuallyEq (planeMap_loopY_eventuallyEq_band hb)
    (hasDerivAt_bandMu_loopY hb) (hasDerivAt_bandAngle_loopY hb) ?_
  have hϑ : bandAngle (loopY s) = 37 / 80 - offHalf s / 8 := by
    rw [bandAngle_loopY, shear_of_ge h1]
    ring
  have hμ : bandMu (loopY s) = sin (bandAngle (loopY s)) + 1 / 40 * sin (π * offHalf s) := rfl
  generalize bandAngle (loopY s) = ϑ at hϑ hμ ⊢
  have hϑ0 : 0 < ϑ := by linarith
  have hϑ1 : ϑ ≤ 37 / 80 := by linarith
  have hcos : 89 / 100 ≤ cos ϑ := by
    have := Real.one_sub_sq_div_two_le_cos (x := ϑ)
    nlinarith
  have hsin0 : 0 ≤ sin ϑ := sin_nonneg_of_nonneg_of_le_pi hϑ0.le (by linarith [pi_gt_three])
  have hsin1 : sin ϑ ≤ ϑ := sin_le hϑ0.le
  have hν0 : 0 ≤ sin (π * offHalf s) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  have hν1 := sin_le_one (π * offHalf s)
  have hc1 := cos_le_one (π * offHalf s)
  have hsh := deriv_shear_nonpos (offHalf s)
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hϑ' : -(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s) ≤ -(1 / 8) := by nlinarith
  have hμ' : cos ϑ * (-(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s)) +
      π / 40 * cos (π * offHalf s) < 0 := by nlinarith
  exact star_pos_of_neg (nrm_sq _) (nrm_sq _) (sin_sq_add_cos_sq _) (nrm_pos _) (nrm_pos _)
    (by linarith) (by rw [hμ]; positivity) (by rw [hμ]; linarith) hμ' (by linarith)

/-- The first loop turns about `(2, 0)` on the lower foot of the band: there the transverse
coordinate of the band increases faster than its angle decreases. -/
theorem star_loopY_of_le {s : ℝ} (h1 : -(1 / 4) < offHalf s) (h2 : offHalf s ≤ -1 / 100) :
    0 < (planeMap (loopY s) 0 - 2) * deriv (fun t => planeMap (loopY t) 1) s -
      planeMap (loopY s) 1 * deriv (fun t => planeMap (loopY t) 0) s := by
  have hb : |offHalf s| < 1 / 4 := abs_lt.2 ⟨h1, by linarith⟩
  refine star_pos_of_eventuallyEq (planeMap_loopY_eventuallyEq_band hb)
    (hasDerivAt_bandMu_loopY hb) (hasDerivAt_bandAngle_loopY hb) ?_
  have hϑ : bandAngle (loopY s) = 27 / 80 - offHalf s / 8 + π := by
    rw [bandAngle_loopY, shear_of_le h2]
    ring
  have hμ : bandMu (loopY s) = sin (bandAngle (loopY s)) + 1 / 40 * sin (π * offHalf s) := rfl
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hs : sin (bandAngle (loopY s)) = -sin (27 / 80 - offHalf s / 8) := by
    rw [hϑ, sin_add_pi]
  have hc : cos (bandAngle (loopY s)) = -cos (27 / 80 - offHalf s / 8) := by
    rw [hϑ, cos_add_pi]
  generalize bandAngle (loopY s) = ϑ at hϑ hμ hs hc ⊢
  have hβ0 : 0 < 27 / 80 - offHalf s / 8 := by linarith
  have hβ1 : 27 / 80 - offHalf s / 8 ≤ 59 / 160 := by linarith
  generalize 27 / 80 - offHalf s / 8 = β at hϑ hs hc hβ0 hβ1
  have hcos : 23 / 25 ≤ cos β := by
    have := Real.one_sub_sq_div_two_le_cos (x := β)
    nlinarith
  have hsin0 : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hsin1 : sin β ≤ β := sin_le hβ0.le
  have hν0 : sin (π * offHalf s) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
  have hν1 := neg_one_le_sin (π * offHalf s)
  have hc0 : 0 ≤ cos (π * offHalf s) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hsh := deriv_shear_nonpos (offHalf s)
  have hϑ' : -(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s) ≤ -(1 / 8) := by nlinarith
  have key := star_pos_of_ratio (N := nrm (bandMu (loopY s))) (n := nrm (sin ϑ)) (s := sin ϑ)
    (c := -cos ϑ) (μ := -bandMu (loopY s))
    (μ' := -(cos ϑ * (-(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s)) +
      π / 40 * cos (π * offHalf s)))
    (ϑ' := -(-(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s))) (q := -cos ϑ)
    (κ := -(-(1 / 8) + (π - 1 / 8) * deriv shear (offHalf s)))
    (by rw [neg_sq]; exact nrm_sq _) (nrm_sq _) (by rw [neg_sq]; exact sin_sq_add_cos_sq _)
    (nrm_pos _) (nrm_pos _) (by rw [hs]; linarith) (by rw [hc]; linarith) (by rw [hc]; linarith)
    (by rw [hμ, hs]; linarith) (by rw [hμ, hs]; linarith) (by linarith)
    (by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ π / 40) hc0]) le_rfl
  refine lt_of_lt_of_eq key ?_
  ring

/-- The first loop turns about `(2, 0)` on the core of the band, where its image follows the
figure-eight curve at a distance less than `1/1250` in the transverse coordinate. -/
theorem star_loopY_of_abs_le {s : ℝ} (h : |offHalf s| ≤ 1 / 100) :
    0 < (planeMap (loopY s) 0 - 2) * deriv (fun t => planeMap (loopY t) 1) s -
      planeMap (loopY s) 1 * deriv (fun t => planeMap (loopY t) 0) s := by
  have hb : |offHalf s| < 1 / 4 := h.trans_lt (by norm_num)
  refine star_pos_of_eventuallyEq (planeMap_loopY_eventuallyEq_band hb)
    (hasDerivAt_bandMu_loopY hb) (hasDerivAt_bandAngle_loopY hb) ?_
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hν := abs_le.1 h
  have hsh0 := shear_nonneg (offHalf s)
  have hsh1 := shear_le_one (offHalf s)
  have hϑ0 : 369 / 800 ≤ bandAngle (loopY s) := by
    rw [bandAngle_loopY]
    nlinarith
  have hϑ1 : bandAngle (loopY s) ≤ π + 271 / 800 := by
    rw [bandAngle_loopY]
    nlinarith
  have hμ : bandMu (loopY s) = sin (bandAngle (loopY s)) + 1 / 40 * sin (π * offHalf s) := rfl
  generalize bandAngle (loopY s) = ϑ at hϑ0 hϑ1 hμ ⊢
  have hsh := deriv_shear_nonpos (offHalf s)
  have hc0 : 0 ≤ cos (π * offHalf s) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hc1 := cos_le_one (π * offHalf s)
  refine star_core_pos (ε' := π / 40 * cos (π * offHalf s)) (nrm_sq _) (nrm_sq _)
    (sin_sq_add_cos_sq _) (nrm_pos _) (nrm_pos _) ?_ ?_ ?_ (by nlinarith) (by positivity)
    (by nlinarith) rfl
  · -- the transverse coordinate is close to the sine of the angle
    have h1 : |sin (π * offHalf s)| ≤ |π * offHalf s| := abs_sin_le_abs
    rw [abs_mul, abs_of_pos pi_pos] at h1
    rw [hμ, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
    nlinarith [abs_nonneg (offHalf s)]
  · -- the sine of the angle is not too negative
    rcases le_or_gt ϑ π with hle | hgt
    · have := sin_nonneg_of_nonneg_of_le_pi (by linarith : (0 : ℝ) ≤ ϑ) hle
      linarith
    · have h1 : sin ϑ = -sin (ϑ - π) := by rw [sin_sub_pi, neg_neg]
      have h2 : sin (ϑ - π) ≤ ϑ - π := sin_le (by linarith)
      linarith
  · -- where the cosine is nonnegative, the angle is less than a right angle
    intro hc
    have hle : ϑ ≤ π / 2 := by
      by_contra hgt
      rw [not_le] at hgt
      have := cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
      linarith
    have h1 : sin (369 / 800) ≤ sin ϑ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hϑ0
    have h2 := sin_gt_sub_cube (x := 369 / 800) (by norm_num)
    norm_num at h2
    linarith

/-! ### The part of the loop on the strip -/

/-- Near a parameter at distance at most `1/4` from an integer, the image of the first loop is
the fold of the coordinates of the strip. -/
theorem planeMap_loopY_eventuallyEq_strip {s : ℝ} (h : |offInt s| ≤ 1 / 4) :
    (fun t => planeMap (loopY t)) =ᶠ[𝓝 s] fun t =>
      !₂[foldX (sin (2 / 5 - offInt t / 8) + 1 / 40 * cos (π * offInt t))
          (-((2 / 5 - offInt t / 8) * turn (sin (π * offInt t)))),
        foldY (sin (2 / 5 - offInt t / 8) + 1 / 40 * cos (π * offInt t))
          (-((2 / 5 - offInt t / 8) * turn (sin (π * offInt t))))] := by
  have h1 : ∀ᶠ t in 𝓝 s, |offInt t| < 49 / 100 :=
    ((contDiffAt_offInt (h.trans_lt (by norm_num))).continuousAt.abs).eventually_lt
      continuousAt_const (h.trans_lt (by norm_num))
  filter_upwards [h1] with t ht
  have ht' : 1 / 100 ≤ |offHalf t| := by
    have := abs_offInt_add_abs_offHalf t
    linarith
  rw [← stripMu_loopY ht', ← stripAngle_loopY ht']
  by_cases hb : loopY t ∈ band
  · rw [planeMap_of_mem_band hb, (fold_band_eq_fold_strip hb ht').1,
      (fold_band_eq_fold_strip hb ht').2]
  · exact planeMap_of_notMem_band hb

/-- The derivative of the transverse coordinate of the strip along the first loop. -/
theorem hasDerivAt_stripMu_loopY {s : ℝ} (h : |offInt s| < 1 / 2) :
    HasDerivAt (fun t => sin (2 / 5 - offInt t / 8) + 1 / 40 * cos (π * offInt t))
      (-(cos (2 / 5 - offInt s / 8) / 8) - π / 40 * sin (π * offInt s)) s := by
  have h1 := hasDerivAt_offInt h
  have h2 := ((h1.div_const 8).const_sub (2 / 5)).sin
  have h3 := ((h1.const_mul π).cos).const_mul (1 / 40)
  exact (h2.fun_add h3).congr_deriv (by ring)

/-- The derivative of the angle of the strip along the first loop. -/
theorem hasDerivAt_stripAngle_loopY {s : ℝ} (h : |offInt s| < 1 / 2) :
    HasDerivAt (fun t => -((2 / 5 - offInt t / 8) * turn (sin (π * offInt t))))
      (turn (sin (π * offInt s)) / 8 -
        (2 / 5 - offInt s / 8) * deriv turn (sin (π * offInt s)) * (π * cos (π * offInt s))) s := by
  have h1 := hasDerivAt_offInt h
  have h2 := (h1.div_const 8).const_sub (2 / 5)
  have h3 : HasDerivAt turn (deriv turn (sin (π * offInt s))) (sin (π * offInt s)) :=
    (contDiff_turn.differentiable (by simp)).differentiableAt.hasDerivAt
  have h4 : HasDerivAt (fun t => turn (sin (π * offInt t)))
      (deriv turn (sin (π * offInt s)) * (cos (π * offInt s) * (π * 1))) s :=
    HasDerivAt.comp (h₂ := turn) (h := fun t => sin (π * offInt t)) s h3 (h1.const_mul π).sin
  exact ((h2.fun_mul h4).fun_neg).congr_deriv (by ring)

/-- The first loop turns about `(2, 0)` on the first half of the strip: there the transverse
coordinate decreases and the angle does not increase. -/
theorem star_loopY_of_offInt_nonpos {s : ℝ} (h1 : -(1 / 4) ≤ offInt s) (h2 : offInt s ≤ 0) :
    0 < (planeMap (loopY s) 0 - 2) * deriv (fun t => planeMap (loopY t) 1) s -
      planeMap (loopY s) 1 * deriv (fun t => planeMap (loopY t) 0) s := by
  have hw : |offInt s| ≤ 1 / 4 := abs_le.2 ⟨h1, by linarith⟩
  have hw' : |offInt s| < 1 / 2 := hw.trans_lt (by norm_num)
  refine star_pos_of_eventuallyEq (planeMap_loopY_eventuallyEq_strip hw)
    (hasDerivAt_stripMu_loopY hw') (hasDerivAt_stripAngle_loopY hw') ?_
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hb0 : 2 / 5 ≤ 2 / 5 - offInt s / 8 := by linarith
  have hb1 : 2 / 5 - offInt s / 8 ≤ 69 / 160 := by linarith
  generalize 2 / 5 - offInt s / 8 = b at hb0 hb1 ⊢
  have hsw : sin (π * offInt s) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
  have hsw' := neg_one_le_sin (π * offInt s)
  have hcw : 0 ≤ cos (π * offInt s) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hcw' := cos_le_one (π * offInt s)
  have ht0 : turn (sin (π * offInt s)) ≤ 0 := by
    by_contra hpos
    exact absurd (turn_pos_iff.1 (not_le.1 hpos)) (not_lt.2 hsw)
  have ht1 := neg_one_le_turn (sin (π * offInt s))
  have hdt := deriv_turn_nonneg (sin (π * offInt s))
  generalize turn (sin (π * offInt s)) = T at ht0 ht1 ⊢
  generalize deriv turn (sin (π * offInt s)) = T' at hdt ⊢
  have hcb : 9 / 10 ≤ cos b := by
    have := Real.one_sub_sq_div_two_le_cos (x := b)
    nlinarith
  have hsb0 : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsb1 : sin b ≤ b := sin_le (by linarith)
  have hϑ0 : 0 ≤ -(b * T) := by nlinarith
  have hϑ1 : -(b * T) ≤ 69 / 160 := by nlinarith
  have hcϑ : 0 < cos (-(b * T)) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine star_pos_of_neg (nrm_sq _) (nrm_sq _) (sin_sq_add_cos_sq _) (nrm_pos _) (nrm_pos _)
    hcϑ (by positivity) (by linarith) (by nlinarith) ?_
  have : 0 ≤ b * T' * (π * cos (π * offInt s)) := by positivity
  linarith

/-- The first loop turns about `(2, 0)` on the second half of the strip: there the transverse
coordinate decreases faster than the angle increases. -/
theorem star_loopY_of_offInt_nonneg {s : ℝ} (h1 : 0 ≤ offInt s) (h2 : offInt s ≤ 1 / 4) :
    0 < (planeMap (loopY s) 0 - 2) * deriv (fun t => planeMap (loopY t) 1) s -
      planeMap (loopY s) 1 * deriv (fun t => planeMap (loopY t) 0) s := by
  have hw : |offInt s| ≤ 1 / 4 := abs_le.2 ⟨by linarith, h2⟩
  have hw' : |offInt s| < 1 / 2 := hw.trans_lt (by norm_num)
  refine star_pos_of_eventuallyEq (planeMap_loopY_eventuallyEq_strip hw)
    (hasDerivAt_stripMu_loopY hw') (hasDerivAt_stripAngle_loopY hw') ?_
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hb0 : 59 / 160 ≤ 2 / 5 - offInt s / 8 := by linarith
  have hb1 : 2 / 5 - offInt s / 8 ≤ 2 / 5 := by linarith
  generalize 2 / 5 - offInt s / 8 = b at hb0 hb1 ⊢
  have hsw : 0 ≤ sin (π * offInt s) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have hcw : 0 ≤ cos (π * offInt s) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hcw' := cos_le_one (π * offInt s)
  have ht0 : 0 ≤ turn (sin (π * offInt s)) := turn_nonneg hsw
  have ht1 := turn_le_one (sin (π * offInt s))
  have hdt := deriv_turn_nonneg (sin (π * offInt s))
  generalize turn (sin (π * offInt s)) = T at ht0 ht1 ⊢
  generalize deriv turn (sin (π * offInt s)) = T' at hdt ⊢
  have hcb : 23 / 25 ≤ cos b := by
    have := Real.one_sub_sq_div_two_le_cos (x := b)
    nlinarith
  have hsb0 : 0 < sin b := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsb1 : sin b ≤ b := sin_le (by linarith)
  have hϑ0 : -(b * T) ≤ 0 := by nlinarith
  have hϑ1 : -(2 / 5) ≤ -(b * T) := by nlinarith
  have hcϑ : 23 / 25 ≤ cos (-(b * T)) := by
    have := Real.one_sub_sq_div_two_le_cos (x := -(b * T))
    nlinarith
  have hsϑ : sin (-(b * T)) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le hϑ0 (by linarith)
  refine star_pos_of_ratio (q := cos b) (κ := 1 / 8) (nrm_sq _) (nrm_sq _)
    (sin_sq_add_cos_sq _) (nrm_pos _) (nrm_pos _) hsϑ hcϑ hcb (by positivity) (by linarith)
    (by norm_num) ?_ ?_
  · have : 0 ≤ π / 40 * sin (π * offInt s) := by positivity
    linarith
  · have : 0 ≤ b * T' * (π * cos (π * offInt s)) := by positivity
    linarith

/-! ### The whole loop -/

/-- **The image of the first loop turns about the centre of the right hole**: along the lift
`loopY` of the curve of slope `(0, 1)`, the image `(x, y)` in the plane satisfies
`(x - 2) y' - y x' > 0`. -/
theorem star_loopY (s : ℝ) :
    0 < (planeMap (loopY s) 0 - 2) * deriv (fun t => planeMap (loopY t) 1) s -
      planeMap (loopY s) 1 * deriv (fun t => planeMap (loopY t) 0) s := by
  rcases lt_or_ge |offHalf s| (1 / 4) with hb | hb
  · have hb' := abs_lt.1 hb
    rcases le_or_gt (offHalf s) (-1 / 100) with h1 | h1
    · exact star_loopY_of_le hb'.1 h1
    · rcases lt_or_ge (offHalf s) (1 / 100) with h2 | h2
      · exact star_loopY_of_abs_le (abs_le.2 ⟨by linarith, h2.le⟩)
      · exact star_loopY_of_ge h2 hb'.2
  · have hw : |offInt s| ≤ 1 / 4 := by
      have := abs_offInt_add_abs_offHalf s
      linarith
    have hw' := abs_le.1 hw
    rcases le_total (offInt s) 0 with h1 | h1
    · exact star_loopY_of_offInt_nonpos hw'.1 h1
    · exact star_loopY_of_offInt_nonneg h1 hw'.2

end Skein.TwicePuncturedDisc.Plumbing
