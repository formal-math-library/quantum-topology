import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.FingerProfile

/-!
# The shape of the finger

Away from the middle the finger is the straight strand. Elsewhere it is higher than the strand. In
the horizontal position it lies in the plane, out of the ball of radius `M * legWidth` between
the legs
and close to the axis or the ball beyond them.

## Main definitions

* `FingerProfile.legWidth`, `FingerProfile.rollAngle`.

## Main results

* `FingerProfile.fingerRise_cases`, `FingerProfile.fingerRoll_cases`;
* `FingerProfile.legWidth_lt_abs_wide`, `FingerProfile.abs_along_le`;
* `FingerProfile.deriv_wide_eq_zero_iff`, `FingerProfile.deriv_deriv_wide_ne_zero`.
-/

noncomputable section

open Set Function Filter
open scoped Real ContDiff Topology
open Real (smoothTransition sin cos)

namespace Canon.FingerProfile

variable {η M u : ℝ}

/-- How far out the finger is at the ends of its far arc. -/
def legWidth : ℝ := -turnCubic (-7 / 12)

theorem legWidth_mem : legWidth ∈ Icc (9 / 10 : ℝ) 1 := by
  rw [legWidth, turnCubic]
  norm_num

/-- The angle of the roll at a time. -/
def rollAngle (s : ℝ) : ℝ := π / 2 * (1 - smoothTransition s)

theorem rollAngle_mem (s : ℝ) : rollAngle s ∈ Icc 0 (π / 2) :=
  ⟨mul_nonneg (by positivity) (sub_nonneg.2 (smoothTransition.le_one s)),
    mul_le_of_le_one_right (by positivity) (by linarith [smoothTransition.nonneg s])⟩

theorem contDiff_rollAngle : ContDiff ℝ ∞ rollAngle :=
  contDiff_const.mul (contDiff_const.sub smoothTransition.contDiff)

theorem rollAngle_of_nonpos {s : ℝ} (h : s ≤ 0) : rollAngle s = π / 2 := by
  simp [rollAngle, smoothTransition.zero_of_nonpos h]

theorem rollAngle_of_one_le {s : ℝ} (h : 1 ≤ s) : rollAngle s = 0 := by
  simp [rollAngle, smoothTransition.one_of_one_le h]

theorem wide_abs (u : ℝ) : |wide (-|u|)| = |wide u| := by
  rcases abs_choice u with h | h <;> rw [h]
  · rw [wide_neg, abs_neg]
  · rw [neg_neg]

theorem along_abs (η M u : ℝ) : |along η M (-|u|)| = |along η M u| := by
  rcases abs_choice u with h | h <;> rw [h]
  · rw [along_neg, abs_neg]
  · rw [neg_neg]

theorem legStep_abs (u : ℝ) : legStep (-|u|) = legStep u := rise_neg_abs _ _ u

theorem topStep_nonneg (u : ℝ) : 0 ≤ topStep u := (rise_mem _ _ u).1

theorem legStep_nonneg (u : ℝ) : 0 ≤ legStep u := (rise_mem _ _ u).1

theorem legStep_le_one (u : ℝ) : legStep u ≤ 1 := (rise_mem _ _ u).2

theorem legStep_of_abs_le (h : |u| ≤ 29 / 48) : legStep u = 1 :=
  rise_of_abs_le (by norm_num) (by norm_num) (by linarith)

theorem topStep_of_abs_le (h : |u| ≤ 3 / 16) : topStep u = 1 :=
  rise_of_abs_le (by norm_num) (by norm_num) (by linarith)

theorem topStep_of_le_abs (h : 9 / 16 ≤ |u|) : topStep u = 0 :=
  rise_of_le_abs (by norm_num) (by norm_num) (by linarith)

theorem legStep_pos (h : |u| < 5 / 6) : 0 < legStep u := by
  rw [← legStep_abs]
  exact rise_pos (by norm_num) (by norm_num) (by linarith) (neg_nonpos.2 (abs_nonneg u))

theorem liftStep_pos (h : |u| < 5 / 6) : 0 < liftStep u := by
  rw [← show liftStep (-|u|) = liftStep u from rise_neg_abs _ _ u]
  exact rise_pos (by norm_num) (by norm_num) (by linarith) (neg_nonpos.2 (abs_nonneg u))

theorem along_of_le_abs (h : 5 / 6 ≤ |u|) : along η M u = η * u := by
  rcases abs_choice u with e | e <;> rw [e] at h
  · rw [← neg_neg u, along_neg, along_of_le (by linarith)]
    ring
  · exact along_of_le (by linarith)

theorem steps_of_le_abs (h : 5 / 6 ≤ |u|) : liftStep u = 0 ∧ legStep u = 0 ∧ topStep u = 0 :=
  ⟨rise_of_le_abs (by norm_num) (by norm_num) (by linarith),
    rise_of_le_abs (by norm_num) (by norm_num) (by linarith), topStep_of_le_abs (by linarith)⟩

theorem fingerRise_of_le_abs (τ : ℝ) (h : 5 / 6 ≤ |u|) :
    fingerRise η M τ u = !₂[η * u, 0, -1] := by
  obtain ⟨h₁, h₂, h₃⟩ := steps_of_le_abs h
  simp only [fingerRise, along_of_le_abs h, h₁, h₂, h₃]
  ring_nf

theorem fingerRoll_of_le_abs (θ : ℝ) (h : 5 / 6 ≤ |u|) :
    fingerRoll η M θ u = !₂[η * u, 0, -1] := by
  obtain ⟨-, h₂, h₃⟩ := steps_of_le_abs h
  simp only [fingerRoll, along_of_le_abs h, h₂, h₃]
  ring_nf

/-- The stages of the rise are the strand or higher. -/
theorem fingerRise_cases (hM : 0 < M) (τ u : ℝ) :
    fingerRise η M τ u = !₂[η * u, 0, -1] ∨ -1 < fingerRise η M τ u 2 := by
  rcases le_or_gt (5 / 6) |u| with h | h
  · exact .inl (fingerRise_of_le_abs τ h)
  rcases (smoothTransition.nonneg (3 * τ)).eq_or_lt with h₀ | h₀
  · refine .inl ?_
    have : 3 * τ ≤ 0 := by
      by_contra hcon
      exact (smoothTransition.pos_of_pos (not_le.1 hcon)).ne h₀
    simp [fingerRise, ← h₀, smoothTransition.zero_of_nonpos (show 3 * τ - 1 ≤ 0 by linarith)]
  · refine .inr ?_
    have hl : 0 < (4 * M + 1) * liftStep u := mul_pos (by linarith) (liftStep_pos h)
    have hs : 0 < legStep u + 4 * M * topStep u :=
      add_pos_of_pos_of_nonneg (legStep_pos h) (mul_nonneg (by linarith) (topStep_nonneg u))
    have := (fingerRise_apply (η := η) (M := M) τ u).2.2
    rw [this]
    refine lt_add_of_pos_right _ (mul_pos h₀ ?_)
    rcases (smoothTransition.nonneg (3 * τ - 2)).eq_or_lt with h' | h'
    · rw [← h', sub_zero, one_mul, zero_mul, add_zero]
      exact hl
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) hl.le) (mul_pos h' hs)

/-- The rolled finger is the strand or higher. -/
theorem fingerRoll_cases (hM : 0 < M) {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) (u : ℝ) :
    fingerRoll η M θ u = !₂[η * u, 0, -1] ∨ -1 < fingerRoll η M θ u 2 := by
  rcases le_or_gt (5 / 6) |u| with h | h
  · exact .inl (fingerRoll_of_le_abs θ h)
  refine .inr ?_
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have := legStep_pos h
  have := mul_nonneg hs (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * M) (topStep_nonneg u))
  show -1 < -1 + legStep u + sin θ * (4 * M * topStep u)
  linarith

theorem fingerRise_of_nonpos {τ : ℝ} (h : τ ≤ 0) (u : ℝ) :
    fingerRise η M τ u = !₂[η * u, 0, -1] := by
  simp [fingerRise, smoothTransition.zero_of_nonpos (show 3 * τ ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 3 * τ - 1 ≤ 0 by linarith)]

theorem fingerRise_of_one_le {τ : ℝ} (h : 1 ≤ τ) (u : ℝ) :
    fingerRise η M τ u = fingerRoll η M (π / 2) u := by
  simp [fingerRise, fingerRoll, smoothTransition.one_of_one_le (show 1 ≤ 3 * τ by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 3 * τ - 1 by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 3 * τ - 2 by linarith)]
  ring

theorem fingerRoll_at_zero (θ : ℝ) :
    fingerRoll η M θ 0 = !₂[0, cos θ * (4 * M), sin θ * (4 * M)] := by
  simp [fingerRoll, along_zero, legStep_of_abs_le (u := 0) (by norm_num),
    topStep_of_abs_le (u := 0) (by norm_num)]

theorem fingerRise_apply_zero_eq_zero (hη : 0 < η) (hM : 0 < M) {τ : ℝ}
    (h : fingerRise η M τ u 0 = 0) : u = 0 := by
  rw [(fingerRise_apply τ u).1] at h
  have hσ : smoothTransition (3 * τ - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  rcases lt_trichotomy u 0 with hu | hu | hu
  · exact absurd h (mix_lt_zero hη hM hσ hu).ne
  · exact hu
  · have := mix_lt_zero hη hM hσ (neg_lt_zero.2 hu)
    rw [along_neg] at this
    linarith

theorem along_eq_mul_wide (h : |u| ≤ 29 / 48) : along η M u = M * wide u := by
  rw [along, legStep_of_abs_le h]
  ring

theorem legWidth_lt_abs_wide (h₁ : 3 / 16 < |u|) (h₂ : |u| < 7 / 12) :
    legWidth < |wide u| := by
  rw [← wide_abs]
  set v := -|u| with hv
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  rw [wide_of_mem (by linarith) (by linarith), legWidth, neg_lt_neg_iff, turnCubic, turnCubic]
  have h3 : v < -3 / 16 := by linarith
  have h4 : -7 / 12 < v := by linarith
  have hq : 512 / 27 * (v ^ 2 - 7 / 12 * v + 49 / 144) - 8 > 0 := by nlinarith
  nlinarith [mul_pos (show (0 : ℝ) < v + 7 / 12 by linarith) hq]

/-- Beyond the legs the finger is in the plane in the ball, or near the strand. -/
theorem abs_along_le (hη : 0 ≤ η) (hM : 0 ≤ M) (h : 7 / 12 ≤ |u|) :
    legStep u = 1 ∧ |along η M u| ≤ M * legWidth ∨
      |along η M u| ≤ η * |u| + M * (2 / 3) := by
  rw [← along_abs]
  set v := -|u| with hv
  rcases le_or_gt |u| (29 / 48) with h' | h'
  · refine .inl ⟨legStep_of_abs_le h', ?_⟩
    have h3 : v ≤ -7 / 12 := by linarith
    have h4 : -29 / 48 ≤ v := by linarith
    have hc := turnCubic_neg_of_mem (show -5 / 8 ≤ v by linarith) (by linarith)
    rw [along_of_leg_le (by linarith) (by linarith), wide_of_mem h4 (by linarith), abs_mul,
      abs_of_nonneg hM, abs_of_neg hc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [legWidth, turnCubic, turnCubic]
    have hq : 512 / 27 * (v ^ 2 - 7 / 12 * v + 49 / 144) - 8 > 0 := by nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(v + 7 / 12) by linarith) hq.le]
  · refine .inr ?_
    have hw : -(2 / 3) ≤ wide v ∧ wide v ≤ 0 := by
      refine ⟨?_, wide_nonpos (by linarith)⟩
      rcases le_or_gt v (-5 / 8) with h5 | h5
      · rw [wide_of_le h5]
        norm_num
      · have h3 : v < -29 / 48 := by linarith
        have hc : -(2 / 3) ≤ turnCubic v := by
          rw [turnCubic]
          have hq : 512 / 27 * (v ^ 2 - 29 / 48 * v + 841 / 2304) - 8 > 0 := by nlinarith
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(v + 29 / 48) by linarith) hq.le]
        rw [wide]
        obtain ⟨hr₀, hr₁⟩ := rise_mem (-5 / 8) (-29 / 48) v
        nlinarith
    rw [along]
    have h₁ := mul_le_mul_of_nonneg_left hw.1 hM
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hM hw.2
    have hu : 0 ≤ η * |u| := mul_nonneg hη (abs_nonneg u)
    have h₃ := mul_nonneg hu (sub_nonneg.2 (legStep_le_one v))
    have h₄ := mul_nonneg hu (legStep_nonneg v)
    rw [hv] at h₁ h₂ h₃ h₄ ⊢
    rw [abs_le]
    constructor <;> linarith

theorem deriv_wide_of_abs_lt (h : |u| < 29 / 48) :
    (deriv wide =ᶠ[𝓝 u] fun v => 8 - 512 / 9 * v ^ 2) ∧ deriv wide u = 8 - 512 / 9 * u ^ 2 := by
  have key : ∀ v, |v| < 29 / 48 → deriv wide v = 8 - 512 / 9 * v ^ 2 := fun v hv => by
    have he : wide =ᶠ[𝓝 v] turnCubic := by
      filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds hv)] with w hw
      rw [wide, rise_of_abs_le (by norm_num) (by norm_num) (by linarith), mul_one]
    rw [he.deriv_eq, (hasDerivAt_turnCubic v).deriv]
  refine ⟨?_, key u h⟩
  filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds h)] with v hv
    using key v hv

/-- On the arc the finger turns along the axis only at `3 / 8` from the middle. -/
theorem deriv_wide_eq_zero_iff (h : |u| < 29 / 48) : deriv wide u = 0 ↔ |u| = 3 / 8 := by
  rw [(deriv_wide_of_abs_lt h).2, ← sq_eq_sq₀ (abs_nonneg u) (by norm_num), sq_abs]
  constructor <;> intro e <;> linarith

theorem deriv_deriv_wide_ne_zero (h : |u| = 3 / 8) : deriv (deriv wide) u ≠ 0 := by
  rw [(deriv_wide_of_abs_lt (h.trans_lt (by norm_num))).1.deriv_eq]
  refine (((hasDerivAt_pow 2 u).const_mul (512 / 9)).const_sub 8).deriv.trans_ne ?_
  have : u ≠ 0 := fun e => by norm_num [e] at h
  simpa using this

theorem deriv_along_ne_zero (hM : 0 < M) (h : |u| < 3 / 8) : deriv (along η M) u ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  rcases le_or_gt u 0 with hu | hu
  · exact (deriv_along_top hM (by linarith) hu).ne'
  · have hd := deriv_along_top (η := η) hM (u := -u) (by linarith) (by linarith)
    have he : deriv (fun v => along η M (-v)) u = deriv (fun v => -along η M v) u := by
      simp only [along_neg]
    rw [deriv_comp_neg, deriv.fun_neg, neg_inj] at he
    exact (he ▸ hd).ne'

end Canon.FingerProfile

end
