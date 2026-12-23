/-
A kink of a returning arc next to the boundary of the half-plane: the arcs of its smoothings.
-/
import Canon.Lemmas.Skein.BoundaryKink.Slide
import Canon.Lemmas.Skein.BoundaryKink.Chart
import Canon.Lemmas.Skein.SmoothAbsSlope

/-!
# The arcs of the two smoothings of the kink

The two smoothings of the kink of `Canon/Lemmas/Skein/BoundaryKink/Defs.lean` at its double
point contain one arc each.  The arc of the `A`-smoothing has the cylinder coordinates
`(-smoothAbs b, b)`, `-8 ≤ b ≤ 7`: it stays outside the unit circle around the centre, and its
second coordinate increases along it.  The arc of the `B`-smoothing has the cylinder coordinates
`(zag t, turnB t)`, `-8 ≤ t ≤ 71`: it follows the first tail of the kink, turns, runs backwards
once around the centre inside the unit circle, turns again and leaves along the last tail of
the kink.  Both arcs, cut off so as to end on the boundary line, are boundary tangles with one
rectangle and have no double point.

## Main results

* `Skein.BoundaryKink.isTangleParam_outBand`, `Skein.BoundaryKink.injOn_outCurve`: the arc of
  the `A`-smoothing.
* `Skein.BoundaryKink.isTangleParam_turnBand`, `Skein.BoundaryKink.injOn_turnCurve`: the arc of
  the `B`-smoothing.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.BoundaryKink

open HalfPlaneBand HalfPlaneCrossing

/-! ### The arc of the `A`-smoothing -/

/-- The derivative of the second coordinate of the arc of the `A`-smoothing. -/
theorem hasDerivAt_outY (b : ℝ) :
    HasDerivAt outY (exp (-(π / 32 * -smoothAbs b)) * (π / 32) *
      (deriv smoothAbs b * sin (π / 32 * b) + cos (π / 32 * b))) b := by
  have hS : HasDerivAt smoothAbs (deriv smoothAbs b) b :=
    (contDiff_smoothAbs.differentiable (by simp) b).hasDerivAt
  have hE : HasDerivAt (fun b => exp (-(π / 32 * -smoothAbs b)))
      (exp (-(π / 32 * -smoothAbs b)) * -(π / 32 * -deriv smoothAbs b)) b :=
    ((hS.neg.const_mul (π / 32)).neg).exp
  have h1 : HasDerivAt (fun b : ℝ => sin (π / 32 * b)) (cos (π / 32 * b) * (π / 32)) b := by
    have := (hasDerivAt_sin (π / 32 * b)).comp b ((hasDerivAt_id b).const_mul (π / 32))
    rwa [mul_one] at this
  refine (hE.mul h1).congr_deriv ?_
  ring

/-- The second coordinate of the arc of the `A`-smoothing has positive derivative. -/
theorem deriv_outY_pos {b : ℝ} (h1 : -8 ≤ b) (h2 : b ≤ 7) : 0 < deriv outY b := by
  rw [(hasDerivAt_outY b).deriv]
  have hpi := pi_pos
  refine mul_pos (mul_pos (exp_pos _) (div_pos hpi (by norm_num))) ?_
  rcases lt_or_ge b (-(3 / 2)) with hb | hb
  · rw [deriv_smoothAbs_of_lt_neg hb]
    have hlt : sin (π / 32 * b) < cos (π / 32 * b) := sin_lt_cos (by nlinarith) (by nlinarith)
    linarith
  · have hlt : sin (π / 32 * b) < cos (π / 32 * b) := sin_lt_cos (by nlinarith) (by nlinarith)
    have hpos : 0 < sin (π / 32 * b) + cos (π / 32 * b) :=
      sin_add_cos_pos (by nlinarith) (by nlinarith)
    have habs : |sin (π / 32 * b)| < cos (π / 32 * b) := abs_lt.2 ⟨by linarith, hlt⟩
    have hle : |deriv smoothAbs b * sin (π / 32 * b)| ≤ |sin (π / 32 * b)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_smoothAbs_le b)
    have := neg_abs_le (deriv smoothAbs b * sin (π / 32 * b))
    linarith

/-- The second coordinate of the arc of the `A`-smoothing is strictly increasing. -/
theorem strictMonoOn_outY : StrictMonoOn outY (Icc (-8) 7) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_outY.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_outY_pos hx.1.le hx.2.le

/-- (A1) The arc of the `A`-smoothing, lowered by `1`, is a boundary tangle with one
rectangle. -/
theorem isTangleParam_outBand :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand outX outY outH (-8) 7) := by
  refine isTangleParam_ribbonBand (m := 1) (X := fun _ => outX) (Y := fun _ => outY)
    (H := fun _ => outH) (p := fun _ => -8) (q := fun _ => 7) (fun _ => contDiff_outX)
    (fun _ => outX_pos) (fun _ => contDiff_outY) (fun _ => contDiff_outH)
    (fun _ => by norm_num) (fun _ w hw => Or.inr (deriv_outY_pos hw.1 hw.2).ne') ?_ ?_
    (fun _ => ⟨pt_mem_boundary_iff.2 le_rfl, pt_mem_boundary_iff.2 le_rfl⟩) _
  · intro j j' w hw w' hw' _ e
    exact Or.inl ⟨Subsingleton.elim _ _, strictMonoOn_outY.injOn hw hw' e⟩
  · intro j j' w hw w' hw'
    have h8 : outH (-8) = 7 := by
      rw [outH, smoothAbs_of_le_neg (by norm_num)]
      norm_num
    have h7 : outH 7 = 6 := by
      rw [outH, smoothAbs_of_ge (by norm_num)]
      norm_num
    by_cases hww : w = w'
    · exact Or.inl ⟨Subsingleton.elim _ _, hww⟩
    · right
      rcases hw with hw | hw <;> rcases hw' with hw' | hw'
      · exact absurd (hw.trans hw'.symm) hww
      · rw [hw, hw', h8, h7]
        norm_num
      · rw [hw, hw', h8, h7]
        norm_num
      · exact absurd (hw.trans hw'.symm) hww

/-- (A2) The arc of the `A`-smoothing has no double point. -/
theorem injOn_outCurve : InjOn (curve outX outY (-8) 7) (Icc 0 1) := by
  intro t ht t' ht' e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [curve_val_one] at e1
  have hpq : (-8 : ℝ) < 7 := by norm_num
  exact param_injective hpq
    (strictMonoOn_outY.injOn (param_mem_Icc hpq.le ht) (param_mem_Icc hpq.le ht') e1)

/-! ### Curves given in cylinder coordinates -/

/-- The derivative of the second coordinate of a curve given in cylinder coordinates. -/
theorem hasDerivAt_cylY_comp {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => cylY (a t) (b t)) (exp (-(π / 32 * a t)) * (π / 32) *
      (b' * cos (π / 32 * b t) - a' * sin (π / 32 * b t))) t := by
  have hE : HasDerivAt (fun t => exp (-(π / 32 * a t)))
      (exp (-(π / 32 * a t)) * -(π / 32 * a')) t := ((ha.const_mul (π / 32)).neg).exp
  have h1 : HasDerivAt (fun t => sin (π / 32 * b t)) (cos (π / 32 * b t) * (π / 32 * b')) t :=
    (hb.const_mul (π / 32)).sin
  refine (hE.mul h1).congr_deriv ?_
  ring

/-- The derivative of the first coordinate of a curve given in cylinder coordinates. -/
theorem hasDerivAt_cylX_comp {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => cylX (a t) (b t)) (cylX (a t) (b t) *
      (exp (-(π / 32 * a t)) * (π / 32) *
        (a' * cos (π / 32 * b t) + b' * sin (π / 32 * b t)))) t := by
  have hE : HasDerivAt (fun t => exp (-(π / 32 * a t)))
      (exp (-(π / 32 * a t)) * -(π / 32 * a')) t := ((ha.const_mul (π / 32)).neg).exp
  have h1 : HasDerivAt (fun t => cos (π / 32 * b t)) (-sin (π / 32 * b t) * (π / 32 * b')) t :=
    (hb.const_mul (π / 32)).cos
  have h2 : HasDerivAt (fun t => -(exp (-(π / 32 * a t)) * cos (π / 32 * b t)))
      (-(exp (-(π / 32 * a t)) * -(π / 32 * a') * cos (π / 32 * b t) +
        exp (-(π / 32 * a t)) * (-sin (π / 32 * b t) * (π / 32 * b')))) t :=
    (hE.mul h1).neg
  refine h2.exp.congr_deriv ?_
  unfold cylX
  ring

/-- A curve given in cylinder coordinates has nonzero velocity where its cylinder coordinates
have nonzero velocity: the wrapping of the plane around the centre is an immersion. -/
theorem deriv_cyl_comp_ne_zero_or {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (h : a' ≠ 0 ∨ b' ≠ 0) :
    deriv (fun t => cylX (a t) (b t)) t ≠ 0 ∨ deriv (fun t => cylY (a t) (b t)) t ≠ 0 := by
  rw [(hasDerivAt_cylX_comp ha hb).deriv, (hasDerivAt_cylY_comp ha hb).deriv]
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hX, hY⟩ := hcon
  have hρ : exp (-(π / 32 * a t)) * (π / 32) ≠ 0 :=
    mul_ne_zero (exp_pos _).ne' (div_pos pi_pos (by norm_num)).ne'
  have hX' : a' * cos (π / 32 * b t) + b' * sin (π / 32 * b t) = 0 := by
    rcases mul_eq_zero.1 hX with h | h
    · exact absurd h (cylX_pos _ _).ne'
    · exact (mul_eq_zero.1 h).resolve_left hρ
  have hY' : b' * cos (π / 32 * b t) - a' * sin (π / 32 * b t) = 0 :=
    (mul_eq_zero.1 hY).resolve_left hρ
  have h1 := sin_sq_add_cos_sq (π / 32 * b t)
  have ha0 : a' = 0 := by
    have e : a' * (sin (π / 32 * b t) ^ 2 + cos (π / 32 * b t) ^ 2) =
        cos (π / 32 * b t) * (a' * cos (π / 32 * b t) + b' * sin (π / 32 * b t)) -
          sin (π / 32 * b t) * (b' * cos (π / 32 * b t) - a' * sin (π / 32 * b t)) := by ring
    rw [h1, hX', hY'] at e
    linarith
  have hb0 : b' = 0 := by
    have e : b' * (sin (π / 32 * b t) ^ 2 + cos (π / 32 * b t) ^ 2) =
        sin (π / 32 * b t) * (a' * cos (π / 32 * b t) + b' * sin (π / 32 * b t)) +
          cos (π / 32 * b t) * (b' * cos (π / 32 * b t) - a' * sin (π / 32 * b t)) := by ring
    rw [h1, hX', hY'] at e
    linarith
  rcases h with h | h
  · exact h ha0
  · exact h hb0

/-- A point given in cylinder coordinates on the side of the centre towards the boundary line,
squeezed towards the boundary line or not, is not a point closer to the centre. -/
theorem cyl_squeezed_ne {a b a' b' c : ℝ} (ha : a < a') (hcos : 0 < cos (π / 32 * b))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : cylX a b * c = cylX a' b')
    (hy : cylY a b = cylY a' b') : False := by
  have hc : 0 < c := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hx
      exact absurd hx.symm (cylX_pos a' b').ne'
    · exact h
  have hle : exp (-(π / 32 * a)) ^ 2 ≤ exp (-(π / 32 * a')) ^ 2 :=
    sq_le_sq_of_exp_mul_eq (θ := π / 32 * b) (θ' := π / 32 * b')
      (mul_nonneg (exp_pos _).le hcos.le) hc hc1 hx hy
  have hpi := pi_pos
  have hlt : exp (-(π / 32 * a')) < exp (-(π / 32 * a)) := exp_lt_exp.2 (by nlinarith)
  have := pow_lt_pow_left₀ hlt (exp_pos _).le two_ne_zero
  linarith

/-! ### The arc of the `B`-smoothing -/

/-- Up to the parameter `125/2` the second cylinder coordinate of the arc of the `B`-smoothing
is `-smoothAbs t`. -/
theorem turnB_of_le {t : ℝ} (h : t ≤ 125 / 2) : turnB t = -smoothAbs t := by
  unfold turnB
  rw [smoothAbs_of_le_neg (by linarith : t - 64 ≤ -(3 / 2))]
  ring

/-- From the parameter `3/2` on the second cylinder coordinate of the arc of the `B`-smoothing
is `smoothAbs (t - 64) - 64`. -/
theorem turnB_of_ge {t : ℝ} (h : 3 / 2 ≤ t) : turnB t = smoothAbs (t - 64) - 64 := by
  unfold turnB
  rw [smoothAbs_of_ge h]
  ring

/-- On the first tail the second cylinder coordinate of the arc of the `B`-smoothing is `t`. -/
theorem turnB_of_le_neg {t : ℝ} (h : t ≤ -(3 / 2)) : turnB t = t := by
  rw [turnB_of_le (by linarith), smoothAbs_of_le_neg h, neg_neg]

/-- On the last tail the second cylinder coordinate of the arc of the `B`-smoothing is
`t - 128`. -/
theorem turnB_of_ge_last {t : ℝ} (h : 131 / 2 ≤ t) : turnB t = t - 128 := by
  rw [turnB_of_ge (by linarith), smoothAbs_of_ge (by linarith)]
  ring

/-- Along the loop the second cylinder coordinate of the arc of the `B`-smoothing is `-t`. -/
theorem turnB_of_mem {t : ℝ} (h1 : 3 / 2 ≤ t) (h2 : t ≤ 125 / 2) : turnB t = -t := by
  rw [turnB_of_le h2, smoothAbs_of_ge h1]

/-- On its first tail the arc of the `B`-smoothing is the kink. -/
theorem turnY_of_le_neg {t : ℝ} (h : t ≤ -(3 / 2)) : turnY t = kinkY t := by
  unfold turnY kinkY
  rw [turnB_of_le_neg h]

/-- On its last tail the arc of the `B`-smoothing is the kink. -/
theorem turnY_of_ge_last {t : ℝ} (h : 131 / 2 ≤ t) : turnY t = kinkY t := by
  unfold turnY kinkY cylY
  rw [turnB_of_ge_last h]
  have e : π / 32 * (t - 128) = π / 32 * t - 2 * π - 2 * π := by ring
  rw [e, sin_sub_two_pi, sin_sub_two_pi]

/-- The derivative of the second cylinder coordinate of the arc of the `B`-smoothing. -/
theorem hasDerivAt_turnB (t : ℝ) :
    HasDerivAt turnB (-deriv smoothAbs t + deriv smoothAbs (t - 64) + 1) t := by
  have hS : HasDerivAt smoothAbs (deriv smoothAbs t) t :=
    (contDiff_smoothAbs.differentiable (by simp) t).hasDerivAt
  have hS' : HasDerivAt (fun t => smoothAbs (t - 64)) (deriv smoothAbs (t - 64)) t := by
    have h0 : HasDerivAt smoothAbs (deriv smoothAbs (t - 64)) (t - 64) :=
      (contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt
    have := h0.comp t ((hasDerivAt_id t).sub_const 64)
    rwa [mul_one] at this
  exact ((hS.neg.add hS').add (hasDerivAt_id t)).sub_const 64

/-- On the first tail the second coordinate of the arc of the `B`-smoothing has positive
derivative. -/
theorem deriv_turnY_pos_of_lt {w : ℝ} (h1 : -8 ≤ w) (h2 : w < -(3 / 2)) : 0 < deriv turnY w := by
  have he : turnY =ᶠ[nhds w] kinkY := by
    filter_upwards [Iio_mem_nhds h2] with v hv
    exact turnY_of_le_neg (le_of_lt hv)
  rw [he.deriv_eq]
  exact deriv_kinkY_pos_of_le h1 (by linarith)

/-- On the last tail the second coordinate of the arc of the `B`-smoothing has positive
derivative. -/
theorem deriv_turnY_pos_of_gt {w : ℝ} (h1 : 131 / 2 < w) (h2 : w ≤ 71) : 0 < deriv turnY w := by
  have he : turnY =ᶠ[nhds w] kinkY := by
    filter_upwards [Ioi_mem_nhds h1] with v hv
    exact turnY_of_ge_last (le_of_lt hv)
  rw [he.deriv_eq]
  exact deriv_kinkY_pos_of_ge (by linarith) h2

/-- **The velocity of the arc of the `B`-smoothing.**  The curve of the arc, squeezed to the
boundary line at its two ends, has nonzero velocity. -/
theorem deriv_turnX_mul_cut_ne_zero_or {w : ℝ} (hw : w ∈ Icc (-8 : ℝ) 71) :
    deriv (fun w => turnX w * cut (-8) 71 w) w ≠ 0 ∨ deriv turnY w ≠ 0 := by
  rcases lt_or_ge w (-2) with h | h
  · exact Or.inr (deriv_turnY_pos_of_lt hw.1 (by linarith)).ne'
  rcases lt_or_ge 66 w with h' | h'
  · exact Or.inr (deriv_turnY_pos_of_gt (by linarith) hw.2).ne'
  have hev : (fun w => turnX w * cut (-8) 71 w) =ᶠ[nhds w] turnX := by
    have hmem : Ioo (-7 : ℝ) 70 ∈ nhds w := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    rw [cut_eq_one (by linarith [hx.1]) (by linarith [hx.2]), mul_one]
  rw [hev.deriv_eq]
  refine deriv_cyl_comp_ne_zero_or (hasDerivAt_zag w) (hasDerivAt_turnB w) ?_
  rcases le_or_gt w (64 / 3) with g | g
  · left
    rw [squareWave_div_of_abs_le (abs_le.2 ⟨by linarith, g⟩)]
    exact one_ne_zero
  rcases le_or_gt (128 / 3) w with g' | g'
  · left
    rw [squareWave_div_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    norm_num
  · right
    rw [deriv_smoothAbs_of_lt (by linarith), deriv_smoothAbs_of_lt_neg (by linarith)]
    norm_num

/-- From `-3/2` to `131/2` the first cylinder coordinate of the arc of the `B`-smoothing is at
least `-3/2`. -/
theorem neg_three_halves_le_zag {w : ℝ} (h1 : -(3 / 2) ≤ w) (h2 : w ≤ 131 / 2) :
    -(3 / 2) ≤ zag w := by
  rcases le_or_gt w 3 with h | h
  · rw [zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    exact h1
  rcases le_or_gt w 61 with h' | h'
  · linarith [three_le_zag h.le h']
  · rw [zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith

/-- Along the loop the first cylinder coordinate of the arc of the `B`-smoothing is at least
`3/2`. -/
theorem three_halves_le_zag {w : ℝ} (h1 : 3 / 2 ≤ w) (h2 : w ≤ 125 / 2) : 3 / 2 ≤ zag w := by
  rcases le_or_gt w 3 with h | h
  · rw [zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    exact h1
  rcases le_or_gt w 61 with h' | h'
  · linarith [three_le_zag h.le h']
  · rw [zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith

/-- On the first tail the second coordinate of the arc of the `B`-smoothing is negative. -/
theorem turnY_neg_of_le {w : ℝ} (h1 : -8 ≤ w) (h2 : w ≤ -(3 / 2)) : turnY w < 0 := by
  rw [turnY_of_le_neg h2, kinkY_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  have hpi := pi_pos
  exact mul_neg_of_pos_of_neg (exp_pos _)
    (sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))

/-- On the last tail the second coordinate of the arc of the `B`-smoothing is positive. -/
theorem turnY_pos_of_ge {w : ℝ} (h1 : 131 / 2 ≤ w) (h2 : w ≤ 71) : 0 < turnY w := by
  rw [turnY_of_ge_last h1, kinkY_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
  have hpi := pi_pos
  exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))

/-- A point of the first turn of the arc of the `B`-smoothing is not a point of its second
turn: when their first cylinder coordinates agree, the second ones differ by `2 smoothAbs w`
up to a multiple of `64`, and `smoothAbs w` lies strictly between `0` and `32`. -/
theorem turn_first_ne_last {w w' : ℝ} (h1 : -7 ≤ w) (h2 : w < 3 / 2) (h1' : 125 / 2 < w')
    (h2' : w' ≤ 70) (hx : turnX w = turnX w') (hy : turnY w = turnY w') : False := by
  have hcyl : cyl (zag w) (turnB w) = cyl (zag w') (turnB w') := by
    rw [cyl, cyl, pt_eq_iff, max_eq_left (cylX_pos _ _).le, max_eq_left (cylX_pos _ _).le]
    exact ⟨hx, hy⟩
  obtain ⟨hz, k, hk⟩ := cyl_eq_iff.1 hcyl
  rw [zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
    zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)] at hz
  have hS : smoothAbs (w' - 64) = smoothAbs w := by
    have e : w' - 64 = -w := by linarith
    rw [e, smoothAbs_neg]
  rw [turnB_of_le (t := w) (by linarith), turnB_of_ge (t := w') (by linarith), hS] at hk
  have h1s := one_le_smoothAbs w
  have h2s := smoothAbs_le w
  have habs : |w| ≤ 7 := abs_le.2 ⟨by linarith, by linarith⟩
  have hkk : smoothAbs w = 32 * ((k : ℝ) + 1) := by linarith
  rcases le_or_gt (k + 1) 0 with hk0 | hk0
  · have : ((k : ℝ) + 1) ≤ 0 := by exact_mod_cast hk0
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk0
    linarith

/-- Two points of the arc of the `B`-smoothing away from its squeezed ends with the same
coordinates are equal. -/
theorem turn_eq_of_unsqueezed {w w' : ℝ} (h1 : -7 ≤ w) (h2 : w ≤ 70) (h1' : -7 ≤ w')
    (h2' : w' ≤ 70) (hx : turnX w = turnX w') (hy : turnY w = turnY w') : w = w' := by
  have hcyl : cyl (zag w) (turnB w) = cyl (zag w') (turnB w') := by
    rw [cyl, cyl, pt_eq_iff, max_eq_left (cylX_pos _ _).le, max_eq_left (cylX_pos _ _).le]
    exact ⟨hx, hy⟩
  have hz : zag w = zag w' := (cyl_eq_iff.1 hcyl).1
  rcases lt_or_ge w (3 / 2) with hw | hw
  · have hzw : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases lt_or_ge w' (3 / 2) with hw' | hw'
    · rw [hzw, zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)] at hz
      exact hz
    rcases le_or_gt w' (125 / 2) with hw'' | hw''
    · have := three_halves_le_zag hw' hw''
      linarith
    · exact (turn_first_ne_last h1 hw hw'' h2' hx hy).elim
  rcases le_or_gt w (125 / 2) with hw2 | hw2
  · have hzw := three_halves_le_zag hw hw2
    rcases lt_or_ge w' (3 / 2) with hw' | hw'
    · rw [zag_of_abs_le (b := w') (abs_le.2 ⟨by linarith, by linarith⟩)] at hz
      linarith
    rcases le_or_gt w' (125 / 2) with hw'' | hw''
    · have hb : turnB w = turnB w' :=
        eq_of_cylX_eq_of_cylY_eq_of_abs_lt hx hy (by
          rw [turnB_of_mem hw hw2, turnB_of_mem hw' hw'']
          exact abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [turnB_of_mem hw hw2, turnB_of_mem hw' hw''] at hb
      linarith
    · rw [zag_of_abs_sub_le (b := w') (abs_le.2 ⟨by linarith, by linarith⟩)] at hz
      linarith
  · have hzw : zag w = 64 - w := zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases lt_or_ge w' (3 / 2) with hw' | hw'
    · exact (turn_first_ne_last h1' hw' hw2 h2 hx.symm hy.symm).elim
    rcases le_or_gt w' (125 / 2) with hw'' | hw''
    · have := three_halves_le_zag hw' hw''
      linarith
    · rw [hzw, zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)] at hz
      linarith

/-- A point of the squeezed first end of the arc of the `B`-smoothing has the coordinates of no
other point of the arc. -/
theorem turn_eq_of_left {w w' : ℝ} (h1 : -8 ≤ w) (h2 : w < -7) (h1' : -8 ≤ w') (h2' : w' ≤ 71)
    (hx : turnX w * cut (-8) 71 w = turnX w' * cut (-8) 71 w') (hy : turnY w = turnY w') :
    w = w' := by
  have hpi := pi_pos
  rcases le_or_gt w' (-(3 / 2)) with hw' | hw'
  · rw [turnY_of_le_neg (by linarith), turnY_of_le_neg hw'] at hy
    exact strictMonoOn_kinkY_left.injOn ⟨h1, by linarith⟩ ⟨h1', by linarith⟩ hy
  rcases le_or_gt w' 70 with hw'' | hw''
  · exfalso
    rw [cut_eq_one (p := -8) (q := 71) (w := w') (by linarith) (by linarith), mul_one] at hx
    have hzw : zag w = w := zag_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
    have hzw' : -6 ≤ zag w' := by
      rcases le_or_gt w' (131 / 2) with h | h
      · linarith [neg_three_halves_le_zag hw'.le h]
      · rw [zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)]
        linarith
    refine cyl_squeezed_ne (a := zag w) (b := turnB w) (a' := zag w') (b' := turnB w')
      (c := cut (-8) 71 w) (by rw [hzw]; linarith) ?_ (cut_nonneg _ _ _) (cut_le_one _ _ _) hx hy
    rw [turnB_of_le_neg (by linarith)]
    exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  · exfalso
    have hn := turnY_neg_of_le h1 (by linarith : w ≤ -(3 / 2))
    have hp := turnY_pos_of_ge (by linarith : 131 / 2 ≤ w') h2'
    linarith

/-- A point of the squeezed last end of the arc of the `B`-smoothing has the coordinates of no
other point of the arc. -/
theorem turn_eq_of_right {w w' : ℝ} (h1 : 70 < w) (h2 : w ≤ 71) (h1' : -8 ≤ w') (h2' : w' ≤ 71)
    (hx : turnX w * cut (-8) 71 w = turnX w' * cut (-8) 71 w') (hy : turnY w = turnY w') :
    w = w' := by
  have hpi := pi_pos
  rcases le_or_gt (131 / 2) w' with hw' | hw'
  · rw [turnY_of_ge_last (by linarith), turnY_of_ge_last hw'] at hy
    exact strictMonoOn_kinkY_right.injOn ⟨by linarith, h2⟩ ⟨by linarith, h2'⟩ hy
  rcases lt_or_ge w' (-(3 / 2)) with hw'' | hw''
  · exfalso
    have hn := turnY_neg_of_le h1' hw''.le
    have hp := turnY_pos_of_ge (by linarith : 131 / 2 ≤ w) h2
    linarith
  · exfalso
    rw [cut_eq_one (p := -8) (q := 71) (w := w') (by linarith) (by linarith), mul_one] at hx
    have hzw : zag w = 64 - w := zag_of_abs_sub_le (abs_le.2 ⟨by linarith, by linarith⟩)
    have hzw' := neg_three_halves_le_zag hw'' hw'.le
    refine cyl_squeezed_ne (a := zag w) (b := turnB w) (a' := zag w') (b' := turnB w')
      (c := cut (-8) 71 w) (by rw [hzw]; linarith) ?_ (cut_nonneg _ _ _) (cut_le_one _ _ _) hx hy
    rw [turnB_of_ge_last (by linarith)]
    have e : π / 32 * (w - 128) = π / 32 * (w - 64) - 2 * π := by ring
    rw [e, cos_sub_two_pi]
    exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

/-- **The arc of the `B`-smoothing is embedded.**  Two points of the arc, squeezed to the
boundary line at its two ends, with the same coordinates have the same parameter. -/
theorem turn_eq {w w' : ℝ} (hw : w ∈ Icc (-8 : ℝ) 71) (hw' : w' ∈ Icc (-8 : ℝ) 71)
    (hx : turnX w * cut (-8) 71 w = turnX w' * cut (-8) 71 w') (hy : turnY w = turnY w') :
    w = w' := by
  rcases lt_or_ge w (-7) with h | h
  · exact turn_eq_of_left hw.1 h hw'.1 hw'.2 hx hy
  rcases lt_or_ge 70 w with h' | h'
  · exact turn_eq_of_right h' hw.2 hw'.1 hw'.2 hx hy
  rcases lt_or_ge w' (-7) with g | g
  · exact (turn_eq_of_left hw'.1 g hw.1 hw.2 hx.symm hy.symm).symm
  rcases lt_or_ge 70 w' with g' | g'
  · exact (turn_eq_of_right g' hw'.2 hw.1 hw.2 hx.symm hy.symm).symm
  rw [cut_eq_one (by linarith) (by linarith), cut_eq_one (by linarith) (by linarith), mul_one,
    mul_one] at hx
  exact turn_eq_of_unsqueezed h h' g g' hx hy

/-- (A3) The arc of the `B`-smoothing is a boundary tangle with one rectangle. -/
theorem isTangleParam_turnBand :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand turnX turnY turnH (-8) 71) := by
  refine isTangleParam_ribbonBand (m := 1) (X := fun _ => turnX) (Y := fun _ => turnY)
    (H := fun _ => turnH) (p := fun _ => -8) (q := fun _ => 71) (fun _ => contDiff_turnX)
    (fun _ => turnX_pos) (fun _ => contDiff_turnY) (fun _ => contDiff_turnH)
    (fun _ => by norm_num) (fun _ w hw => deriv_turnX_mul_cut_ne_zero_or hw) ?_ ?_
    (fun _ => ⟨pt_mem_boundary_iff.2 le_rfl, pt_mem_boundary_iff.2 le_rfl⟩) _
  · intro j j' w hw w' hw' ex ey
    exact Or.inl ⟨Subsingleton.elim _ _, turn_eq hw hw' ex ey⟩
  · intro j j' w hw w' hw'
    have h8 : turnH (-8) = 8 := by
      rw [turnH, zag_of_abs_le (by rw [abs_neg, abs_of_pos] <;> norm_num)]
      norm_num
    have h71 : turnH 71 = 7 := by
      rw [turnH, zag_of_abs_sub_le (by rw [abs_of_pos] <;> norm_num)]
      norm_num
    by_cases hww : w = w'
    · exact Or.inl ⟨Subsingleton.elim _ _, hww⟩
    · right
      rcases hw with hw | hw <;> rcases hw' with hw' | hw'
      · exact absurd (hw.trans hw'.symm) hww
      · rw [hw, hw', h8, h71]
        norm_num
      · rw [hw, hw', h8, h71]
        norm_num
      · exact absurd (hw.trans hw'.symm) hww

/-- (A4) The arc of the `B`-smoothing has no double point. -/
theorem injOn_turnCurve : InjOn (curve turnX turnY (-8) 71) (Icc 0 1) := by
  intro t ht t' ht' e
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [curve_val_zero (fun w => (turnX_pos w).le), curve_val_one] at e0 e1
  have hpq : (-8 : ℝ) < 71 := by norm_num
  exact param_injective hpq
    (turn_eq (param_mem_Icc hpq.le ht) (param_mem_Icc hpq.le ht') e0 e1)

end Skein.BoundaryKink
