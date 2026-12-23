/-
The kinked loop turns counterclockwise about the point `(0, 1/4)`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkLoop
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkBounds

/-!
# The kinked loop turns about `(0, 1/4)`

The kinked loop `Skein.TwicePuncturedDisc.Plumbing.kinkCurve`, the image of the curve of slope
`(1, 2)` under the plumbing immersion, turns counterclockwise about the point `(0, 1/4)`, which
lies inside its small loop: the cross product of the position seen from this point with the
velocity is positive at every parameter.

The kinked loop is the fold of explicit paths of the cylinder on four intervals which cover a
period, and the cross product of the fold of a path `(μ, ϑ)` is
`μ' · leafTerm (1/4) μ ϑ + ϑ' · arcTerm (1/4) μ ϑ`.  On the two crossings of the band the path
stays on the sine curve while the angle moves (the sign is that of the figure-eight curve) and
leaves it along a leaf near a foot point (the sign near the foot points); on the two vertical
lines its image is a leaf, an arch and a leaf.

## Main result

* `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_turning`: the cross product is positive.
-/

open Real
open scoped ContDiff Real Topology

namespace Skein.TwicePuncturedDisc.Plumbing

/-- Where a curve of the plane is given near a parameter by the fold of a path of the cylinder,
it turns counterclockwise about `(0, y₀)` as soon as the velocity of the path pairs positively
with the coefficients `leafTerm` and `arcTerm`. -/
theorem turning_pos_of_eventuallyEq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {μ ϑ : ℝ → ℝ}
    {μ' ϑ' s y₀ : ℝ} (hγ : γ =ᶠ[𝓝 s] fun t => !₂[foldX (μ t) (ϑ t), foldY (μ t) (ϑ t)])
    (hμ : HasDerivAt μ μ' s) (hϑ : HasDerivAt ϑ ϑ' s)
    (h : 0 < μ' * leafTerm y₀ (μ s) (ϑ s) + ϑ' * arcTerm y₀ (μ s) (ϑ s)) :
    0 < γ s 0 * deriv (fun t => γ t 1) s - (γ s 1 - y₀) * deriv (fun t => γ t 0) s := by
  have h0 : (fun t => γ t 0) =ᶠ[𝓝 s] fun t => foldX (μ t) (ϑ t) :=
    hγ.mono fun t ht => by simp [ht]
  have h1 : (fun t => γ t 1) =ᶠ[𝓝 s] fun t => foldY (μ t) (ϑ t) :=
    hγ.mono fun t ht => by simp [ht]
  obtain ⟨X', Y', hX, hY, e⟩ := exists_hasDerivAt_fold_comp hμ hϑ y₀
  rw [h0.deriv_eq, h1.deriv_eq, h0.eq_of_nhds, h1.eq_of_nhds, hX.deriv, hY.deriv, e]
  exact h

/-- The derivative of the rise vanishes on the flat. -/
theorem deriv_rise_of_sq_le {x : ℝ} (h : (80 * x) ^ 2 ≤ 24 / 25) : deriv rise x = 0 := by
  have hS : smoothTransition ((80 * x) ^ 2 - 24 / 25) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have hmin : IsLocalMin smoothTransition ((80 * x) ^ 2 - 24 / 25) :=
    Filter.Eventually.of_forall fun y => by rw [hS]; exact smoothTransition.nonneg y
  rw [(hasDerivAt_rise x).deriv, hS, hmin.deriv_eq_zero, mul_zero, add_zero]

/-- The derivative of the angle function of the first crossing vanishes outside
`(-1/80, 1/80)`. -/
theorem deriv_kinkSweep_of_le_abs {x : ℝ} (h : 1 / 80 ≤ |x|) : deriv kinkSweep x = 0 := by
  rcases le_abs.1 h with h | h
  · have hmax : IsLocalMax kinkSweep x :=
      Filter.Eventually.of_forall fun y => by
        rw [kinkSweep_of_ge h]
        exact (kinkSweep_mem y).2
    exact hmax.deriv_eq_zero
  · have hmin : IsLocalMin kinkSweep x :=
      Filter.Eventually.of_forall fun y => by
        rw [kinkSweep_of_le (by linarith)]
        exact (kinkSweep_mem y).1
    exact hmin.deriv_eq_zero

/-- The coefficient of `μ'` at a point near the sine curve and at its image under the half-turn
of the cylinder. -/
theorem leafTerm_sin_add_pi (y₀ t e : ℝ) :
    leafTerm y₀ (sin (t + π) + e) (t + π) = leafTerm y₀ (sin t + -e) t := by
  rw [sin_add_pi, show -sin t + e = -(sin t + -e) by ring, leafTerm_neg_add_pi]

/-- The coefficient of `ϑ'` at a point near the sine curve and at its image under the half-turn
of the cylinder. -/
theorem arcTerm_sin_add_pi (y₀ t e : ℝ) :
    arcTerm y₀ (sin (t + π) + e) (t + π) = -arcTerm y₀ (sin t + -e) t := by
  rw [sin_add_pi, show -sin t + e = -(sin t + -e) by ring, arcTerm_neg_add_pi]

/-- Near an inner foot point, `0 < t ≤ 13/40`, on the outer side of the sine curve: moving
outwards along the leaf turns counterclockwise about `(0, 1/4)`, and so does moving along the
curve `μ = sin ϑ + const` as the angle increases, at distance at most `1/1000` from the sine
curve. -/
theorem inner_foot {t e : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 13 / 40) (he : 0 ≤ e) :
    0 < leafTerm (1 / 4) (sin t + e) t ∧
      (e ≤ 1 / 1000 →
        0 < cos t * leafTerm (1 / 4) (sin t + e) t + arcTerm (1 / 4) (sin t + e) t) := by
  obtain ⟨hs0, -, hc⟩ := sin_cos_of_le_thirteen_fortieths ht0.le ht1
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_gt_three])
  exact ⟨leafTerm_pos (by norm_num) (by linarith) hs (by linarith),
    fun he' => cos_mul_leafTerm_add_arcTerm_pos ht0.le ht1 (by linarith) (by linarith)⟩

/-- Near an outer foot point, `19/40 ≤ t ≤ 3/5`, on the outer side of the sine curve: moving
outwards along the leaf turns counterclockwise about `(0, 1/4)`, and moving along the curve
`μ = sin ϑ + const` as the angle increases turns clockwise, at distance at most `1/1000` from the
sine curve. -/
theorem outer_foot {t e : ℝ} (ht0 : 19 / 40 ≤ t) (ht1 : t ≤ 3 / 5) (he : 0 ≤ e) :
    0 < leafTerm (1 / 4) (sin t + e) t ∧
      (e ≤ 1 / 1000 →
        cos t * leafTerm (1 / 4) (sin t + e) t + arcTerm (1 / 4) (sin t + e) t < 0) := by
  have hpi := pi_gt_three
  obtain ⟨hs, -⟩ := sin_cos_of_nineteen_fortieths_le ht0 (by linarith)
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact ⟨leafTerm_pos (by norm_num) (by linarith) (by linarith) hc,
    fun he' => cos_mul_leafTerm_add_arcTerm_neg ht0 ht1 (by linarith) (by linarith)⟩

/-- **A crossing of the band.**  A path of the cylinder with the angle `Θ`, of speed `Θ'`, and the
transverse coordinate `sin Θ + 1/40 sin (π rise x)`, where `x` has speed `2`, turns
counterclockwise about `(0, 1/4)` if on the flat of the rise the angle moves in the sense in
which the figure-eight curve turns counterclockwise, and off the flat moving outwards along the
leaf turns counterclockwise while moving along the curve `μ = sin ϑ + const` does not turn
clockwise. -/
theorem window_pos {x Θ Θ' : ℝ} (hx : |x| < 1 / 4)
    (hcore : (80 * x) ^ 2 ≤ 24 / 25 → 0 < Θ' * (1 / 4 * cos Θ - 10 / 3 * sin Θ ^ 3))
    (hfoot : 24 / 25 < (80 * x) ^ 2 →
      0 < leafTerm (1 / 4) (sin Θ + 1 / 40 * sin (π * rise x)) Θ ∧
      0 ≤ Θ' * (cos Θ * leafTerm (1 / 4) (sin Θ + 1 / 40 * sin (π * rise x)) Θ +
        arcTerm (1 / 4) (sin Θ + 1 / 40 * sin (π * rise x)) Θ)) :
    0 < (cos Θ * Θ' + 1 / 40 * (cos (π * rise x) * (π * (deriv rise x * 2)))) *
        leafTerm (1 / 4) (sin Θ + 1 / 40 * sin (π * rise x)) Θ +
      Θ' * arcTerm (1 / 4) (sin Θ + 1 / 40 * sin (π * rise x)) Θ := by
  rcases le_or_gt ((80 * x) ^ 2) (24 / 25) with h | h
  · have h1 := hcore h
    rw [rise_of_sq_le h, deriv_rise_of_sq_le h]
    simp only [mul_zero, sin_zero, add_zero, zero_mul]
    have e := cos_mul_leafTerm_add_arcTerm_sin (1 / 4) Θ
    have e' : cos Θ * Θ' * leafTerm (1 / 4) (sin Θ) Θ + Θ' * arcTerm (1 / 4) (sin Θ) Θ =
        10 / 3 * (Θ' * (1 / 4 * cos Θ - 10 / 3 * sin Θ ^ 3)) := by
      linear_combination Θ' * e
    rw [e']
    positivity
  · obtain ⟨hL, hD⟩ := hfoot h
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have hr := abs_le.1 (abs_rise_le x)
    have hr1 : -(1 / 4) < rise x := by
      rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hr <;> linarith [hr.1]
    have hr2 : rise x < 1 / 4 := by
      rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hr <;> linarith [hr.2]
    have hc : 0 < cos (π * rise x) :=
      cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hR := deriv_rise_pos h
    have h2 : 0 < 1 / 40 * (cos (π * rise x) * (π * (deriv rise x * 2))) *
        leafTerm (1 / 4) (sin Θ + 1 / 40 * sin (π * rise x)) Θ := by
      have := pi_pos
      positivity
    linarith


/-- The first crossing of the band turns counterclockwise about `(0, 1/4)`. -/
theorem kinkSweep_turning {x : ℝ} (hx : |x| < 1 / 4) :
    0 < (cos (kinkSweep x) * (deriv kinkSweep x * 2) +
          1 / 40 * (cos (π * rise x) * (π * (deriv rise x * 2)))) *
        leafTerm (1 / 4) (sin (kinkSweep x) + 1 / 40 * sin (π * rise x)) (kinkSweep x) +
      deriv kinkSweep x * 2 *
        arcTerm (1 / 4) (sin (kinkSweep x) + 1 / 40 * sin (π * rise x)) (kinkSweep x) := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hK0 := deriv_kinkSweep_nonneg x
  obtain ⟨hm1, hm2⟩ := kinkSweep_mem x
  refine window_pos hx (fun h => ?_) (fun h => ?_)
  · have hx' : |x| < 1 / 80 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have hK := deriv_kinkSweep_pos hx'
    have h3 := cos_lt_sin_cube (t := kinkSweep x - π) (by linarith) (by linarith)
    rw [sin_sub_pi, cos_sub_pi] at h3
    have e : (-sin (kinkSweep x)) ^ 3 = -sin (kinkSweep x) ^ 3 := by ring
    rw [e] at h3
    exact mul_pos (mul_pos hK two_pos) (by linarith)
  · have hr : rise x ≠ 0 := fun h' => absurd (rise_eq_zero_iff.1 h') (not_le.2 h)
    rcases lt_or_ge x 0 with h0 | h0
    · -- the outer foot, on the left sheet
      obtain ⟨t, ht⟩ : ∃ t, kinkSweep x = t + π := ⟨kinkSweep x - π, by ring⟩
      have hk := kinkSweep_le_of_rise_ne_zero h0.le hr
      have he := sin_pi_rise_nonpos (x := x) (by linarith) h0.le
      obtain ⟨hL, hD⟩ := outer_foot (t := t) (e := -(1 / 40 * sin (π * rise x)))
        (by linarith) (by linarith) (by linarith)
      rw [ht, leafTerm_sin_add_pi, arcTerm_sin_add_pi, cos_add_pi]
      refine ⟨hL, ?_⟩
      rcases lt_or_ge (-(1 / 80)) x with h1 | h1
      · have he' := (abs_le.1 (abs_sin_pi_rise_le (abs_le.2 ⟨h1.le, by linarith⟩))).1
        exact mul_nonneg (by positivity) (by linarith [hD (by linarith)])
      · rw [deriv_kinkSweep_of_le_abs (by rw [abs_of_neg h0]; linarith)]
        simp
    · -- the inner foot, on the right sheet
      have h0' : 0 < x := lt_of_le_of_ne h0 (by rintro rfl; norm_num at h)
      obtain ⟨t, ht⟩ : ∃ t, kinkSweep x = t + 2 * π := ⟨kinkSweep x - 2 * π, by ring⟩
      have hk := two_pi_lt_kinkSweep_iff.2 h0'
      have he := sin_pi_rise_nonneg h0 (by linarith)
      obtain ⟨hL, hD⟩ := inner_foot (t := t) (e := 1 / 40 * sin (π * rise x))
        (by linarith) (by linarith) (by positivity)
      rw [ht, sin_add_two_pi, cos_add_two_pi, leafTerm_add_two_pi, arcTerm_add_two_pi]
      refine ⟨hL, ?_⟩
      rcases lt_or_ge x (1 / 80) with h1 | h1
      · have he' := (abs_le.1 (abs_sin_pi_rise_le (abs_le.2 ⟨by linarith, h1.le⟩))).2
        exact mul_nonneg (by positivity) (hD he').le
      · rw [deriv_kinkSweep_of_le_abs (by rw [abs_of_pos h0']; exact h1)]
        simp

/-- The derivative of the angle function of the second crossing vanishes outside
`(-1/80, 1/80)`. -/
theorem deriv_kinkSweepBack_of_le_abs {x : ℝ} (h : 1 / 80 ≤ |x|) : deriv kinkSweepBack x = 0 := by
  rw [(hasDerivAt_kinkSweepBack x).deriv, deriv_kinkSweep_of_le_abs (by rwa [abs_neg]), neg_zero]

/-- The second crossing of the band turns counterclockwise about `(0, 1/4)`. -/
theorem kinkSweepBack_turning {x : ℝ} (hx : |x| < 1 / 4) :
    0 < (cos (kinkSweepBack x) * (deriv kinkSweepBack x * 2) +
          1 / 40 * (cos (π * rise x) * (π * (deriv rise x * 2)))) *
        leafTerm (1 / 4) (sin (kinkSweepBack x) + 1 / 40 * sin (π * rise x)) (kinkSweepBack x) +
      deriv kinkSweepBack x * 2 *
        arcTerm (1 / 4) (sin (kinkSweepBack x) + 1 / 40 * sin (π * rise x))
          (kinkSweepBack x) := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hK0 := deriv_kinkSweepBack_nonpos x
  obtain ⟨hm1, hm2⟩ := kinkSweepBack_mem x
  have hdef : kinkSweepBack x = π + kinkSweep (-x) := rfl
  refine window_pos hx (fun h => ?_) (fun h => ?_)
  · have hx' : |x| < 1 / 80 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have hK := deriv_kinkSweepBack_neg hx'
    have h3 := cos_lt_sin_cube (t := kinkSweepBack x - 2 * π) (by linarith) (by linarith)
    rw [sin_sub_two_pi, cos_sub_two_pi] at h3
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have hr : rise x ≠ 0 := fun h' => absurd (rise_eq_zero_iff.1 h') (not_le.2 h)
    rcases lt_or_ge x 0 with h0 | h0
    · -- the inner foot, on the left sheet
      obtain ⟨t, ht⟩ : ∃ t, kinkSweepBack x = t + π + 2 * π := ⟨kinkSweepBack x - 3 * π, by ring⟩
      have hk : 2 * π < kinkSweep (-x) := two_pi_lt_kinkSweep_iff.2 (by linarith)
      have he := sin_pi_rise_nonpos (x := x) (by linarith) h0.le
      obtain ⟨hL, hD⟩ := inner_foot (t := t) (e := -(1 / 40 * sin (π * rise x)))
        (by linarith) (by linarith) (by linarith)
      rw [ht, sin_add_two_pi, cos_add_two_pi, leafTerm_add_two_pi, arcTerm_add_two_pi,
        leafTerm_sin_add_pi, arcTerm_sin_add_pi, cos_add_pi]
      refine ⟨hL, ?_⟩
      rcases lt_or_ge (-(1 / 80)) x with h1 | h1
      · have he' := (abs_le.1 (abs_sin_pi_rise_le (abs_le.2 ⟨h1.le, by linarith⟩))).1
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hD (by linarith)])
      · rw [deriv_kinkSweepBack_of_le_abs (by rw [abs_of_neg h0]; linarith)]
        simp
    · -- the outer foot, on the right sheet
      obtain ⟨t, ht⟩ : ∃ t, kinkSweepBack x = t + 2 * π := ⟨kinkSweepBack x - 2 * π, by ring⟩
      have hk := kinkSweepBack_le_of_rise_ne_zero h0 hr
      have he := sin_pi_rise_nonneg h0 (by linarith)
      obtain ⟨hL, hD⟩ := outer_foot (t := t) (e := 1 / 40 * sin (π * rise x))
        (by linarith) (by linarith) (by positivity)
      rw [ht, sin_add_two_pi, cos_add_two_pi, leafTerm_add_two_pi, arcTerm_add_two_pi]
      refine ⟨hL, ?_⟩
      rcases lt_or_ge x (1 / 80) with h1 | h1
      · have he' := (abs_le.1 (abs_sin_pi_rise_le (abs_le.2 ⟨by linarith, h1.le⟩))).2
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hD he').le
      · rw [deriv_kinkSweepBack_of_le_abs (by rw [abs_of_nonneg h0]; exact h1)]
        simp

/-- The kinked loop turns counterclockwise about `(0, 1/4)` near the double point, upper sheet. -/
theorem kinkCurve_turning_of_abs_lt {t : ℝ} (h : |t| < 1 / 8) :
    0 < kinkCurve t 0 * deriv (fun s => kinkCurve s 1) t -
      (kinkCurve t 1 - 1 / 4) * deriv (fun s => kinkCurve s 0) t := by
  have hγ : kinkCurve =ᶠ[𝓝 t] fun s =>
      !₂[foldX (sin (kinkSweep (2 * s)) + 1 / 40 * sin (π * rise (2 * s))) (kinkSweep (2 * s)),
        foldY (sin (kinkSweep (2 * s)) + 1 / 40 * sin (π * rise (2 * s))) (kinkSweep (2 * s))] := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with s hs
    exact kinkCurve_of_abs_lt hs
  have d2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hϑ : HasDerivAt (fun s => kinkSweep (2 * s)) (deriv kinkSweep (2 * t) * 2) t :=
    (contDiff_kinkSweep.differentiable (by simp) (2 * t)).hasDerivAt.comp t d2
  have hr : HasDerivAt (fun s => rise (2 * s)) (deriv rise (2 * t) * 2) t :=
    (contDiff_rise.differentiable (by simp) (2 * t)).hasDerivAt.comp t d2
  have hμ := hϑ.sin.add (((hr.const_mul π).sin).const_mul (1 / 40))
  exact turning_pos_of_eventuallyEq hγ hμ hϑ
    (kinkSweep_turning (x := 2 * t) (by rw [abs_mul, abs_two]; linarith))

/-- The kinked loop turns counterclockwise about `(0, 1/4)` near the double point, lower sheet. -/
theorem kinkCurve_turning_of_abs_sub_lt {t : ℝ} (h : |t - 1 / 2| < 1 / 8) :
    0 < kinkCurve t 0 * deriv (fun s => kinkCurve s 1) t -
      (kinkCurve t 1 - 1 / 4) * deriv (fun s => kinkCurve s 0) t := by
  have hγ : kinkCurve =ᶠ[𝓝 t] fun s =>
      !₂[foldX (sin (kinkSweepBack (2 * s - 1)) + 1 / 40 * sin (π * rise (2 * s - 1)))
          (kinkSweepBack (2 * s - 1)),
        foldY (sin (kinkSweepBack (2 * s - 1)) + 1 / 40 * sin (π * rise (2 * s - 1)))
          (kinkSweepBack (2 * s - 1))] := by
    filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds h] with s hs
    exact kinkCurve_of_abs_sub_lt hs
  have d2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  have hϑ : HasDerivAt (fun s => kinkSweepBack (2 * s - 1))
      (deriv kinkSweepBack (2 * t - 1) * 2) t :=
    HasDerivAt.comp (h := fun s : ℝ => 2 * s - 1) (h₂ := kinkSweepBack) t
      (contDiff_kinkSweepBack.differentiable (by simp) (2 * t - 1)).hasDerivAt d2
  have hr : HasDerivAt (fun s => rise (2 * s - 1)) (deriv rise (2 * t - 1) * 2) t :=
    HasDerivAt.comp (h := fun s : ℝ => 2 * s - 1) (h₂ := rise) t
      (contDiff_rise.differentiable (by simp) (2 * t - 1)).hasDerivAt d2
  have hμ := hϑ.sin.add (((hr.const_mul π).sin).const_mul (1 / 40))
  refine turning_pos_of_eventuallyEq hγ hμ hϑ (kinkSweepBack_turning (x := 2 * t - 1) ?_)
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A curve which is near a parameter the fold of a leaf, an arch and a leaf of base angle `b`
turns counterclockwise about `(0, 1/4)`. -/
theorem turning_pos_of_eventuallyEq_arch {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {b a t : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hb : 3 / 40 < sin b) (ht : |2 * t - a| < 1 / 2)
    (hγ : γ =ᶠ[𝓝 t] fun s =>
      !₂[foldX (sin b + 1 / 40 * cos (π * (2 * s - a))) (-(b * turn (sin (π * (2 * s - a))))),
        foldY (sin b + 1 / 40 * cos (π * (2 * s - a))) (-(b * turn (sin (π * (2 * s - a)))))]) :
    0 < γ t 0 * deriv (fun s => γ s 1) t - (γ t 1 - 1 / 4) * deriv (fun s => γ s 0) t := by
  have d2 : HasDerivAt (fun s : ℝ => π * (2 * s - a)) (π * 2) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const a).const_mul π
  have hμ := (d2.cos.const_mul (1 / 40)).const_add (sin b)
  have hT : HasDerivAt turn (deriv turn (sin (π * (2 * t - a)))) (sin (π * (2 * t - a))) :=
    (contDiff_turn.differentiable (by simp) _).hasDerivAt
  have hϑ := ((hT.comp t d2.sin).const_mul b).neg
  refine turning_pos_of_eventuallyEq hγ hμ hϑ ?_
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hc : 0 < cos (π * (2 * t - a)) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have key := arch_pos (w := 2 * t - a) (p := 1 / 40 * (π * 2))
    (q := b * (cos (π * (2 * t - a)) * (π * 2))) hb0 hb1 hb ht (by positivity) (by positivity)
  refine lt_of_lt_of_eq key ?_
  ring


/-- **The kinked loop turns counterclockwise about `(0, 1/4)`.**  At every parameter, the cross
product of the position of the kinked loop seen from `(0, 1/4)` with its velocity is positive. -/
theorem kinkCurve_turning (t : ℝ) :
    0 < kinkCurve t 0 * deriv (fun s => kinkCurve s 1) t -
      (kinkCurve t 1 - 1 / 4) * deriv (fun s => kinkCurve s 0) t := by
  have hpi := pi_gt_three
  have key : ∀ t : ℝ, -(1 / 10) ≤ t → t < 9 / 10 →
      0 < kinkCurve t 0 * deriv (fun s => kinkCurve s 1) t -
        (kinkCurve t 1 - 1 / 4) * deriv (fun s => kinkCurve s 0) t := by
    intro t h0 h1
    rcases lt_or_ge t (1 / 10) with h | h
    · exact kinkCurve_turning_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
    rcases lt_or_ge t (2 / 5) with h' | h'
    · refine turning_pos_of_eventuallyEq_arch (b := 13 / 40) (a := 1 / 2) (by norm_num)
        (by norm_num) (by linarith [lt_sin_thirteen_fortieths])
        (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
      filter_upwards [(isOpen_Ioo (a := (7 / 800 : ℝ)) (b := 1 / 2 - 7 / 800)).mem_nhds
        ⟨by linarith, by linarith⟩] with s hs
      exact kinkCurve_of_mem_Ioo_left hs.1 hs.2
    rcases lt_or_ge t (3 / 5) with h'' | h''
    · exact kinkCurve_turning_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
    · refine turning_pos_of_eventuallyEq_arch (b := 19 / 40) (a := 3 / 2) (by norm_num)
        (by norm_num) (by linarith [le_sin_nineteen_fortieths])
        (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
      filter_upwards [(isOpen_Ioo (a := (1 / 2 + 7 / 800 : ℝ)) (b := 1 - 7 / 800)).mem_nhds
        ⟨by linarith, by linarith⟩] with s hs
      exact kinkCurve_of_mem_Ioo_right hs.1 hs.2
  have hper : ∀ (n : ℤ) (s : ℝ), kinkCurve (s + n) = kinkCurve s := fun n s => by
    simpa using (show Function.Periodic kinkCurve 1 from kinkCurve_add_one).int_mul n s
  set n : ℤ := ⌊t + 1 / 10⌋ with hn
  have h0 := Int.floor_le (t + 1 / 10)
  have h1 := Int.lt_floor_add_one (t + 1 / 10)
  have h2 := key (t - n) (by linarith) (by linarith)
  have d : ∀ i : Fin 2,
      deriv (fun s => kinkCurve s i) (t - n) = deriv (fun s => kinkCurve s i) t := by
    intro i
    have e : (fun s => kinkCurve s i) = fun s => kinkCurve (s + n) i :=
      funext fun s => by rw [hper]
    have e2 := deriv_comp_add_const (fun s => kinkCurve s i) (n : ℝ) (t - n)
    rw [sub_add_cancel, ← e] at e2
    exact e2
  have e3 : kinkCurve (t - n) = kinkCurve t := by
    rw [← hper n (t - n), sub_add_cancel]
  rw [d 0, d 1, e3] at h2
  exact h2

end Skein.TwicePuncturedDisc.Plumbing
