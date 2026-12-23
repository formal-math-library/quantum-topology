/-
The line pushed below zero at the speed of the end profile.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.EndProfile
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SobolevBound

/-!
# Pushing a line below zero

There is an increasing diffeomorphism `g` of the line onto the negative ray which is the identity
far down, is a translation by `-3` near `0` and, from there on, has speed one over the profile of
a cylindrical end.  So a cylinder read by `g` is a half of the neck of that profile.

## Main definitions

* `SeibergWitten.Cylinder.seamLength`: the inverse, read in the logarithm of the distance from `0`.
* `SeibergWitten.Cylinder.seamPush`: the map.

## Main results

* `SeibergWitten.Cylinder.hasDerivAt_seamPush`: its speed.
* `SeibergWitten.Cylinder.seamPush_eq_sub_three`: it is a translation near `0`.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.Cylinder

/-- The shift between the far part of the line and the part near `0`. -/
private def seamShift (t : ℝ) : ℝ := 3 * Real.smoothTransition ((t + 23) / 18)

private theorem contDiff_seamShift : ContDiff ℝ ∞ seamShift :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _))

private theorem monotone_seamShift : Monotone seamShift := fun a b h =>
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by norm_num)

private theorem seamShift_eq_three {t : ℝ} (ht : -5 ≤ t) : seamShift t = 3 := by
  rw [seamShift, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem seamShift_eq_zero {t : ℝ} (ht : t ≤ -23) : seamShift t = 0 := by
  rw [seamShift, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem deriv_seamShift_eq_zero {t : ℝ} (ht : -5 < t) : deriv seamShift t = 0 := by
  have h : seamShift =ᶠ[𝓝 t] fun _ => 3 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using seamShift_eq_three (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- The arclength of an end, at the point `-exp (-s)`, which is `-exp (-s)` far down. -/
def seamLength (s : ℝ) : ℝ :=
  -Real.exp (-s) + seamShift (-Real.exp (-s)) +
    ∫ u in Real.log 2..s, neckBump (-Real.exp (-u))

private theorem continuous_integrand : Continuous fun u : ℝ => neckBump (-Real.exp (-u)) :=
  neckBump.continuous.comp (by fun_prop)

private theorem hasDerivAt_seamLength (s : ℝ) :
    HasDerivAt seamLength (Real.exp (-s) * (1 + deriv seamShift (-Real.exp (-s))) +
      neckBump (-Real.exp (-s))) s := by
  have hexp : HasDerivAt (fun u => -Real.exp (-u)) (Real.exp (-s)) s := by
    simpa using (hasDerivAt_id' s).fun_neg.exp.fun_neg
  have hb : HasDerivAt (fun u => seamShift (-Real.exp (-u)))
      (deriv seamShift (-Real.exp (-s)) * Real.exp (-s)) s :=
    ((contDiff_seamShift.differentiable (by simp)) _).hasDerivAt.comp s hexp
  have hi := intervalIntegral.integral_hasDerivAt_right
    (continuous_integrand.intervalIntegrable (Real.log 2) s)
    continuous_integrand.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_integrand.continuousAt
  exact ((hexp.add hb).add hi).congr_deriv (by ring)

private theorem deriv_seamLength_pos (s : ℝ) :
    0 < Real.exp (-s) * (1 + deriv seamShift (-Real.exp (-s))) +
      neckBump (-Real.exp (-s)) :=
  add_pos_of_pos_of_nonneg
    (mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg one_pos monotone_seamShift.deriv_nonneg))
    neckBump.nonneg

private theorem contDiff_seamLength : ContDiff ℝ ∞ seamLength := by
  have h0 : ContDiff ℝ ∞ fun u : ℝ => -Real.exp (-u) := (Real.contDiff_exp.comp contDiff_neg).neg
  refine (h0.add (contDiff_seamShift.comp h0)).add (contDiff_infty_iff_deriv.2 ⟨fun s =>
    (intervalIntegral.integral_hasDerivAt_right
      (continuous_integrand.intervalIntegrable (Real.log 2) s)
      continuous_integrand.aestronglyMeasurable.stronglyMeasurableAtFilter
      continuous_integrand.continuousAt).differentiableAt, ?_⟩)
  rw [funext fun s => (intervalIntegral.integral_hasDerivAt_right
    (continuous_integrand.intervalIntegrable (Real.log 2) s)
    continuous_integrand.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_integrand.continuousAt).deriv]
  exact neckBump.contDiff.comp h0

/-- Before the bump the length is the distance with the shift. -/
private theorem seamLength_of_le {s : ℝ} (hs : s ≤ Real.log 2) :
    seamLength s = -Real.exp (-s) + seamShift (-Real.exp (-s)) := by
  have h0 : ∫ u in Real.log 2..s, neckBump (-Real.exp (-u)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · simp
    · rw [uIcc_of_ge hs] at hu
      refine neckBump.zero_of_le_dist ?_
      have h := Real.exp_le_exp.2 (neg_le_neg hu.2)
      rw [Real.exp_neg, Real.exp_log two_pos] at h
      show (1 / 2 : ℝ) ≤ _
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (Real.exp_pos _), one_div]
      exact h
  rw [seamLength, h0, add_zero]

private theorem surjective_seamLength : Function.Surjective seamLength := by
  refine contDiff_seamLength.continuous.surjective ?_ ?_
  · have h2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log two_pos (by norm_num)
    have hb : ∀ u, Real.log 4 ≤ u → neckBump (-Real.exp (-u)) = 1 := fun u hu => by
      have h := Real.exp_le_exp.2 (neg_le_neg hu)
      rw [Real.exp_neg (Real.log 4), Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
      refine neckBump.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (Real.exp_pos _)]
      show _ ≤ (1 / 4 : ℝ)
      rwa [one_div]
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right (atTop : Filter ℝ) (-1 - Real.log 4) tendsto_id)
    filter_upwards [eventually_ge_atTop (Real.log 4)] with s hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (continuous_integrand.intervalIntegrable (Real.log 2) (Real.log 4))
      (continuous_integrand.intervalIntegrable (Real.log 4) s)
    have htail : ∫ u in Real.log 4..s, neckBump (-Real.exp (-u)) = s - Real.log 4 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu => ?_]
      · simp
      · rw [uIcc_of_le hs] at hu
        exact hb u hu.1
    have hhead : 0 ≤ ∫ u in Real.log 2..Real.log 4, neckBump (-Real.exp (-u)) :=
      intervalIntegral.integral_nonneg h2 fun u _ => neckBump.nonneg
    have he : Real.exp (-s) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)])
    have hsh : 0 ≤ seamShift (-Real.exp (-s)) :=
      mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)
    show s + (-1 - Real.log 4) ≤ seamLength s
    rw [seamLength, ← hsplit, htail]
    linarith
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right _ (3 : ℝ)
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)))
    filter_upwards [eventually_le_atBot (Real.log 2)] with s hs
    have h3 : seamShift (-Real.exp (-s)) ≤ 3 := by
      have h := Real.smoothTransition.le_one ((-Real.exp (-s) + 23) / 18)
      rw [seamShift]
      linarith
    show seamLength s ≤ -Real.exp (-s) + 3
    rw [seamLength_of_le hs]
    linarith

private theorem strictMono_seamLength : StrictMono seamLength :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_seamLength s).deriv]
    exact deriv_seamLength_pos s

/-- The length as a change of coordinate of the line. -/
private def seamHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_seamLength.orderIsoOfSurjective _ surjective_seamLength).toHomeomorph

private theorem seamHomeomorph_apply (s : ℝ) : seamHomeomorph s = seamLength s := rfl

/-- The line pushed below `0`. -/
def seamPush (s : ℝ) : ℝ := -Real.exp (-seamHomeomorph.symm s)

theorem seamPush_neg (s : ℝ) : seamPush s < 0 := neg_lt_zero.2 (Real.exp_pos _)

theorem contDiff_seamPush : ContDiff ℝ ∞ seamPush :=
  (Real.contDiff_exp.comp (seamHomeomorph.contDiff_symm_deriv
    (fun s => (deriv_seamLength_pos s).ne') (fun s => hasDerivAt_seamLength s)
    contDiff_seamLength).neg).neg

theorem strictMono_seamPush : StrictMono seamPush := fun _ _ h =>
  neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg
    ((strictMono_seamLength.orderIsoOfSurjective _ surjective_seamLength).symm.strictMono h)))

/-- Every negative number is a value. -/
theorem exists_seamPush_eq {t : ℝ} (ht : t < 0) : ∃ s, seamPush s = t :=
  ⟨seamHomeomorph (-Real.log (-t)), by
    rw [seamPush, seamHomeomorph.symm_apply_apply, neg_neg, Real.exp_log (neg_pos.2 ht), neg_neg]⟩

private theorem hasDerivAt_seamPush_raw (s : ℝ) :
    HasDerivAt seamPush
      (Real.exp (-seamHomeomorph.symm s) * (Real.exp (-seamHomeomorph.symm s) *
        (1 + deriv seamShift (seamPush s)) + neckBump (seamPush s))⁻¹) s := by
  have hd := (hasDerivAt_seamLength (seamHomeomorph.symm s)).of_local_left_inverse
    seamHomeomorph.symm.continuous.continuousAt
    (deriv_seamLength_pos _).ne' (Eventually.of_forall seamHomeomorph.apply_symm_apply)
  have h2 := hd.fun_neg.exp.fun_neg
  refine h2.congr_deriv ?_
  rw [seamPush]
  ring

/-- **The speed**: one over the profile of the end, as soon as the shift is constant. -/
theorem hasDerivAt_seamPush {s : ℝ} (hs : -5 < seamPush s) :
    HasDerivAt seamPush (endProfile (seamPush s))⁻¹ s := by
  refine (hasDerivAt_seamPush_raw s).congr_deriv ?_
  rw [deriv_seamShift_eq_zero hs, endProfile, abs_of_neg (seamPush_neg s)]
  rw [show -seamPush s = Real.exp (-seamHomeomorph.symm s) by rw [seamPush, neg_neg]]
  have := Real.exp_pos (-seamHomeomorph.symm s)
  have := neckBump.nonneg (x := seamPush s)
  field_simp
  ring

/-- The speed is positive. -/
theorem deriv_seamPush_pos (s : ℝ) : 0 < deriv seamPush s := by
  rw [(hasDerivAt_seamPush_raw s).deriv]
  exact mul_pos (Real.exp_pos _) (inv_pos.2 (deriv_seamLength_pos _))

/-- Between `-2` and `5 / 2` it is the translation by `-3`. -/
theorem seamPush_eq_sub_three {s : ℝ} (h₁ : -2 ≤ s) (h₂ : s ≤ 5 / 2) : seamPush s = s - 3 := by
  have hpos : (0 : ℝ) < 3 - s := by linarith
  have key : seamHomeomorph (-Real.log (3 - s)) = s := by
    rw [seamHomeomorph_apply, seamLength_of_le, neg_neg, Real.exp_log hpos,
      seamShift_eq_three (by linarith)]
    · ring
    · rw [← Real.log_inv]
      refine Real.log_le_log (inv_pos.2 hpos) ?_
      rw [inv_le_comm₀ hpos two_pos]
      linarith
  rw [seamPush, seamHomeomorph.symm_apply_eq.2 key.symm, neg_neg, Real.exp_log hpos]
  ring

/-- Far down it is the identity. -/
theorem seamPush_eq_self {s : ℝ} (hs : s ≤ -23) : seamPush s = s := by
  have hpos : (0 : ℝ) < -s := by linarith
  have key : seamHomeomorph (-Real.log (-s)) = s := by
    rw [seamHomeomorph_apply, seamLength_of_le, neg_neg, Real.exp_log hpos,
      neg_neg, seamShift_eq_zero hs, add_zero]
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 hpos) ?_
    rw [inv_le_comm₀ hpos two_pos]
    linarith
  rw [seamPush, seamHomeomorph.symm_apply_eq.2 key.symm, neg_neg, Real.exp_log hpos, neg_neg]

/-- The part above `-3` comes from the positive part of the line. -/
theorem pos_of_lt_seamPush {s : ℝ} (hs : -3 < seamPush s) : 0 < s := by
  refine strictMono_seamPush.lt_iff_lt.1 ?_
  rwa [seamPush_eq_sub_three (by norm_num) (by norm_num), zero_sub]

/-- It is below the identity shifted, as it is negative. -/
theorem seamPush_lt_neg_half_of_lt {s : ℝ} (hs : s < 5 / 2) : seamPush s < -(1 / 2) := by
  have h := strictMono_seamPush hs
  rw [seamPush_eq_sub_three (by norm_num) le_rfl] at h
  linarith

end SeibergWitten.Cylinder

end
