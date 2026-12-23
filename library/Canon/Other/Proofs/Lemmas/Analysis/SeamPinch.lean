import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Pinching a seam

An increasing change of the line that is the identity away from zero and, near zero, twice
exponentially flat. Two smooth maps that agree on a hyperplane and are conjugated by it, one on
each side, join smoothly. In particular a multiplication by a positive smooth factor stays smooth
after conjugation, whatever the factors on the two sides are.

## Main definitions

* `Canon.SeamPinch.pinch`: the change of the line;
* `Canon.SeamPinch.pinchIso`: the same as an increasing bijection.

## Main results

* `Canon.SeamPinch.contDiffAt_ite_pinch`: two maps with the same values on the seam join smoothly;
* `Canon.SeamPinch.contDiffAt_ite_symm`: so do two positive factors after conjugation.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.SeamPinch

/-- A function that vanishes on the left of zero and is twice exponentially flat on the right. -/
def flat (u : ℝ) : ℝ := expNegInvGlue (expNegInvGlue u)

/-- The weight of the identity in the pinch. -/
def weight (δ u : ℝ) : ℝ := Real.smoothTransition (2 * u / δ - 1)

/-- The right half of the pinch. -/
def half (δ u : ℝ) : ℝ := (1 - weight δ u) * flat u + weight δ u * u

/-- The odd change of the line that is `flat` on `[0, δ / 2]` and the identity beyond `δ`. -/
def pinch (δ u : ℝ) : ℝ := half δ u - half δ (-u)

theorem flat_of_nonpos {u : ℝ} (hu : u ≤ 0) : flat u = 0 := by
  simp [flat, expNegInvGlue.zero_of_nonpos hu]

theorem contDiff_flat : ContDiff ℝ ∞ flat :=
  expNegInvGlue.contDiff.comp expNegInvGlue.contDiff

private theorem hasDerivAt_exp_neg_inv {u : ℝ} (hu : 0 < u) :
    HasDerivAt expNegInvGlue (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
  have h : HasDerivAt (fun v : ℝ => Real.exp (-v⁻¹)) (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u :=
    ((hasDerivAt_inv hu.ne').neg.exp).congr_deriv (by simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hu] with v hv
  simp [expNegInvGlue, not_le.2 hv]

private theorem expNegInvGlue_le {u : ℝ} (hu : 0 ≤ u) : expNegInvGlue u ≤ u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  · simp only [expNegInvGlue, not_le.2 hu, if_false, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) hu).2 (by linarith [Real.add_one_le_exp u⁻¹])

theorem flat_le {u : ℝ} (hu : 0 ≤ u) : flat u ≤ u :=
  (expNegInvGlue_le (expNegInvGlue.nonneg u)).trans (expNegInvGlue_le hu)

variable {δ : ℝ}

theorem contDiff_weight : ContDiff ℝ ∞ (weight δ) :=
  Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const δ).sub
    contDiff_const)

theorem contDiff_half : ContDiff ℝ ∞ (half δ) :=
  ((contDiff_const.sub contDiff_weight).mul contDiff_flat).add (contDiff_weight.mul contDiff_id)

theorem contDiff_pinch : ContDiff ℝ ∞ (pinch δ) :=
  contDiff_half.sub (contDiff_half.comp contDiff_neg)

theorem pinch_neg (u : ℝ) : pinch δ (-u) = -pinch δ u := by simp [pinch]

@[simp] theorem pinch_zero : pinch δ 0 = 0 := by simp [pinch]

variable (hδ : 0 < δ)
include hδ

theorem half_eq_flat {u : ℝ} (hu : u ≤ δ / 2) : half δ u = flat u := by
  have : weight δ u = 0 := Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hδ]; linarith)
  simp [half, this]

theorem half_of_nonpos {u : ℝ} (hu : u ≤ 0) : half δ u = 0 := by
  rw [half_eq_flat hδ (by linarith), flat_of_nonpos hu]

theorem half_eq_self {u : ℝ} (hu : δ ≤ u) : half δ u = u := by
  have : weight δ u = 1 := Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)
  simp [half, this]

/-- Beyond `δ` the pinch is the identity. -/
theorem pinch_eq_self {u : ℝ} (hu : δ ≤ |u|) : pinch δ u = u := by
  rcases le_abs.1 hu with h | h
  · rw [pinch, half_eq_self hδ h, half_of_nonpos hδ (by linarith), sub_zero]
  · rw [pinch, half_eq_self hδ h, half_of_nonpos hδ (by linarith), zero_sub, neg_neg]

/-- Near zero the pinch is flat on both sides. -/
theorem pinch_eq_flat {u : ℝ} (hu : |u| ≤ δ / 2) : pinch δ u = flat u - flat (-u) := by
  rw [pinch, half_eq_flat hδ ((le_abs_self u).trans hu),
    half_eq_flat hδ ((neg_le_abs u).trans hu)]

theorem deriv_half_pos {u : ℝ} (hu : 0 < u) : 0 < deriv (half δ) u := by
  have hw : HasDerivAt (weight δ) (deriv (weight δ) u) u :=
    (contDiff_weight.differentiable (by simp) u).hasDerivAt
  have hw0 : 0 ≤ deriv (weight δ) u := by
    refine Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone ?_
    gcongr
  have hg := (hasDerivAt_exp_neg_inv (expNegInvGlue.pos_of_pos hu)).comp u
    (hasDerivAt_exp_neg_inv hu)
  set d := Real.exp (-(expNegInvGlue u)⁻¹) * (expNegInvGlue u ^ 2)⁻¹ *
    (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) with hd
  have hdpos : 0 < d := by
    have := expNegInvGlue.pos_of_pos hu
    positivity
  have h : HasDerivAt (half δ)
      ((1 - weight δ u) * d + weight δ u + deriv (weight δ) u * (u - flat u)) u :=
    (((hw.const_sub 1).mul hg).add (hw.mul (hasDerivAt_id u))).congr_deriv (by
      simp only [flat, Function.comp_apply, id_eq]
      ring)
  rw [h.deriv]
  have h0 := Real.smoothTransition.nonneg (2 * u / δ - 1)
  have h1 := Real.smoothTransition.le_one (2 * u / δ - 1)
  have h3 := mul_nonneg hw0 (sub_nonneg.2 (flat_le hu.le))
  rcases h1.lt_or_eq with h1 | h1
  · have := mul_pos (sub_pos.2 h1) hdpos
    simp only [weight] at *
    linarith
  · simp only [weight] at *
    rw [h1]
    linarith

theorem deriv_pinch_of_pos {u : ℝ} (hu : 0 < u) : deriv (pinch δ) u = deriv (half δ) u := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [lt_mem_nhds hu] with v hv
  rw [pinch, half_of_nonpos hδ (neg_nonpos.2 hv.le), sub_zero]

/-- Off zero the pinch has positive slope. -/
theorem deriv_pinch_pos {u : ℝ} (hu : u ≠ 0) : 0 < deriv (pinch δ) u := by
  rcases hu.lt_or_gt with h | h
  · have e : pinch δ = fun v => -pinch δ (-v) := funext fun v => by rw [pinch_neg, neg_neg]
    rw [e, deriv.fun_neg, deriv_comp_neg, neg_neg, deriv_pinch_of_pos hδ (neg_pos.2 h)]
    exact deriv_half_pos hδ (neg_pos.2 h)
  · rw [deriv_pinch_of_pos hδ h]
    exact deriv_half_pos hδ h

theorem strictMono_pinch : StrictMono (pinch δ) := by
  have hc : Continuous (pinch δ) := contDiff_pinch.continuous
  refine StrictMonoOn.Iic_union_Ici (a := 0) ?_ ?_
  · exact strictMonoOn_of_deriv_pos (convex_Iic 0) hc.continuousOn fun u hu =>
      deriv_pinch_pos hδ (by rw [interior_Iic] at hu; exact hu.ne)
  · exact strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun u hu =>
      deriv_pinch_pos hδ (by rw [interior_Ici] at hu; exact hu.ne')

theorem surjective_pinch : Function.Surjective (pinch δ) := fun y => by
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (a := -(|y| + δ)) (b := |y| + δ)
    (by linarith [abs_nonneg y]) (contDiff_pinch (δ := δ)).continuous.continuousOn
    (show y ∈ Icc (pinch δ (-(|y| + δ))) (pinch δ (|y| + δ)) by
      rw [pinch_neg,
        pinch_eq_self hδ (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg y])]
      constructor <;> linarith [neg_abs_le y, le_abs_self y])
  exact ⟨u, hu⟩

/-- The pinch as an increasing bijection of the line. -/
def pinchIso : ℝ ≃o ℝ :=
  (strictMono_pinch hδ).orderIsoOfSurjective _ (surjective_pinch hδ)

@[simp] theorem pinchIso_apply (u : ℝ) : pinchIso hδ u = pinch δ u := rfl

theorem pinchIso_symm_eq {u y : ℝ} (h : pinch δ u = y) : (pinchIso hδ).symm y = u := by
  rw [← h, ← pinchIso_apply hδ, OrderIso.symm_apply_apply]

/-- The inverse of the pinch is smooth off zero. -/
theorem contDiffAt_pinchIso_symm {y : ℝ} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (pinchIso hδ).symm y := by
  set e := (pinchIso hδ).toHomeomorph.toOpenPartialHomeomorph
  have hu : (pinchIso hδ).symm y ≠ 0 := fun h => hy (by
    rw [← (pinchIso hδ).apply_symm_apply y, h, pinchIso_apply, pinch_zero])
  exact e.contDiffAt_symm_deriv (deriv_pinch_pos hδ hu).ne' (mem_univ y)
    ((contDiff_pinch.differentiable (by simp) _).hasDerivAt) contDiff_pinch.contDiffAt

omit hδ in
/-- A flat value times a positive factor is the flat value at an explicit point. -/
theorem flat_div {u b : ℝ} (hu : 0 < u) (hb : 0 < b) (hd : 0 < 1 - Real.log b * expNegInvGlue u)
    (hD : 0 < 1 + u * Real.log (1 - Real.log b * expNegInvGlue u)) :
    flat (u / (1 + u * Real.log (1 - Real.log b * expNegInvGlue u))) = flat u * b := by
  set d := 1 - Real.log b * expNegInvGlue u with hd'
  have hg := expNegInvGlue.pos_of_pos hu
  have h1 : expNegInvGlue (u / (1 + u * Real.log d)) = expNegInvGlue u / d := by
    simp only [expNegInvGlue, not_le.2 (div_pos hu hD), not_le.2 hu, if_false]
    rw [eq_div_iff hd.ne', ← Real.exp_log hd, ← Real.exp_add, Real.exp_log hd]
    congr 1
    field_simp
    ring
  rw [flat, h1, flat]
  generalize expNegInvGlue u = g at hg hd' ⊢
  simp only [expNegInvGlue, not_le.2 (div_pos hg hd), not_le.2 hg, if_false]
  rw [← Real.exp_log hb, ← Real.exp_add]
  congr 1
  rw [hd']
  field_simp
  ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
private theorem eventually_small (q : P) : ∀ᶠ w : P × ℝ in 𝓝 (q, 0), |w.2| < δ / 2 :=
  ((continuous_snd.abs).tendsto' (q, (0 : ℝ)) 0 (by simp)).eventually
    (gt_mem_nhds (half_pos hδ))

/-- Two smooth maps with the same values on the seam, seen through the pinch, join smoothly. -/
theorem contDiffAt_ite_pinch {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : P × ℝ → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ q, f (q, 0) = g (q, 0)) (q : P) :
    ContDiffAt ℝ ∞ (fun w : P × ℝ =>
      if w.2 ≤ 0 then f (w.1, pinch δ w.2) else g (w.1, pinch δ w.2)) (q, 0) := by
  have h : ContDiff ℝ ∞ fun w : P × ℝ =>
      f (w.1, -flat (-w.2)) + g (w.1, flat w.2) - f (w.1, 0) :=
    ((hf.comp (contDiff_fst.prodMk (contDiff_flat.comp contDiff_snd.neg).neg)).add
      (hg.comp (contDiff_fst.prodMk (contDiff_flat.comp contDiff_snd)))).sub
      (hf.comp (contDiff_fst.prodMk contDiff_const))
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [eventually_small hδ q] with w hw
  rw [pinch_eq_flat hδ hw.le]
  split_ifs with h0
  · simp [flat_of_nonpos h0, hfg]
  · rw [flat_of_nonpos (show -w.2 ≤ 0 by linarith [not_le.1 h0])]
    simp

/-- Two positive smooth factors, conjugated by the pinch, join smoothly. -/
theorem contDiffAt_ite_symm {a b : P × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {q : P} (ha0 : 0 < a (q, 0)) (hb0 : 0 < b (q, 0)) :
    ContDiffAt ℝ ∞ (fun w : P × ℝ => (pinchIso hδ).symm
      (if w.2 ≤ 0 then pinch δ w.2 * a (w.1, pinch δ w.2)
        else pinch δ w.2 * b (w.1, pinch δ w.2))) (q, 0) := by
  let A : P × ℝ → ℝ := fun w => a (w.1, -flat (-w.2))
  let B : P × ℝ → ℝ := fun w => b (w.1, flat w.2)
  let dA : P × ℝ → ℝ := fun w => 1 - Real.log (A w) * expNegInvGlue (-w.2)
  let dB : P × ℝ → ℝ := fun w => 1 - Real.log (B w) * expNegInvGlue w.2
  let D : P × ℝ → ℝ := fun w => 1 + w.2 * (Real.log (dB w) - Real.log (dA w))
  let W : P × ℝ → ℝ := fun w => w.2 / D w
  have hA : ContDiffAt ℝ ∞ A (q, 0) := (ha.comp
    (contDiff_fst.prodMk (contDiff_flat.comp contDiff_snd.neg).neg)).contDiffAt
  have hB : ContDiffAt ℝ ∞ B (q, 0) :=
    (hb.comp (contDiff_fst.prodMk (contDiff_flat.comp contDiff_snd))).contDiffAt
  have hA0 : A (q, 0) = a (q, 0) := by simp [A, flat_of_nonpos]
  have hB0 : B (q, 0) = b (q, 0) := by simp [B, flat_of_nonpos]
  have hdA : ContDiffAt ℝ ∞ dA (q, 0) := contDiffAt_const.sub
    ((hA.log (by rw [hA0]; exact ha0.ne')).mul
      (expNegInvGlue.contDiff.comp contDiff_snd.neg).contDiffAt)
  have hdB : ContDiffAt ℝ ∞ dB (q, 0) := contDiffAt_const.sub
    ((hB.log (by rw [hB0]; exact hb0.ne')).mul
      (expNegInvGlue.contDiff.comp contDiff_snd).contDiffAt)
  have hdA0 : dA (q, 0) = 1 := by simp [dA]
  have hdB0 : dB (q, 0) = 1 := by simp [dB]
  have hD : ContDiffAt ℝ ∞ D (q, 0) := contDiffAt_const.add (contDiffAt_snd.mul
    ((hdB.log (by simp [hdB0])).sub (hdA.log (by simp [hdA0]))))
  have hD0 : D (q, 0) = 1 := by simp [D]
  have hW : ContDiffAt ℝ ∞ W (q, 0) := contDiffAt_snd.div hD (by simp [hD0])
  have hev : ∀ {f : P × ℝ → ℝ}, ContDiffAt ℝ ∞ f (q, 0) → 0 < f (q, 0) →
      ∀ᶠ w in 𝓝 (q, 0), 0 < f w := fun hf h0 => hf.continuousAt.eventually (lt_mem_nhds h0)
  have hWs : ∀ᶠ w in 𝓝 (q, 0), |W w| < δ / 2 :=
    hW.continuousAt.abs.eventually (gt_mem_nhds (by simp [W, half_pos hδ]))
  refine hW.congr_of_eventuallyEq ?_
  filter_upwards [eventually_small hδ q, hWs, hev hA (hA0.symm ▸ ha0), hev hB (hB0.symm ▸ hb0),
    hev hdA (hdA0.symm ▸ one_pos), hev hdB (hdB0.symm ▸ one_pos), hev hD (hD0.symm ▸ one_pos)]
    with w hw hW' hAp hBp hdAp hdBp hDp
  refine pinchIso_symm_eq hδ ?_
  rw [pinch_eq_flat hδ hw.le, pinch_eq_flat hδ hW'.le]
  rcases lt_trichotomy w.2 0 with h | h | h
  · have e : dB w = 1 := by simp [dB, expNegInvGlue.zero_of_nonpos h.le]
    have hDe : D w = 1 + -w.2 * Real.log (dA w) := by simp [D, e]
    have hneg : -W w = -w.2 / (1 + -w.2 * Real.log (dA w)) := by
      simp only [W, hDe]
      rw [neg_div]
    rw [if_pos h.le, flat_of_nonpos h.le, hneg,
      flat_of_nonpos (show W w ≤ 0 from div_nonpos_of_nonpos_of_nonneg h.le hDp.le),
      flat_div (neg_pos.2 h) hAp hdAp (hDe ▸ hDp)]
    simp only [A]
    ring_nf
  · simp [W, h, flat_of_nonpos]
  · have e : dA w = 1 := by simp [dA, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h.le)]
    have hDe : D w = 1 + w.2 * Real.log (dB w) := by simp [D, e]
    have hpos : W w = w.2 / (1 + w.2 * Real.log (dB w)) := by simp only [W, hDe]
    rw [if_neg h.not_ge, flat_of_nonpos (show -w.2 ≤ 0 by linarith),
      flat_of_nonpos (show -W w ≤ 0 from neg_nonpos.2 (div_nonneg h.le hDp.le)), hpos,
      flat_div h hBp hdBp (hDe ▸ hDp)]
    simp only [B, sub_zero]

end Canon.SeamPinch
