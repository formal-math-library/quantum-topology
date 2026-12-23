import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The model of a handle cut along the axis

Over each point of the disc the model of a handle cut increases strictly with the height up to the
thickness of the slab, where it becomes the equation of the cylinder. So the cap of the cut is a
graph over the disc, with rim on the cylinder.

## Main definitions

* `Canon.Chartwise.handleSlope`, `Canon.Chartwise.handleCap`

## Main results

* `Canon.Chartwise.strictMonoOn_handleModel`
* `Canon.Chartwise.norm_eq_one_iff_of_mem_handleCap`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon.Chartwise

variable {τ : ℝ}

/-- The derivative of the model along the axis. -/
def handleSlope (τ t : ℝ) : ℝ :=
  deriv (fun u => -(2 * Real.exp 1 * expNegInvGlue (1 - (u / τ) ^ 2))) t

/-- The upper cap of a handle cut in coordinates. -/
def handleCap (τ : ℝ) : Set (ℂ × ℝ) := {p | handleModel τ p = 0 ∧ p.2 ∈ Icc 0 τ}

private theorem contDiff_axis (τ : ℝ) :
    ContDiff ℝ ∞ fun u : ℝ => -(2 * Real.exp 1 * expNegInvGlue (1 - (u / τ) ^ 2)) :=
  (contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_id.div_const τ).pow 2)))).neg

/-- The slope is smooth. -/
theorem contDiff_handleSlope (τ : ℝ) : ContDiff ℝ ∞ (handleSlope τ) :=
  (contDiff_infty_iff_deriv.1 (contDiff_axis τ)).2

/-- The differential of the model. -/
theorem hasFDerivAt_handleModel (τ : ℝ) (p : ℂ × ℝ) :
    HasFDerivAt (handleModel τ)
      (-(2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
        handleSlope τ p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p := by
  have h₁ := ((hasFDerivAt_fst (p := p)).norm_sq).const_sub (1 : ℝ)
  have h₂ := ((contDiff_axis τ).differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
    (f := Prod.snd) (f' := ContinuousLinearMap.snd ℝ ℂ ℝ) hasFDerivAt_snd
  exact (h₁.add h₂).congr_of_eventuallyEq (Eventually.of_forall fun q => by
    simp [handleModel, sub_eq_add_neg])

/-- Below the thickness the slope is positive. -/
theorem handleSlope_pos (hτ : 0 < τ) {t : ℝ} (ht : 0 < t) (ht' : t < τ) :
    0 < handleSlope τ t := by
  set x := 1 - (t / τ) ^ 2
  have h1 : t / τ < 1 := (div_lt_one hτ).2 ht'
  have h0 : 0 < t / τ := div_pos ht hτ
  have hx : 0 < x := by
    have : (t / τ) ^ 2 < 1 := by nlinarith
    simp only [x]
    linarith
  have hin : HasDerivAt (fun u : ℝ => 1 - (u / τ) ^ 2) (-(2 * (t / τ) * (1 / τ))) t := by
    simpa using (((hasDerivAt_id' t).div_const τ).pow 2).const_sub 1
  have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have h : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
      simpa using ((hasDerivAt_inv hx.ne').neg).exp
    exact h.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun y hy => by
      simp [expNegInvGlue, hy.not_ge])
  have hd : HasDerivAt (fun u => -(2 * Real.exp 1 * expNegInvGlue (1 - (u / τ) ^ 2)))
      (-(2 * Real.exp 1 * (Real.exp (-x⁻¹) * (x ^ 2)⁻¹ * -(2 * (t / τ) * (1 / τ))))) t :=
    ((hg.comp t hin).const_mul (2 * Real.exp 1)).fun_neg
  rw [handleSlope, hd.deriv]
  have : 0 < Real.exp (-x⁻¹) * (x ^ 2)⁻¹ * (2 * (t / τ) * (1 / τ)) := by positivity
  nlinarith [mul_pos (mul_pos two_pos (Real.exp_pos 1)) this]

/-- Over each point the model increases strictly with the height up to the thickness. -/
theorem strictMonoOn_handleModel (hτ : 0 < τ) (w : ℂ) :
    StrictMonoOn (fun t => handleModel τ (w, t)) (Icc 0 τ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ)
    ((contDiff_handleModel τ).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  have h := (hasFDerivAt_handleModel τ (w, t)).comp_hasDerivAt t
    ((hasDerivAt_const t w).prodMk (hasDerivAt_id' t))
  rw [show (fun t => handleModel τ (w, t)) = handleModel τ ∘ fun t => (w, t) from rfl, h.deriv]
  simpa using handleSlope_pos hτ ht.1 ht.2

/-- The cap lies over the closed disc. -/
theorem norm_le_one_of_mem_handleCap {p : ℂ × ℝ} (hp : p ∈ handleCap τ) : ‖p.1‖ ≤ 1 := by
  have := (handleModel_le τ p).trans' hp.1.ge
  nlinarith [norm_nonneg p.1]

/-- The cap has height zero nowhere. -/
theorem pos_of_mem_handleCap {p : ℂ × ℝ} (hp : p ∈ handleCap τ) : 0 < p.2 := by
  refine hp.2.1.lt_of_ne fun h => (handleModel_neg (τ := τ) p.1).ne ?_
  have h1 := hp.1
  rwa [show p = (p.1, (0 : ℝ)) from Prod.ext rfl h.symm] at h1

/-- The rim of the cap is where it has the thickness as height. -/
theorem norm_eq_one_iff_of_mem_handleCap (hτ : 0 < τ) {p : ℂ × ℝ} (hp : p ∈ handleCap τ) :
    ‖p.1‖ = 1 ↔ p.2 = τ := by
  obtain ⟨hp0, ht0, htτ⟩ := hp
  constructor
  · intro hw
    by_contra hne
    have hlt : (p.2 / τ) ^ 2 < 1 := by
      have h1 : p.2 / τ < 1 := (div_lt_one hτ).2 (htτ.lt_of_ne hne)
      have h0 : 0 ≤ p.2 / τ := div_nonneg ht0 hτ.le
      nlinarith
    have := expNegInvGlue.pos_of_pos (sub_pos.2 hlt)
    have h2 : handleModel τ p = -(2 * Real.exp 1 * expNegInvGlue (1 - (p.2 / τ) ^ 2)) := by
      simp [handleModel, hw]
    rw [hp0] at h2
    nlinarith [Real.exp_pos 1]
  · intro ht
    rw [handleModel_of_le hτ (by rw [ht, abs_of_pos hτ])] at hp0
    nlinarith [norm_nonneg p.1]

/-- The cap is compact. -/
theorem isCompact_handleCap (τ : ℝ) : IsCompact (handleCap τ) :=
  ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
    ((isClosed_eq (contDiff_handleModel τ).continuous continuous_const).inter
      (isClosed_Icc.preimage continuous_snd))
    fun _ hp => ⟨mem_closedBall_zero_iff.2 (norm_le_one_of_mem_handleCap hp), hp.2⟩

end Canon.Chartwise

end
