/-
A functional on test functions that kills derivatives is a multiple of the integral.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functionals that kill derivatives

A continuous functional on bounded functions that kills the derivatives of the test functions of a
large compact part of the half-plane gives proportional values and integrals on a smaller one: it
is invariant under upward translations, and a convolution can be computed in two ways.

## Main results

* `LowDimensionalTopology.TwistedHodge.mul_integral_eq_of_forall_fderiv`
-/

open Complex Set MeasureTheory Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology BoundedContinuousFunction

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

/-- The translate of a bounded function. -/
def translateFun (f : ℂ →ᵇ ℂ) (w : ℂ) : ℂ →ᵇ ℂ :=
  f.compContinuous ⟨fun z => z - w, continuous_id.sub continuous_const⟩

/-- The value of a translate. -/
@[simp] theorem translateFun_apply (f : ℂ →ᵇ ℂ) (w z : ℂ) : translateFun f w z = f (z - w) :=
  rfl

/-- The translates of a compactly supported function depend continuously on the translation. -/
theorem continuous_translateFun {f : ℂ →ᵇ ℂ} (hc : HasCompactSupport f) :
    Continuous (translateFun f) := by
  have huc := hc.uniformContinuous_of_continuous f.continuous
  refine Metric.continuous_iff.2 fun w ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun w' hw' => lt_of_le_of_lt
    ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun z => ?_) (half_lt_self hε)⟩
  refine (h (a := z - w') (b := z - w) ?_).le
  rwa [dist_sub_left]

/-- A sum of a point of the half-plane and a point of its closure lies in it. -/
theorem add_mem_halfPlane {a c : ℂ} (ha : a ∈ upperHalfPlaneSet) (hc : 0 ≤ c.im) :
    a + c ∈ upperHalfPlaneSet := by
  show 0 < (a + c).im
  rw [add_im]
  exact add_pos_of_pos_of_nonneg (show 0 < a.im from ha) hc

/-- The translates of a compact set by the multiples in `[0, 1]` of another one. -/
def sweep (K : Set ℂ) : Set ℂ :=
  (fun p : ℂ × ℝ × ℂ => p.1 + (p.2.1 : ℂ) * p.2.2) '' (K ×ˢ Icc (0 : ℝ) 1 ×ˢ K)

/-- The swept set is compact. -/
theorem isCompact_sweep {K : Set ℂ} (hK : IsCompact K) : IsCompact (sweep K) :=
  (hK.prod (isCompact_Icc.prod hK)).image (by fun_prop)

/-- The swept set lies in the half-plane. -/
theorem sweep_subset {K : Set ℂ} (hK : K ⊆ upperHalfPlaneSet) : sweep K ⊆ upperHalfPlaneSet := by
  rintro _ ⟨⟨a, t, c⟩, ⟨ha, ht, hc⟩, rfl⟩
  refine add_mem_halfPlane (hK ha) ?_
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  exact mul_nonneg ht.1 (le_of_lt (show 0 < c.im from hK hc))

/-- The compact set lies in the sweep whenever it has a point to translate by. -/
theorem subset_sweep {K : Set ℂ} : K ⊆ sweep K := fun a ha =>
  ⟨(a, 0, a), ⟨ha, ⟨le_rfl, zero_le_one⟩, ha⟩, by simp⟩

/-- Upward translations do not change a functional that kills derivatives. -/
theorem apply_translateFun_eq {Λ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ} {K : Set ℂ}
    (h0 : ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ sweep K → HasCompactSupport g →
      ∀ (v : ℂ) (q : ℂ →ᵇ ℂ), (∀ z, q z = fderiv ℝ g z v) → Λ q = 0)
    {f : ℂ →ᵇ ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ K)
    {w : ℂ} (hw : w ∈ K) : Λ (translateFun f w) = Λ f := by
  have hD : Continuous fun z => fderiv ℝ f z w :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDc : HasCompactSupport fun z => fderiv ℝ f z w := hfc.fderiv_apply ℝ w
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous hD
  set Df : ℂ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup _ hD C hC
  have hDf : ∀ z, Df z = fderiv ℝ f z w := fun z => rfl
  set τ : ℝ → (ℂ →ᵇ ℂ) := fun t => translateFun f ((t : ℂ) * w)
  have hτ : ∀ t : ℝ, HasDerivAt τ (-translateFun Df ((t : ℂ) * w)) t := by
    intro t
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
      (hDc.uniformContinuous_of_continuous hD) ε hε
    have hev : ∀ᶠ x : ℝ in 𝓝 t, ‖((x : ℂ) - t) * w‖ < δ := by
      have : Tendsto (fun x : ℝ => ‖((x : ℂ) - t) * w‖) (𝓝 t) (𝓝 0) := by
        refine Continuous.tendsto' (by fun_prop) t 0 (by simp)
      exact this.eventually (gt_mem_nhds hδ)
    filter_upwards [hev] with x hx
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    have hseg : ∀ y : ℝ, HasDerivAt (fun y : ℝ => f (z - (y : ℂ) * w))
        (-fderiv ℝ f (z - (y : ℂ) * w) w) y := fun y => by
      have h1 : HasDerivAt (fun y : ℝ => z - (y : ℂ) * w) (-(1 * w)) y :=
        (((hasDerivAt_id y).ofReal_comp).mul_const w).const_sub z
      refine (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt y h1).congr_deriv ?_
      rw [one_mul, map_neg]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => f (z - (y : ℂ) * w) + (y : ℂ) * fderiv ℝ f (z - (t : ℂ) * w) w)
      (f' := fun y => -fderiv ℝ f (z - (y : ℂ) * w) w + 1 * fderiv ℝ f (z - (t : ℂ) * w) w)
      (C := ε) (s := uIcc t x)
      (fun y _ => ((hseg y).add (((hasDerivAt_id y).ofReal_comp).mul_const _)).hasDerivWithinAt)
      (fun y hy => by
        rw [one_mul, neg_add_eq_sub, ← dist_eq_norm]
        refine (hu ?_).le
        rw [dist_eq_norm, show z - (t : ℂ) * w - (z - (y : ℂ) * w) = ((y - t : ℝ) : ℂ) * w by
          push_cast; ring]
        refine lt_of_le_of_lt ?_ hx
        rw [norm_mul, norm_mul, Complex.norm_real, ← Complex.ofReal_sub, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (abs_sub_left_of_mem_uIcc hy) (norm_nonneg w))
      (convex_uIcc t x) left_mem_uIcc right_mem_uIcc
    simp only [τ, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.neg_apply, translateFun_apply, hDf, Complex.real_smul]
    refine le_trans (le_of_eq ?_) hmv
    congr 1
    push_cast
    ring
  have hzero : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → Λ (translateFun Df ((t : ℂ) * w)) = 0 := by
    intro t ht
    have hm : ContDiff ℝ 1 fun z => f (z - (t : ℂ) * w) :=
      hf.comp (contDiff_id.sub contDiff_const)
    have hsup : tsupport (fun z => f (z - (t : ℂ) * w)) ⊆ sweep K := by
      refine (closure_minimal (fun z hz => ?_) ((hfc.isCompact.image
        (show Continuous fun u => u + (t : ℂ) * w by fun_prop)).isClosed)).trans ?_
      · exact ⟨z - (t : ℂ) * w, subset_tsupport _ hz, sub_add_cancel _ _⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨(u, t, w), ⟨hfK hu, ht, hw⟩, rfl⟩
    have hcs : HasCompactSupport fun z => f (z - (t : ℂ) * w) :=
      hfc.comp_homeomorph (Homeomorph.subRight ((t : ℂ) * w))
    refine h0 _ hm hsup hcs w _ fun z => ?_
    rw [translateFun_apply, hDf, fderiv_comp_sub]
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => Λ (τ t)) 0 (Ici t) t := fun t ht =>
    ((Λ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hτ t)).congr_deriv
      (by simp [hzero t ht]) |>.hasDerivWithinAt
  have hc : ContinuousOn (fun t => Λ (τ t)) (Icc 0 1) := fun t _ =>
    (Λ.continuous.continuousAt.comp (hτ t).continuousAt).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc
    (fun t ht => hder t (Ico_subset_Icc_self ht)) 1 ⟨zero_le_one, le_rfl⟩
  have e1 : τ 1 = translateFun f w := by simp [τ]
  have e0 : τ 0 = f := by ext z; simp [τ]
  rw [← e1, hconst, e0]

/-- **A functional that kills derivatives is a multiple of the integral.** -/
theorem mul_integral_eq_of_forall_fderiv {Λ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ} {K : Set ℂ}
    (h0 : ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ sweep K → HasCompactSupport g →
      ∀ (v : ℂ) (q : ℂ →ᵇ ℂ), (∀ z, q z = fderiv ℝ g z v) → Λ q = 0)
    {f ρ : ℂ →ᵇ ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ K)
    (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) (hρK : tsupport ρ ⊆ K) :
    Λ f * ∫ z, ρ z = Λ ρ * ∫ z, f z := by
  have key : ∀ {a c : ℂ →ᵇ ℂ}, ContDiff ℝ 1 a → HasCompactSupport a → tsupport a ⊆ K →
      HasCompactSupport c → tsupport c ⊆ K →
      ∃ F : ℂ →ᵇ ℂ, (∀ z, F z = ∫ w, c w * a (z - w)) ∧ Λ F = Λ a * ∫ w, c w := by
    intro a c ha hac haK hcc hcK
    have hi : Integrable fun w => c w • translateFun a w :=
      Continuous.integrable_of_hasCompactSupport
        (c.continuous.smul (continuous_translateFun hac)) hcc.smul_right
    refine ⟨∫ w, c w • translateFun a w, fun z => ?_, ?_⟩
    · rw [← BoundedContinuousFunction.evalCLM_apply (𝕜 := ℂ) z,
        ← ContinuousLinearMap.integral_comp_comm _ hi]
      exact integral_congr_ae (Eventually.of_forall fun w => by simp)
    · rw [← Λ.integral_comp_comm hi, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ tsupport c
      · simp [apply_translateFun_eq h0 ha hac haK (hcK hw), mul_comm]
      · simp [image_eq_zero_of_notMem_tsupport hw]
  obtain ⟨F, hF, hFv⟩ := key hf hfc hfK hρc hρK
  obtain ⟨G, hG, hGv⟩ := key hρ hρc hρK hfc hfK
  have hFG : F = G := BoundedContinuousFunction.ext fun z => by
    rw [hF, hG, ← integral_sub_left_eq_self (fun w => f w * ρ (z - w)) volume z]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp [mul_comm])
  rw [← hFv, hFG, hGv]

end LowDimensionalTopology.TwistedHodge
