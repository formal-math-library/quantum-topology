/-
The slow and the fast part of a variation over a flat region near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.NearEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.PlaneBound
import Canon.Lemmas.SeibergWitten.ZeroLine.RegionHessian

/-!
# Bounds of the slow and the fast part near a line of zeros

Take a solution over a flat region near a line of zeros of the perturbation that is near the
solutions on the planes across the line. In the coordinates a variation with compact support is a
slow and a fast part. The norms in mean square of the variation and of its linearised equations
bound both parts and their derivatives.

## Main definition

* `SeibergWitten.ZeroLine.IsBoundedPair`: pairs with these bounds.

## Main results

* `SeibergWitten.ZeroLine.IsBoundedPair.isPlaneBounded` and
  `SeibergWitten.ZeroLine.IsBoundedPair.isPlaneBounded_smul`: bounds along the two planes.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_isBoundedPair`: the variations over the region.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The density of the slow part `x` and the fast part `y` in the estimate near the solutions on the
planes. -/
def pairEnergy (μ : ℂ) (c : ℝ → ℝ) (g : ℝ → ℂ → ℝ) (x y : ℂ × ℂ → EuclideanSpace ℂ (Fin 2))
    (p : ℂ × ℂ) : ℝ :=
  ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖ ^ 2 + ‖(fderiv ℝ y p).comp (.inl ℝ ℂ ℂ)‖ ^ 2 +
    ‖(fderiv ℝ y p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 +
    ‖betaSection μ (g p.1.im) p.2‖ ^ 2 * (‖x p‖ ^ 2 + ‖y p‖ ^ 2) +
    fieldSize (c p.1.im) μ p.2 * ‖y p‖ ^ 2

/-- Bounds of the slow part `x` and the fast part `y` of a variation by the norms in mean square `a`
of the variation and `b` of its linearised equations. -/
structure IsBoundedPair (μ : ℂ) (c : ℝ → ℝ) (g : ℝ → ℂ → ℝ) (C a b : ℝ)
    (x y : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)) : Prop where
  contDiff_slow : ContDiff ℝ ∞ x
  contDiff_fast : ContDiff ℝ ∞ y
  hasCompactSupport_slow : HasCompactSupport x
  hasCompactSupport_fast : HasCompactSupport y
  integral_slow_le : ∫ p, ‖x p‖ ^ 2 ≤ a ^ 2
  integral_fast_le : ∫ p, ‖y p‖ ^ 2 ≤ 4 * a ^ 2
  integrable : Integrable (pairEnergy μ c g x y)
  integral_le : ∫ p, pairEnergy μ c g x y p ≤ C * b ^ 2
  /-- The derivatives of the slow part along the second plane, with a weight. -/
  integral_deriv_le (d : ℂ → ℝ) (B : ℝ) (hd : ContDiff ℝ ∞ d) (hB : ∀ z, ‖fderiv ℝ d z‖ ≤ B)
    (h : ∀ p, x p ≠ 0 ∨ y p ≠ 0 → |d p.2| ≤ B) :
    ∫ p : ℂ × ℂ, d p.2 ^ 2 * ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 ≤ C * (B ^ 2 * b ^ 2 +
      ∫ p : ℂ × ℂ, (B ^ 2 + d p.2 ^ 2 * fieldSize (c p.1.im) μ p.2) * ‖x p‖ ^ 2)

section Pair

variable {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {C a b K M ρ : ℝ}
  {x y : ℂ × ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem fieldSize_nonneg (c : ℝ) (m z : ℂ) : 0 ≤ fieldSize c m z := by
  unfold fieldSize
  positivity

theorem le_pairEnergy (p : ℂ × ℂ) :
    ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖ ^ 2 ≤ pairEnergy μ c g x y p ∧
      ‖(fderiv ℝ y p).comp (.inl ℝ ℂ ℂ)‖ ^ 2 ≤ pairEnergy μ c g x y p ∧
      ‖(fderiv ℝ y p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 ≤ pairEnergy μ c g x y p ∧
      ‖betaSection μ (g p.1.im) p.2‖ ^ 2 * ‖x p‖ ^ 2 + fieldSize (c p.1.im) μ p.2 * ‖y p‖ ^ 2 ≤
        pairEnergy μ c g x y p := by
  have h1 := mul_nonneg (fieldSize_nonneg (c p.1.im) μ p.2) (sq_nonneg ‖y p‖)
  have h2 : 0 ≤ ‖betaSection μ (g p.1.im) p.2‖ ^ 2 * ‖x p‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖betaSection μ (g p.1.im) p.2‖ ^ 2 * ‖y p‖ ^ 2 := by positivity
  have h4 := sq_nonneg ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖
  have h5 := sq_nonneg ‖(fderiv ℝ y p).comp (.inl ℝ ℂ ℂ)‖
  have h6 := sq_nonneg ‖(fderiv ℝ y p).comp (.inr ℝ ℂ ℂ)‖
  rw [pairEnergy, mul_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

variable (h : IsBoundedPair μ c g C a b x y)
include h

private theorem IsBoundedPair.integral_le_of_le {f : ℂ × ℂ → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hf' : ∀ p, f p ≤ pairEnergy μ c g x y p) : ∫ p, f p ≤ C * b ^ 2 :=
  (integral_mono_of_nonneg (.of_forall hf) h.integrable (.of_forall hf')).trans h.integral_le

variable (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 1 ≤ C)
include ha hb hC

/-- The fast part. -/
private theorem IsBoundedPair.fast : IsPlaneBounded (2 * C * (a + b)) (C * b) y := by
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  have hab := mul_nonneg ha hb
  refine ⟨h.contDiff_fast, h.hasCompactSupport_fast, by positivity, by positivity, ?_, ?_⟩
  · rw [integral_add (integrable_norm_sq h.contDiff_fast.continuous h.hasCompactSupport_fast)
      (integrable_norm_fderiv_comp_sq h.contDiff_fast h.hasCompactSupport_fast _)]
    have h2 := h.integral_le_of_le (f := fun p => ‖(fderiv ℝ y p).comp (.inl ℝ ℂ ℂ)‖ ^ 2)
      (fun p => sq_nonneg _) fun p => (le_pairEnergy p).2.1
    have h3 := h.integral_fast_le
    nlinarith [mul_le_mul_of_nonneg_right hC2 (sq_nonneg b),
      mul_le_mul_of_nonneg_right (hC.trans hC2) (sq_nonneg a), mul_nonneg (sq_nonneg C) hab]
  · refine (h.integral_le_of_le (fun p => sq_nonneg _) fun p => (le_pairEnergy p).2.2.1).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hC2 (sq_nonneg b)]

private theorem IsBoundedPair.integral_slow_add_le :
    ∫ p, (‖x p‖ ^ 2 + ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖ ^ 2) ≤ (C * (a + b)) ^ 2 := by
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  rw [integral_add (integrable_norm_sq h.contDiff_slow.continuous h.hasCompactSupport_slow)
    (integrable_norm_fderiv_comp_sq h.contDiff_slow h.hasCompactSupport_slow _)]
  have h2 := h.integral_le_of_le (f := fun p => ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖ ^ 2)
    (fun p => sq_nonneg _) fun p => (le_pairEnergy p).1
  have h3 := h.integral_slow_le
  nlinarith [mul_le_mul_of_nonneg_right hC2 (sq_nonneg b),
    mul_le_mul_of_nonneg_right (hC.trans hC2) (sq_nonneg a),
    mul_nonneg (sq_nonneg C) (mul_nonneg ha hb)]

variable (hM : 1 ≤ M)
include hM

/-- The slow part. -/
private theorem IsBoundedPair.slow (hρ : 1 ≤ ρ)
    (hs : ∀ p, x p ≠ 0 → fieldSize (c p.1.im) μ p.2 ≤ M * ρ ^ 2) :
    IsPlaneBounded (C * (a + b)) (2 * C * M * (b + ρ * a)) x := by
  refine ⟨h.contDiff_slow, h.hasCompactSupport_slow, by positivity, by positivity,
    h.integral_slow_add_le ha hb hC, ?_⟩
  have h1 := h.integral_deriv_le (fun _ => 1) 1 contDiff_const (by simp) (by simp)
  simp only [one_pow, one_mul] at h1
  have h2 : ∫ p : ℂ × ℂ, (1 + fieldSize (c p.1.im) μ p.2) * ‖x p‖ ^ 2 ≤
      (1 + M * ρ ^ 2) * a ^ 2 := by
    refine (integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (add_nonneg zero_le_one
      (fieldSize_nonneg _ _ _)) (sq_nonneg _)) ((integrable_norm_sq h.contDiff_slow.continuous
        h.hasCompactSupport_slow).const_mul (1 + M * ρ ^ 2)) (.of_forall fun p => ?_)).trans ?_
    · rcases eq_or_ne (x p) 0 with hp | hp
      · simp [hp]
      · exact mul_le_mul_of_nonneg_right (by linarith [hs p hp]) (sq_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h.integral_slow_le (by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)).trans ?_)
  have h3 : 1 ≤ M * ρ ^ 2 := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hρ)
  have hM2 : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
  calc C * (b ^ 2 + (1 + M * ρ ^ 2) * a ^ 2) ≤ C ^ 2 * (4 * M ^ 2 * (b ^ 2 + ρ ^ 2 * a ^ 2)) := by
        refine mul_le_mul (le_self_pow₀ hC two_ne_zero) ?_ (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg a),
          mul_le_mul_of_nonneg_right (hM.trans hM2) (sq_nonneg b),
          mul_le_mul_of_nonneg_right hM2 (mul_nonneg (sq_nonneg ρ) (sq_nonneg a))]
    _ ≤ C ^ 2 * (4 * M ^ 2 * (b + ρ * a) ^ 2) := by
        have h4 : 0 ≤ b * (ρ * a) := by positivity
        gcongr
        nlinarith
    _ = (2 * C * M * (b + ρ * a)) ^ 2 := by ring

/-- The slow part times the coordinate. -/
private theorem IsBoundedPair.smul_slow (hK : 1 ≤ K)
    (hs : ∀ p, x p ≠ 0 ∨ y p ≠ 0 → ‖p.2‖ ≤ K ∧ fieldSize (c p.1.im) μ p.2 ≤ M * ρ ^ 2 ∧
      ρ ^ 2 * ‖p.2‖ ^ 2 ≤ M * ‖betaSection μ (g p.1.im) p.2‖ ^ 2) :
    IsPlaneBounded (K * (C * (a + b))) (4 * C * K * M * (a + b)) fun p => p.2 • x p := by
  have hK0 : 0 ≤ K := by linarith
  have hxs := h.contDiff_slow
  have hxc := h.hasCompactSupport_slow
  have hD (p : ℂ × ℂ) : fderiv ℝ (fun p : ℂ × ℂ => p.2 • x p) p =
      p.2 • fderiv ℝ x p + (ContinuousLinearMap.snd ℝ ℂ ℂ).smulRight (x p) :=
    (hasFDerivAt_snd.fun_smul (hxs.differentiable (by simp) p).hasFDerivAt).fderiv
  have h1 (p : ℂ × ℂ) : ‖(fderiv ℝ (fun p : ℂ × ℂ => p.2 • x p) p).comp (.inl ℝ ℂ ℂ)‖ =
        ‖p.2‖ * ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖ ∧
      ‖(fderiv ℝ (fun p : ℂ × ℂ => p.2 • x p) p).comp (.inr ℝ ℂ ℂ)‖ ≤
        ‖p.2‖ * ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ + ‖x p‖ := by
    rw [hD]
    constructor
    · rw [← norm_smul]
      congr 1
      ext v
      simp
    · rw [ContinuousLinearMap.add_comp, ← norm_smul]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_)
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_))
      · congr 1
      · simp [norm_smul, mul_comm]
  have h2 (p : ℂ × ℂ) (hp : p ∈ tsupport x) : ‖p.2‖ ≤ K :=
    closure_minimal (fun p hp => (hs p (.inl hp)).1) (isClosed_le continuous_snd.norm
      continuous_const) hp
  refine ⟨contDiff_snd.smul hxs, hxc.mono fun p hp h => hp (by simp [h]), by positivity,
    by positivity, ?_, ?_⟩
  · have h3 := (integrable_norm_sq (μ := (volume : Measure (ℂ × ℂ))) hxs.continuous hxc).fun_add
      (integrable_norm_fderiv_comp_sq hxs hxc (.inl ℝ ℂ ℂ))
    refine (integral_mono_of_nonneg (.of_forall fun p => by positivity) (h3.const_mul (K ^ 2))
      (.of_forall fun p => ?_)).trans ((integral_const_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left (h.integral_slow_add_le ha hb hC) (sq_nonneg K)).trans_eq
          (mul_pow _ _ _).symm))
    change ‖p.2 • x p‖ ^ 2 + ‖(fderiv ℝ (fun p : ℂ × ℂ => p.2 • x p) p).comp (.inl ℝ ℂ ℂ)‖ ^ 2 ≤
      K ^ 2 * (‖x p‖ ^ 2 + ‖(fderiv ℝ x p).comp (.inl ℝ ℂ ℂ)‖ ^ 2)
    rw [(h1 p).1, norm_smul, mul_pow, mul_pow, ← mul_add]
    by_cases hp : p ∈ tsupport x
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h2 p hp) 2)
        (by positivity)
    · rw [image_eq_zero_of_notMem_tsupport hp, fderiv_of_notMem_tsupport ℝ hp]
      simp
  · have h3 {d : ℂ → ℝ} (hd : ContDiff ℝ ∞ d) (hd1 : ∀ z, ‖fderiv ℝ d z‖ ≤ K)
        (hd2 : ∀ z, |d z| ≤ ‖z‖) :
        ∫ p : ℂ × ℂ, d p.2 ^ 2 * ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 ≤
          C * (K ^ 2 * b ^ 2 + (K ^ 2 * a ^ 2 + M ^ 2 * (C * b ^ 2))) := by
      refine (h.integral_deriv_le d K hd hd1 fun p hp => (hd2 _).trans (hs p hp).1).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith))
      have i1 := (integrable_norm_sq (μ := (volume : Measure (ℂ × ℂ))) hxs.continuous
        hxc).const_mul (K ^ 2)
      have i2 := h.integrable.const_mul (M ^ 2)
      refine (integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (add_nonneg (sq_nonneg K)
        (mul_nonneg (sq_nonneg _) (fieldSize_nonneg _ _ _))) (sq_nonneg _)) (i1.fun_add i2)
          (.of_forall fun p => ?_)).trans ?_
      · change (K ^ 2 + d p.2 ^ 2 * fieldSize (c p.1.im) μ p.2) * ‖x p‖ ^ 2 ≤
          K ^ 2 * ‖x p‖ ^ 2 + M ^ 2 * pairEnergy μ c g x y p
        have h4 := (le_pairEnergy (μ := μ) (c := c) (g := g) (x := x) (y := y) p).2.2.2
        have h5 := mul_nonneg (fieldSize_nonneg (c p.1.im) μ p.2) (sq_nonneg ‖y p‖)
        rcases eq_or_ne (x p) 0 with hp | hp
        · rw [hp, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h4
          rw [hp, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, zero_add]
          exact mul_nonneg (sq_nonneg M) (h5.trans h4)
        · obtain ⟨-, h6, h7⟩ := hs p (.inl hp)
          have h8 : d p.2 ^ 2 ≤ ‖p.2‖ ^ 2 := sq_le_sq.2 ((hd2 _).trans_eq (abs_norm _).symm)
          have h9 : d p.2 ^ 2 * fieldSize (c p.1.im) μ p.2 ≤
              M ^ 2 * ‖betaSection μ (g p.1.im) p.2‖ ^ 2 := by
            refine (mul_le_mul h8 h6 (fieldSize_nonneg _ _ _) (sq_nonneg _)).trans ?_
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h9 (sq_nonneg ‖x p‖),
            mul_le_mul_of_nonneg_left h4 (sq_nonneg M), mul_nonneg (sq_nonneg M) h5]
      · rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h.integral_slow_le (sq_nonneg K))
          (mul_le_mul_of_nonneg_left h.integral_le (sq_nonneg M))
    have h4 := h3 reCLM.contDiff (fun z => by simpa using hK) fun z => abs_re_le_norm z
    have h5 := h3 imCLM.contDiff (fun z => by simpa using hK) fun z => abs_im_le_norm z
    have i1 := (integrable_norm_sq (μ := (volume : Measure (ℂ × ℂ))) hxs.continuous hxc).const_mul 2
    have i2 {d : ℂ → ℝ} (hd : Continuous d) :
        Integrable fun p : ℂ × ℂ => d p.2 ^ 2 * ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport (((hd.comp continuous_snd).pow 2).mul
        (((hxs.continuous_fderiv (by simp)).clm_comp continuous_const).norm.pow 2))
          ((hxc.fderiv ℝ).mono fun p hp h' => hp (by simp [show fderiv ℝ x p = 0 from h']))
    have i3 := ((i2 continuous_re).fun_add (i2 continuous_im)).const_mul 2
    refine (integral_mono_of_nonneg (.of_forall fun p => by positivity) (i1.fun_add i3)
      (.of_forall fun p => ?_)).trans ?_
    · change ‖(fderiv ℝ (fun p : ℂ × ℂ => p.2 • x p) p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 ≤
        2 * ‖x p‖ ^ 2 + 2 * (p.2.re ^ 2 * ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 +
          p.2.im ^ 2 * ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ ^ 2)
      have h6 : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        ring
      rw [← add_mul, ← h6, ← mul_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (h1 p).2 2).trans ?_
      linarith [sq_nonneg (‖p.2‖ * ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ - ‖x p‖)]
    · rw [integral_add i1 i3, integral_const_mul, integral_const_mul,
        integral_add (i2 continuous_re) (i2 continuous_im)]
      have h6 := h.integral_slow_le
      simp only [reCLM_apply, imCLM_apply] at h4 h5
      have e1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      have e2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
      have e3 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
      calc 2 * (∫ p, ‖x p‖ ^ 2) + 2 * ((∫ p : ℂ × ℂ, p.2.re ^ 2 *
            ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) + ∫ p : ℂ × ℂ, p.2.im ^ 2 *
              ‖(fderiv ℝ x p).comp (.inr ℝ ℂ ℂ)‖ ^ 2)
          ≤ 2 * a ^ 2 + 4 * (C * (K ^ 2 * b ^ 2 + (K ^ 2 * a ^ 2 + M ^ 2 * (C * b ^ 2)))) := by
            linarith
        _ ≤ 2 * (C ^ 2 * (K ^ 2 * M ^ 2) * (a ^ 2 + b ^ 2)) +
            4 * (2 * (C ^ 2 * (K ^ 2 * M ^ 2)) * (a ^ 2 + b ^ 2)) := by
            have e4 : C * K ^ 2 ≤ C ^ 2 * (K ^ 2 * M ^ 2) :=
              mul_le_mul e3 (le_mul_of_one_le_right (sq_nonneg K) e2) (sq_nonneg K) (sq_nonneg C)
            have e5 : C ^ 2 * M ^ 2 ≤ C ^ 2 * (K ^ 2 * M ^ 2) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg M) e1) (sq_nonneg C)
            have e6 : 1 ≤ C ^ 2 * (K ^ 2 * M ^ 2) := one_le_mul_of_one_le_of_one_le
              (one_le_pow₀ hC) (one_le_mul_of_one_le_of_one_le e1 e2)
            nlinarith [mul_le_mul_of_nonneg_right e4 (sq_nonneg a), mul_le_mul_of_nonneg_right e4
              (sq_nonneg b), mul_le_mul_of_nonneg_right e5 (sq_nonneg b),
              mul_le_mul_of_nonneg_right e6 (sq_nonneg a), mul_nonneg (zero_le_one.trans e6)
                (sq_nonneg a), mul_nonneg (zero_le_one.trans e6) (sq_nonneg b)]
        _ ≤ (4 * C * K * M * (a + b)) ^ 2 := by
            have e4 : 0 ≤ C ^ 2 * (K ^ 2 * M ^ 2) := by positivity
            nlinarith [mul_nonneg e4 (mul_nonneg ha hb), mul_nonneg e4 (sq_nonneg a),
              mul_nonneg e4 (sq_nonneg b)]

/-- **Bounds along the two planes** of both parts. -/
theorem IsBoundedPair.isPlaneBounded (hρ : 1 ≤ ρ)
    (hs : ∀ p, x p ≠ 0 → fieldSize (c p.1.im) μ p.2 ≤ M * ρ ^ 2) :
    IsPlaneBounded (2 * C * (a + b)) (2 * C * M * (b + ρ * a)) x ∧
      IsPlaneBounded (2 * C * (a + b)) (2 * C * M * (b + ρ * a)) y := by
  have h1 : 0 ≤ C * (a + b) := by positivity
  have h2 : 0 ≤ ρ * a := by positivity
  refine ⟨(h.slow ha hb hC hM hρ hs).mono (by linarith) le_rfl, (h.fast ha hb hC).mono le_rfl ?_⟩
  calc C * b ≤ 2 * C * 1 * (b + ρ * a) := by nlinarith
    _ ≤ 2 * C * M * (b + ρ * a) := by gcongr

/-- **Bounds along the two planes** of the slow part times the coordinate, and of the fast part. -/
theorem IsBoundedPair.isPlaneBounded_smul (hK : 1 ≤ K)
    (hs : ∀ p, x p ≠ 0 ∨ y p ≠ 0 → ‖p.2‖ ≤ K ∧ fieldSize (c p.1.im) μ p.2 ≤ M * ρ ^ 2 ∧
      ρ ^ 2 * ‖p.2‖ ^ 2 ≤ M * ‖betaSection μ (g p.1.im) p.2‖ ^ 2) :
    IsPlaneBounded (2 * C * K * (a + b)) (4 * C * K * M * (a + b)) (fun p => p.2 • x p) ∧
      IsPlaneBounded (2 * C * K * (a + b)) (4 * C * K * M * (a + b)) y := by
  have h1 : 0 ≤ C * (a + b) := by positivity
  refine ⟨(h.smul_slow ha hb hC hM hK hs).mono (by nlinarith) le_rfl,
    (h.fast ha hb hC).mono (by nlinarith) ?_⟩
  calc C * b ≤ 4 * C * 1 * 1 * (a + b) := by nlinarith
    _ ≤ 4 * C * K * M * (a + b) := by gcongr

end Pair

/-- Functions that are near the linearised equations have compact support. -/
private theorem hasCompactSupport_of_norm_sub_le {κ : ℝ} {μ : ℂ} {g : ℂ → ℂ → ℝ} {B : ℂ → ℂ → ℝ}
    {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    {S : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (hx : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hy : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2)
    (hS : ∀ b z, ‖S b z - baseHessian κ μ g x y b z‖ ≤ B b z * (‖x b z‖ + ‖y b z‖)) :
    HasCompactSupport fun p : ℂ × ℂ => S p.1 p.2 := by
  refine .intro (IsCompact.union hx hy) fun p hp => ?_
  let X (p : ℂ × ℂ) := WithLp.toLp 2 (x p.1 p.2, y p.1 p.2)
  have h1 : X =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hp (.inl h),
      notMem_tsupport_iff_eventuallyEq.1 fun h => hp (.inr h)] with q h2 h3
    simp only [X]
    exact congrArg (WithLp.toLp 2) (Prod.ext h2 h3)
  have h2 : baseHessian κ μ g x y p.1 p.2 = _ := baseHessian_eq κ μ g (X := X)
    ((differentiableAt_const 0).congr_of_eventuallyEq h1)
  have h3 : X p = 0 := h1.eq_of_nhds
  have h4 : x p.1 p.2 = 0 := congrArg WithLp.fst h3
  have h5 : y p.1 p.2 = 0 := congrArg WithLp.snd h3
  have h6 := hS p.1 p.2
  rw [h2, h1.fderiv_eq, h3, h4, h5] at h6
  simpa using h6

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The norm in mean square of a function over a flat region, from its values in the coordinates. -/
private theorem integral_norm_sq_eq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v m : Fin 3 → ℝ}
    {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f) (hi : InjOn f D) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {W : ℝ → Y → E} (hW : IsCompactPath W) (hW0 : ∀ t, ∀ y ∉ f '' D, W t y = 0) {Z : ℂ → ℂ → F}
    (hZ0 : ∀ b z : ℂ, (b.im, z) ∉ D → Z b z = 0)
    (hZ : ∀ b z : ℂ, (b.im, z) ∈ D → ‖W (s * b.re) (f (b.im, z))‖ = ‖Z b z‖) :
    ∫ b, ∫ z, ‖Z b z‖ ^ 2 = pathMean e W ^ 2 := by
  rw [hf.pathMean_sq_eq he hi hW.1 hW.2 hW0 hs]
  congr 1 with b
  congr 1 with z
  by_cases hz : (b.im, z) ∈ D
  · rw [indicator_of_mem hz, hZ b z hz]
  · rw [indicator_of_notMem hz, hZ0 b z hz, norm_zero, zero_pow two_ne_zero]

/-- **The slow and the fast part** of a variation with compact support over the region, in the
coordinates, and their bounds. -/
theorem IsNearSlices.exists_isBoundedPair {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ V : ℝ → Y → SpinorPair,
        IsTestField {q : ℝ × Y | q.2 ∈ f '' D} V →
        ∃ x y : ℂ × ℂ → EuclideanSpace ℂ (Fin 2),
          IsBoundedPair μ c g C (pathMean e V) (pathMean e (pathHessian he u s A φ V)) x y ∧
          (∀ b z : ℂ, (b.im, z) ∉ D → x (b, z) = 0 ∧ y (b, z) = 0) ∧
          ∀ b z : ℂ, (b.im, z) ∈ D →
            ‖slowHalf s v (-v) n (V (s * b.re) (f (b.im, z)))‖ = ‖x (b, z)‖ ∧
            ‖V (s * b.re) (f (b.im, z)) - slowHalf s v (-v) n (V (s * b.re) (f (b.im, z)))‖ =
              ‖y (b, z)‖ := by
  obtain ⟨ε, C, hε, hC, h1⟩ := exists_integral_le_baseHessian hκ
  refine ⟨ε / 6, 1 + C, by positivity, by linarith,
    fun {e he u v m n w D f μ c g A φ} hu h hA hφ s hs V hV => ?_⟩
  obtain ⟨x, y, S, hx, hy, hxc, hyc, hS, hSb, h0, hn⟩ := h.exists_pair_hessian hu hs hA hφ hV
  rw [mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)] at hSb
  have hc : ContDiff ℝ ∞ fun b : ℂ => c b.im := h.contDiff.comp imCLM.contDiff
  have hcb (b : ℂ) : ‖fderiv ℝ (fun b : ℂ => c b.im) b‖ ≤ ε * ‖μ‖ := by
    have h3 : HasFDerivAt (fun b : ℂ => c b.im) (deriv c b.im • imCLM) b :=
      (h.contDiff.differentiable (by simp) b.im).hasDerivAt.comp_hasFDerivAt b imCLM.hasFDerivAt
    rw [h3.fderiv, norm_smul, imCLM_norm, mul_one]
    exact (h.abs_deriv_le b.im).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg μ))
  obtain ⟨h3, h4⟩ := h1 h.rate_ne_zero hc hcb (fun b => h.isPotential b.im) x y S hx hy hxc hyc hS
    hSb
  have hf := h.isFlatRegion
  have hi := h.injOn
  have h0' {W : ℝ → Y → SpinorPair} (hW : IsTestField {q : ℝ × Y | q.2 ∈ f '' D} W) (t : ℝ) (y : Y)
      (hy : y ∉ f '' D) : W t y = 0 := image_eq_zero_of_notMem_tsupport
    (f := fun q : ℝ × Y => W q.1 q.2) (x := (t, y)) fun h' => hy (hW.2.2 h')
  have hL := hf.isTestField_pathHessian (he := he) (A := A) (φ := φ) hu h.direction_eq hA hφ s hV
  have hSL : ∫ b, ∫ z, ‖S b z‖ ^ 2 = pathMean e (pathHessian he u s A φ V) ^ 2 :=
    integral_norm_sq_eq he hf hi hs hL.isCompactPath (h0' hL) (fun b z hz => (h0 b z hz).2.2)
      fun b z hz => (hn b z hz).2.2
  have hW := hV.slowHalf (v := fun _ _ => v) (m := fun _ _ => -v) (n := fun _ => n) contMDiff_const
    contMDiff_const contMDiff_const s
  have hWV (t : ℝ) (y : Y) : ‖slowHalf s v (-v) n (V t y)‖ ≤ ‖V t y‖ :=
    norm_slowHalf_le hf.dotProduct_line.le (by simpa using hf.dotProduct_line.le)
      h.isFlatFrame.spinorDirection.le s (V t y)
  have hI := integrable_norm_sq_terms hκ h.rate_ne_zero hc (fun b => h.isPotential b.im) hx hy
    hxc hyc
  have hsq : pairEnergy μ c g (fun p => x p.1 p.2) (fun p => y p.1 p.2) = _ := funext fun p => by
    rw [pairEnergy, ← (fderiv_curry hx p.1 p.2).1, ← (fderiv_curry hy p.1 p.2).1,
      ← (fderiv_curry hy p.1 p.2).2]
  have hm (W : ℝ → Y → SpinorPair) : 0 ≤ pathMean e W := Real.sqrt_nonneg _
  refine ⟨fun p => x p.1 p.2, fun p => y p.1 p.2, ⟨hx, hy, hxc, hyc, ?_, ?_, ?_, ?_,
    fun d B hd hdB hdx => ?_⟩, fun b z hz => ⟨(h0 b z hz).1, (h0 b z hz).2.1⟩,
      fun b z hz => ⟨(hn b z hz).1, (hn b z hz).2.1⟩⟩
  · refine (integral_prod (fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2)
      (integrable_norm_sq hx.continuous hxc)).trans_le ((integral_norm_sq_eq he hf hi hs
        hW.isCompactPath (h0' hW) (fun b z hz => (h0 b z hz).1) fun b z hz =>
          (hn b z hz).1).trans_le (pow_le_pow_left₀ (hm _) ?_ 2))
    exact (hV.isCompactPath.pathMean_le_mul he zero_le_one fun t y =>
      (hWV t y).trans_eq (one_mul _).symm).trans_eq (one_mul _)
  · refine (integral_prod (fun p : ℂ × ℂ => ‖y p.1 p.2‖ ^ 2)
      (integrable_norm_sq hy.continuous hyc)).trans_le ((integral_norm_sq_eq he hf hi hs
        (hV.isCompactPath.sub hW.isCompactPath)
          (fun t y hy => (congrArg₂ (· - ·) (h0' hV t y hy) (h0' hW t y hy)).trans (sub_zero 0))
          (fun b z hz => (h0 b z hz).2.1) fun b z hz => (hn b z hz).2.1).trans_le
          ((pow_le_pow_left₀ (hm _) ?_ 2).trans_eq (show (2 * pathMean e V) ^ 2 = _ by ring)))
    exact hV.isCompactPath.pathMean_le_mul he zero_le_two fun t y =>
      (norm_sub_le _ _).trans (by linarith [hWV t y])
  · exact hsq ▸ hI
  · rw [hsq]
    refine (integral_prod _ hI).trans_le (h3.trans ?_)
    rw [hSL]
    nlinarith [sq_nonneg (pathMean e (pathHessian he u s A φ V))]
  · have hSc := hasCompactSupport_of_norm_sub_le hxc hyc hSb
    have hS2 := (integrable_norm_sq (μ := (volume : Measure (ℂ × ℂ))) hS hSc).const_mul (B ^ 2)
    have hx2 : Integrable fun p : ℂ × ℂ =>
        (B ^ 2 + d p.2 ^ 2 * fieldSize (c p.1.im) μ p.2) * ‖x p.1 p.2‖ ^ 2 := by
      refine Continuous.integrable_of_hasCompactSupport ?_
        (hxc.mono fun p hp h' => hp (by simp [show x p.1 p.2 = 0 from h']))
      have h5 := hd.continuous
      have h6 := h.contDiff.continuous
      have h7 := hx.continuous
      unfold fieldSize
      fun_prop
    have h9 (p : ℂ × ℂ) := (fderiv_curry hx p.1 p.2).2
    have hdx2 : Integrable fun p : ℂ × ℂ => d p.2 ^ 2 * ‖fderiv ℝ (x p.1) p.2‖ ^ 2 := by
      simp only [h9]
      refine Continuous.integrable_of_hasCompactSupport (((hd.continuous.comp
        continuous_snd).pow 2).mul (((hx.continuous_fderiv (by simp)).clm_comp
          continuous_const).norm.pow 2)) ((hxc.fderiv ℝ).mono fun p hp h' => hp ?_)
      simp [show fderiv ℝ (fun p : ℂ × ℂ => x p.1 p.2) p = 0 from h']
    have h5 : ∫ p : ℂ × ℂ, d p.2 ^ 2 * ‖fderiv ℝ (x p.1) p.2‖ ^ 2 = _ := integral_prod _ hdx2
    have h6 : ∫ p : ℂ × ℂ, (B ^ 2 * ‖S p.1 p.2‖ ^ 2 +
      (B ^ 2 + d p.2 ^ 2 * fieldSize (c p.1.im) μ p.2) * ‖x p.1 p.2‖ ^ 2) = _ :=
        integral_prod _ (hS2.fun_add hx2)
    have h7 : ∫ p : ℂ × ℂ, ‖S p.1 p.2‖ ^ 2 = _ := integral_prod _ (integrable_norm_sq hS hSc)
    have h8 := h5.trans_le ((h4 d B hd hdB fun b z hbz => hdx (b, z) hbz).trans_eq
      (congrArg (C * ·) h6.symm))
    rw [integral_add hS2 hx2, integral_const_mul, h7, hSL] at h8
    simp only [h9] at h8
    refine h8.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (by positivity)
      (integral_nonneg fun p => mul_nonneg (add_nonneg (sq_nonneg B) (mul_nonneg (sq_nonneg _) ?_))
        (sq_nonneg _))))
    unfold fieldSize
    positivity

end SeibergWitten.ZeroLine
