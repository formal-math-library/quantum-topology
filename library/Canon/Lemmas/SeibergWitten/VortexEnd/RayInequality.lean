/-
An integral inequality for a Cauchy-Riemann equation along a ray.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Bounded solutions along a ray

Along a line on which a slowly changing field of positive length ends at a zero, the linearised
equation for a normal field is a Cauchy-Riemann equation with a conjugate term, which is large where
the field is short. Its bounded solutions have little mass where the field is short: it is bounded
by the mass where they are cut off.

The proof is an inequality of Bochner's kind for solutions that are cut off away from the zero.
Functions that grow slowly from the zero extend it.

## Main results

* `SeibergWitten.VortexEnd.integral_ray_le`: the inequality.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

private theorem fderiv_mul_conj {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v : ℝ × ℝ) :
    fderiv ℝ (fun p => f p * conj (g p)) p v =
      f p * conj (fderiv ℝ g p v) + fderiv ℝ f p v * conj (g p) := by
  have h := hf.hasFDerivAt.mul (conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hg.hasFDerivAt)
  rw [show (fun p => f p * conj (g p)) = f * (conjCLE.toContinuousLinearMap ∘ g) from rfl, h.fderiv]
  simp [mul_comm]

private theorem fderiv_im {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (v : ℝ × ℝ) :
    fderiv ℝ (fun p => (f p).im) p v = (fderiv ℝ f p v).im :=
  congr($((imCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv) v)

private theorem fderiv_re {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (v : ℝ × ℝ) :
    fderiv ℝ (fun p => (f p).re) p v = (fderiv ℝ f p v).re :=
  congr($((reCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv) v)

private theorem contDiff_of_forall_mem_tsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport f
    · exact h x hx
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)

/-- The pointwise form of the identity of Bochner for the Cauchy-Riemann operator with a conjugate
term. -/
private theorem norm_sq_sub_eq (v v₁ v₂ s q q' : ℂ) :
    ‖v₂ - I * v₁ - q * conj v‖ ^ 2 = ‖v₂‖ ^ 2 + ‖v₁‖ ^ 2 + ‖q‖ ^ 2 * ‖v‖ ^ 2 +
        (conj q' * v ^ 2).re + ((v * conj s + v₁ * conj v₂).im -
          (v * v * conj 0 + (v * v₁ + v₁ * v) * conj q).im) +
      (-(v * conj s + v₂ * conj v₁).im - (v * v * conj q' + (v * v₂ + v₂ * v) * conj q).re) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]
  ring

/-- The total derivatives in the identity of Bochner. -/
private theorem norm_sq_sub_eq_add_fderiv {V : ℝ × ℝ → ℂ} {q : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (hq : ∀ p ∈ tsupport V, DifferentiableAt ℝ q p.2) (p : ℝ × ℝ) :
    ‖fderiv ℝ V p (0, 1) - I * fderiv ℝ V p (1, 0) - q p.2 * conj (V p)‖ ^ 2 =
      ‖fderiv ℝ V p (0, 1)‖ ^ 2 + ‖fderiv ℝ V p (1, 0)‖ ^ 2 + ‖q p.2‖ ^ 2 * ‖V p‖ ^ 2 +
          (conj (deriv q p.2) * V p ^ 2).re +
        fderiv ℝ (fun p => (V p * conj (fderiv ℝ V p (0, 1))).im -
          (V p * V p * conj (q p.2)).im) p (1, 0) +
        fderiv ℝ (fun p => -(V p * conj (fderiv ℝ V p (1, 0))).im -
          (V p * V p * conj (q p.2)).re) p (0, 1) := by
  by_cases hp : p ∈ tsupport V
  · have h₀ := hV.differentiable (by simp) p
    have h₁ (v : ℝ × ℝ) : DifferentiableAt ℝ (fun p => fderiv ℝ V p v) p :=
      ((hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) p
    have h₂ : HasFDerivAt (fun p : ℝ × ℝ => q p.2) _ p :=
      (hq p hp).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd
    have h₃ (v w : ℝ × ℝ) : fderiv ℝ (fun p => fderiv ℝ V p v) p w =
        fderiv ℝ (fun p => fderiv ℝ V p w) p v := by
      have h (v w : ℝ × ℝ) : fderiv ℝ (fun p => fderiv ℝ V p v) p w =
          fderiv ℝ (fderiv ℝ V) p w v := by
        rw [fderiv_clm_apply ((hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)
          (differentiableAt_const v)]
        simp
      rw [h, h, ((contDiff_infty.1 hV 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq]
    have h₄ : DifferentiableAt ℝ (fun p => V p * V p) p := h₀.mul h₀
    have h₅ (v : ℝ × ℝ) : fderiv ℝ (fun p => V p * V p) p v =
        V p * fderiv ℝ V p v + fderiv ℝ V p v * V p := by
      rw [fderiv_fun_mul h₀ h₀]
      simp [mul_comm]
    have h₆ (v : ℝ × ℝ) : DifferentiableAt ℝ (fun p => V p * conj (fderiv ℝ V p v)) p :=
      h₀.mul (conjCLE.toContinuousLinearMap.differentiableAt.comp p (h₁ v))
    have h₇ : DifferentiableAt ℝ (fun p => V p * V p * conj (q p.2)) p :=
      (h₀.mul h₀).mul (conjCLE.toContinuousLinearMap.differentiableAt.comp p h₂.differentiableAt)
    have h₈ {f : ℝ × ℝ → ℂ} (hf : DifferentiableAt ℝ f p) :
        DifferentiableAt ℝ (fun p => (f p).im) p ∧ DifferentiableAt ℝ (fun p => (f p).re) p :=
      ⟨imCLM.differentiableAt.comp p hf, reCLM.differentiableAt.comp p hf⟩
    rw [fderiv_fun_sub (h₈ (h₆ _)).1 (h₈ h₇).1, fderiv_fun_sub (h₈ (h₆ _)).1.fun_neg (h₈ h₇).2,
      fderiv_fun_neg]
    simp only [sub_apply, neg_apply, fderiv_im (h₆ _), fderiv_im h₇, fderiv_re h₇,
      fderiv_mul_conj h₀ (h₁ _), fderiv_mul_conj h₄ h₂.differentiableAt, h₂.fderiv, h₅,
      h₃ (1, 0) (0, 1)]
    simpa [add_assoc] using norm_sq_sub_eq (V p) (fderiv ℝ V p (1, 0)) (fderiv ℝ V p (0, 1))
      (fderiv ℝ (fun p => fderiv ℝ V p (0, 1)) p (1, 0)) (q p.2) (deriv q p.2)
  · have h := notMem_tsupport_iff_eventuallyEq.1 hp
    have h₁ : fderiv ℝ V p = 0 := by simp [h.fderiv_eq]
    have h₂ : (fun p => (V p * conj (fderiv ℝ V p (0, 1))).im - (V p * V p * conj (q p.2)).im)
        =ᶠ[𝓝 p] 0 := h.mono fun x hx => by simp [hx]
    have h₃ : (fun p => -(V p * conj (fderiv ℝ V p (1, 0))).im - (V p * V p * conj (q p.2)).re)
        =ᶠ[𝓝 p] 0 := h.mono fun x hx => by simp [hx]
    rw [h₂.fderiv_eq, h₃.fderiv_eq, h₁, h.eq_of_nhds]
    simp

/-- **The inequality of Bochner** for the Cauchy-Riemann operator with a conjugate term. -/
private theorem integral_norm_sq_le {V : ℝ × ℝ → ℂ} {c : ℝ → ℝ} {m : ℂ} (hV : ContDiff ℝ ∞ V)
    (hVc : HasCompactSupport V) (hc : ContDiff ℝ ∞ c)
    (h : ∀ p ∈ tsupport V, 0 < c p.2 ∧ 10 * |deriv c p.2| ≤ ‖m‖) :
    (Integrable fun p => (‖m‖ / c p.2 * ‖V p‖) ^ 2) ∧
      19 / 5 * ∫ p, (‖m‖ / c p.2 * ‖V p‖) ^ 2 ≤ ∫ p, ‖fderiv ℝ V p (0, 1) -
        I * fderiv ℝ V p (1, 0) - 2 * I * m / c p.2 * conj (V p)‖ ^ 2 := by
  have hq (p : ℝ × ℝ) (hp : p ∈ tsupport V) :
      ContDiffAt ℝ ∞ (fun x => 2 * I * m / (c x : ℂ)) p.2 := by
    have h1 : ContDiffAt ℝ ∞ (fun x => (c x : ℂ)⁻¹) p.2 :=
      (ofRealCLM.contDiff.contDiffAt.comp p.2 hc.contDiffAt).inv (ofReal_ne_zero.2 (h p hp).1.ne')
    simpa only [div_eq_mul_inv] using contDiffAt_const.mul h1
  have hs {f : ℝ × ℝ → ℂ} (hf : ∀ p, V p = 0 → f p = 0) : tsupport f ⊆ tsupport V :=
    closure_mono fun p hp h => hp (hf p h)
  have hV' (v : ℝ × ℝ) : ContDiff ℝ ∞ fun p => fderiv ℝ V p v :=
    (hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hQ : ContDiff ℝ ∞ fun p => 2 * I * m / c p.2 * conj (V p) :=
    contDiff_of_forall_mem_tsupport fun p hp => ((hq p (hs (fun p h => by simp [h]) hp)).comp p
      contDiffAt_snd).mul (conjCLE.contDiff.contDiffAt.comp p hV.contDiffAt)
  have hP : ContDiff ℝ ∞ fun p => V p * V p * conj (2 * I * m / c p.2) :=
    contDiff_of_forall_mem_tsupport fun p hp => (hV.mul hV).contDiffAt.mul
      (conjCLE.contDiff.contDiffAt.comp p ((hq p (hs (fun p h => by simp [h]) hp)).comp p
        contDiffAt_snd))
  have hf₁ : ContDiff ℝ ∞ fun p => (V p * conj (fderiv ℝ V p (0, 1))).im -
      (V p * V p * conj (2 * I * m / c p.2)).im :=
    (imCLM.contDiff.comp (hV.mul (conjCLE.contDiff.comp (hV' _)))).sub (imCLM.contDiff.comp hP)
  have hf₂ : ContDiff ℝ ∞ fun p => -(V p * conj (fderiv ℝ V p (1, 0))).im -
      (V p * V p * conj (2 * I * m / c p.2)).re :=
    (imCLM.contDiff.comp (hV.mul (conjCLE.contDiff.comp (hV' _)))).neg.sub (reCLM.contDiff.comp hP)
  have hc₁ : HasCompactSupport fun p => (V p * conj (fderiv ℝ V p (0, 1))).im -
      (V p * V p * conj (2 * I * m / c p.2)).im := hVc.mono fun p hp h => hp (by simp [h])
  have hc₂ : HasCompactSupport fun p => -(V p * conj (fderiv ℝ V p (1, 0))).im -
      (V p * V p * conj (2 * I * m / c p.2)).re := hVc.mono fun p hp h => hp (by simp [h])
  have hp (p : ℝ × ℝ) : 19 / 5 * (‖m‖ / c p.2 * ‖V p‖) ^ 2 +
      (fderiv ℝ (fun p => (V p * conj (fderiv ℝ V p (0, 1))).im -
          (V p * V p * conj (2 * I * m / c p.2)).im) p (1, 0) +
        fderiv ℝ (fun p => -(V p * conj (fderiv ℝ V p (1, 0))).im -
          (V p * V p * conj (2 * I * m / c p.2)).re) p (0, 1)) ≤
      ‖fderiv ℝ V p (0, 1) - I * fderiv ℝ V p (1, 0) - 2 * I * m / c p.2 * conj (V p)‖ ^ 2 := by
    rw [norm_sq_sub_eq_add_fderiv hV fun p hp => (hq p hp).differentiableAt (by simp), ← add_assoc]
    gcongr
    by_cases h0 : V p = 0
    · simp only [h0, norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_re, add_zero]
      positivity
    obtain ⟨hc0, hcm⟩ := h p (subset_tsupport V h0)
    have h1 : HasDerivAt (fun x => 2 * I * m / (c x : ℂ))
        (-(2 * I * m * (deriv c p.2 : ℝ)) / (c p.2 : ℂ) ^ 2) p.2 := by
      simpa using (hasDerivAt_const p.2 (2 * I * m)).fun_div
        ((hc.differentiable (by simp) p.2).hasDerivAt.ofReal_comp) (ofReal_ne_zero.2 hc0.ne')
    rw [h1.deriv]
    have h2 : ‖2 * I * m / c p.2‖ = 2 * (‖m‖ / c p.2) := by
      simp [abs_of_pos hc0, mul_div_assoc]
    have h3 : |(conj (-(2 * I * m * (deriv c p.2 : ℝ)) / (c p.2 : ℂ) ^ 2) * V p ^ 2).re| ≤
        1 / 5 * (‖m‖ / c p.2 * ‖V p‖) ^ 2 := by
      refine (abs_re_le_norm _).trans ?_
      have h4 : ‖conj (-(2 * I * m * (deriv c p.2 : ℝ)) / (c p.2 : ℂ) ^ 2) * V p ^ 2‖ =
          2 * |deriv c p.2| * (‖m‖ / c p.2 ^ 2 * ‖V p‖ ^ 2) := by
        simp [abs_of_pos hc0]
        ring
      rw [h4]
      refine (mul_le_mul_of_nonneg_right (by linarith : 2 * |deriv c p.2| ≤ 1 / 5 * ‖m‖)
        (by positivity)).trans_eq (by ring)
    have h5 := (abs_le.1 h3).1
    rw [h2]
    nlinarith [sq_nonneg ‖fderiv ℝ V p (0, 1)‖, sq_nonneg ‖fderiv ℝ V p (1, 0)‖]
  have hi₁ : Integrable fun p => fderiv ℝ (fun p => (V p * conj (fderiv ℝ V p (0, 1))).im -
      (V p * V p * conj (2 * I * m / c p.2)).im) p (1, 0) :=
    ((hf₁.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc₁.fderiv_apply ℝ _)
  have hi₂ : Integrable fun p => fderiv ℝ (fun p => -(V p * conj (fderiv ℝ V p (1, 0))).im -
      (V p * V p * conj (2 * I * m / c p.2)).re) p (0, 1) :=
    ((hf₂.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc₂.fderiv_apply ℝ _)
  have hi₃ : Integrable fun p => (‖m‖ / c p.2 * ‖V p‖) ^ 2 := by
    refine (((hQ.continuous.norm.pow 2).integrable_of_hasCompactSupport (hVc.mono fun p hp h => hp
      (by simp [h]))).const_mul (1 / 4)).congr (ae_of_all _ fun p => ?_)
    simp [mul_pow, div_pow]
    ring
  have hi₄ : Integrable fun p =>
      ‖fderiv ℝ V p (0, 1) - I * fderiv ℝ V p (1, 0) - 2 * I * m / c p.2 * conj (V p)‖ ^ 2 := by
    refine ((((hV' (0, 1)).continuous.sub (continuous_const.mul (hV' (1, 0)).continuous)).sub
      hQ.continuous).norm.pow 2).integrable_of_hasCompactSupport (hVc.mono' fun p hp => ?_)
    by_contra h
    exact hp (by simp [(notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq,
      (notMem_tsupport_iff_eventuallyEq.1 h).eq_of_nhds])
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have h1 := integral_mono ((hi₃.const_mul (19 / 5)).add (hi₁.add hi₂)) hi₄ hp
  refine ⟨hi₃, ?_⟩
  rwa [integral_add' (hi₃.const_mul _) (hi₁.add hi₂), integral_add' hi₁ hi₂,
    AngularForm.integral_fderiv_apply_eq_zero (hf₁.of_le (by simp)) hc₁,
    AngularForm.integral_fderiv_apply_eq_zero (hf₂.of_le (by simp)) hc₂, integral_const_mul,
    add_zero, add_zero] at h1

/-- Functions with compact support that tend to one. -/
private theorem exists_time_cutoff : ∃ (χ : ℕ → ℝ → ℝ) (C : ℝ), (∀ n, ContDiff ℝ ∞ (χ n) ∧
    HasCompactSupport (χ n) ∧ ∀ t, χ n t ∈ Icc 0 1 ∧ |deriv (χ n) t| ≤ C) ∧
      ∀ t, ∀ᶠ n in atTop, χ n t = 1 ∧ deriv (χ n) t = 0 := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hρ : ContDiff ℝ ∞ ρ := ρ.contDiff
  obtain ⟨C, hC⟩ := (hρ.continuous_deriv (by simp)).bounded_above_of_compact_support
    ρ.hasCompactSupport.deriv
  refine ⟨fun n t => ρ ((n + 1 : ℝ)⁻¹ * t), C, fun n => ⟨hρ.comp (contDiff_const.mul contDiff_id),
    ρ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (n + 1 : ℝ)⁻¹ (by positivity)),
    fun t => ⟨⟨ρ.nonneg, ρ.le_one⟩, ?_⟩⟩, fun t => ?_⟩
  · rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by simp))).trans (hC _)
  · filter_upwards [eventually_gt_atTop ⌈|t|⌉₊] with n hn
    have h1 : ∀ᶠ s in 𝓝 t, ρ ((n + 1 : ℝ)⁻¹ * s) = 1 := by
      have h2 : |t| < n + 1 :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hn.trans (Nat.lt_succ_self n))
      filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds h2)] with s hs
      refine ρ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact (inv_mul_le_one₀ (by positivity)).2 hs.le
    exact ⟨h1.self_of_nhds, (EventuallyEq.deriv_eq h1).trans (deriv_const _ _)⟩

section Ray

variable {m : ℂ} {c β φ χ : ℝ → ℝ} {U : Set ℝ} {κ : ℝ} {h : ℝ × ℝ → ℂ}

/-- The product of a solution with functions of the two variables. -/
private def cutRay (χ β φ : ℝ → ℝ) (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (χ p.1 * β p.1 * φ p.2 : ℝ) * h p

private theorem tsupport_cutRay : tsupport (cutRay χ β φ h) ⊆ {p | p.2 ∈ tsupport φ} := by
  refine closure_minimal (fun _ hp => subset_tsupport φ fun h0 => hp ?_)
    ((isClosed_tsupport φ).preimage continuous_snd)
  simp [cutRay, h0]

private theorem contDiff_cutRay (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ) (hβ : ContDiff ℝ ∞ β)
    (hφ : ContDiff ℝ ∞ φ) (hφU : tsupport φ ⊆ U) (hh : ContDiffOn ℝ ∞ h (univ ×ˢ U)) :
    ContDiff ℝ ∞ (cutRay χ β φ h) :=
  contDiff_of_forall_mem_tsupport fun _ hp => (ofRealCLM.contDiff.comp
    (((hχ.comp contDiff_fst).mul (hβ.comp contDiff_fst)).mul (hφ.comp contDiff_snd))).contDiffAt.mul
      (hh.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hφU (tsupport_cutRay hp)⟩))

private theorem hasCompactSupport_cutRay (hχ : HasCompactSupport χ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (cutRay χ β φ h) :=
  HasCompactSupport.intro (hχ.isCompact.prod hφ.isCompact) fun p hp => by
    by_cases h1 : p.1 ∈ tsupport χ
    · simp [cutRay, image_eq_zero_of_notMem_tsupport fun h2 => hp ⟨h1, h2⟩]
    · simp [cutRay, image_eq_zero_of_notMem_tsupport h1]

/-- The Cauchy-Riemann operator of a solution that is cut off. -/
private theorem fderiv_cutRay (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ) (hβ : ContDiff ℝ ∞ β)
    (hφ : ContDiff ℝ ∞ φ) (hh : ContDiffOn ℝ ∞ h (univ ×ˢ U)) {p : ℝ × ℝ} (hp : p.2 ∈ U)
    (h1 : fderiv ℝ h p (0, 1) = I * fderiv ℝ h p (1, 0) + 2 * I * m / c p.2 * conj (h p) -
      (deriv c p.2 / c p.2 * (h p).re : ℝ)) :
    fderiv ℝ (cutRay χ β φ h) p (0, 1) - I * fderiv ℝ (cutRay χ β φ h) p (1, 0) -
        2 * I * m / c p.2 * conj (cutRay χ β φ h p) =
      (χ p.1 * β p.1 * deriv φ p.2 : ℝ) * h p -
        I * ((deriv χ p.1 * β p.1 + χ p.1 * deriv β p.1) * φ p.2 : ℝ) * h p -
          (χ p.1 * β p.1 * φ p.2 : ℝ) * (deriv c p.2 / c p.2 * (h p).re : ℝ) := by
  have h2 := (hh.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp⟩)).differentiableAt
    (by simp)
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => χ p.1 * β p.1 * φ p.2) _ p :=
    (((hχ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst).mul
      ((hβ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst)).mul
        ((hφ.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd)
  have h4 : HasFDerivAt (cutRay χ β φ h) _ p :=
    (ofRealCLM.hasFDerivAt.comp p h3).mul h2.hasFDerivAt
  rw [h4.fderiv]
  simp [h1, cutRay]
  ring

/-- The error that comes from the functions with which a solution is cut off. -/
private theorem norm_cutRay_le {p : ℝ × ℝ} {a : ℝ} (hχ : 0 ≤ χ p.1)
    (hβ : 10 * |deriv β p.1| ≤ κ * β p.1) (hβ0 : 0 ≤ β p.1)
    (hc : 0 < c p.2 ∧ κ * c p.2 ≤ ‖m‖ ∧ 10 * |deriv c p.2| ≤ ‖m‖)
    (ha : a = (|deriv φ p.2| * χ p.1 + |deriv χ p.1| * |φ p.2|) * (β p.1 * ‖h p‖)) :
    ‖(χ p.1 * β p.1 * deriv φ p.2 : ℝ) * h p -
        I * ((deriv χ p.1 * β p.1 + χ p.1 * deriv β p.1) * φ p.2 : ℝ) * h p -
          (χ p.1 * β p.1 * φ p.2 : ℝ) * (deriv c p.2 / c p.2 * (h p).re : ℝ)‖ ^ 2 ≤
      10 / 9 * a ^ 2 + 2 / 5 * (‖m‖ / c p.2 * ‖cutRay χ β φ h p‖) ^ 2 := by
  obtain ⟨hc0, hcκ, hc'⟩ := hc
  have h1 : |deriv β p.1| ≤ 1 / 10 * (‖m‖ / c p.2) * β p.1 := by
    have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hc0).2 hcκ) hβ0
    linarith
  have h2 : |deriv c p.2 / c p.2| ≤ 1 / 10 * (‖m‖ / c p.2) := by
    rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0, mul_assoc, div_mul_cancel₀ _ hc0.ne']
    linarith
  have h3 : ‖cutRay χ β φ h p‖ = χ p.1 * β p.1 * |φ p.2| * ‖h p‖ := by
    simp [cutRay, abs_of_nonneg hχ, abs_of_nonneg hβ0]
  have h4 : ‖(χ p.1 * β p.1 * deriv φ p.2 : ℝ) * h p‖ =
      |deriv φ p.2| * χ p.1 * (β p.1 * ‖h p‖) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hχ,
      abs_of_nonneg hβ0]
    ring
  have h5 : ‖I * ((deriv χ p.1 * β p.1 + χ p.1 * deriv β p.1) * φ p.2 : ℝ) * h p‖ ≤
      |deriv χ p.1| * |φ p.2| * (β p.1 * ‖h p‖) +
        1 / 10 * (‖m‖ / c p.2 * ‖cutRay χ β φ h p‖) := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul, h3]
    have h6 : |deriv χ p.1 * β p.1 + χ p.1 * deriv β p.1| ≤
        |deriv χ p.1| * β p.1 + χ p.1 * (1 / 10 * (‖m‖ / c p.2) * β p.1) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hβ0]
      · rw [abs_mul, abs_of_nonneg hχ]
        exact mul_le_mul_of_nonneg_left h1 hχ
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (abs_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  have h6 : ‖(χ p.1 * β p.1 * φ p.2 : ℝ) * ((deriv c p.2 / c p.2 * (h p).re : ℝ) : ℂ)‖ ≤
      1 / 10 * (‖m‖ / c p.2 * ‖cutRay χ β φ h p‖) := by
    rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul (deriv c p.2 / c p.2), abs_of_nonneg hχ, abs_of_nonneg hβ0, h3]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h2 (abs_re_le_norm _) (abs_nonneg _)
      (by positivity)) (by positivity)).trans_eq (by ring)
  have h7 := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl) |>.trans
    (add_le_add (add_le_add h4.le h5) h6)
  refine (pow_le_pow_left₀ (norm_nonneg _) (h7.trans_eq (c := a + 1 / 5 *
    (‖m‖ / c p.2 * ‖cutRay χ β φ h p‖)) (by rw [ha]; ring)) 2).trans ?_
  linarith [sq_nonneg (a / 3 - 3 / 5 * (‖m‖ / c p.2 * ‖cutRay χ β φ h p‖))]

/-- The inequality for a solution that is cut off in both variables. -/
private theorem integral_cutRay_le (hU : IsOpen U) (hc : ContDiff ℝ ∞ c)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hcφ : ∀ x ∈ tsupport φ, 0 < c x ∧ κ * c x ≤ ‖m‖ ∧ 10 * |deriv c x| ≤ ‖m‖)
    (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ t, 10 * |deriv β t| ≤ κ * β t) (hβ0 : ∀ t, 0 ≤ β t)
    (hh : ContDiffOn ℝ ∞ h (univ ×ˢ U))
    (h1 : ∀ t, ∀ x ∈ U, fderiv ℝ h (t, x) (0, 1) = I * fderiv ℝ h (t, x) (1, 0) +
      2 * I * m / c x * conj (h (t, x)) - (deriv c x / c x * (h (t, x)).re : ℝ))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) :
    153 / 50 * ∫ p, (‖m‖ / c p.2 * ‖cutRay χ β φ h p‖) ^ 2 ≤
      ∫ p : ℝ × ℝ, ((|deriv φ p.2| * χ p.1 + |deriv χ p.1| * |φ p.2|) * (β p.1 * ‖h p‖)) ^ 2 := by
  have hV := contDiff_cutRay hU hχ hβ hφ hφU hh
  have hVc : HasCompactSupport (cutRay χ β φ h) := hasCompactSupport_cutRay hχc hφc
  obtain ⟨h2, h3⟩ := integral_norm_sq_le (m := m) hV hVc hc fun p hp =>
    ⟨(hcφ p.2 (tsupport_cutRay hp)).1, (hcφ p.2 (tsupport_cutRay hp)).2.2⟩
  set a : ℝ × ℝ → ℝ := fun p =>
    (|deriv φ p.2| * χ p.1 + |deriv χ p.1| * |φ p.2|) * (β p.1 * ‖h p‖) with ha
  have ha0 (p : ℝ × ℝ) (hp : p.2 ∉ tsupport φ) : a p = 0 := by
    simp [ha, image_eq_zero_of_notMem_tsupport hp,
      Function.notMem_support.1 fun h => hp (support_deriv_subset h)]
  have ha1 : Continuous a := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p.2 ∈ tsupport φ
    · have h4 := (hh.contDiffAt ((isOpen_univ.prod hU).mem_nhds
        ⟨mem_univ p.1, hφU hp⟩)).continuousAt
      have h5 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (deriv f) :=
        hf.continuous_deriv (by simp)
      exact (((((h5 hφ).comp continuous_snd).abs.mul (hχ.continuous.comp continuous_fst)).add
        (((h5 hχ).comp continuous_fst).abs.mul
          (hφ.continuous.comp continuous_snd).abs)).continuousAt).mul
        ((hβ.continuous.comp continuous_fst).continuousAt.mul h4.norm)
    · exact continuousAt_const.congr (mem_of_superset (((isClosed_tsupport φ).preimage
        continuous_snd).isOpen_compl.mem_nhds hp) fun q hq => (ha0 q hq).symm)
  have ha2 : Integrable fun p => a p ^ 2 :=
    (ha1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (hχc.isCompact.prod hφc.isCompact) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport χ
        · simp [ha0 p fun h2 => hp ⟨h1, h2⟩]
        · simp [ha, image_eq_zero_of_notMem_tsupport h1,
            Function.notMem_support.1 fun h => h1 (support_deriv_subset h)])
  have h4 (p : ℝ × ℝ) : ‖fderiv ℝ (cutRay χ β φ h) p (0, 1) -
      I * fderiv ℝ (cutRay χ β φ h) p (1, 0) - 2 * I * m / c p.2 * conj (cutRay χ β φ h p)‖ ^ 2 ≤
        10 / 9 * a p ^ 2 + 2 / 5 * (‖m‖ / c p.2 * ‖cutRay χ β φ h p‖) ^ 2 := by
    by_cases hp : p.2 ∈ tsupport φ
    · rw [fderiv_cutRay hU hχ hβ hφ hh (hφU hp) (h1 p.1 p.2 (hφU hp))]
      exact norm_cutRay_le (hχ0 _) (hβ' _) (hβ0 _) (hcφ _ hp) rfl
    · have h5 : cutRay χ β φ h =ᶠ[𝓝 p] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h6 => hp (tsupport_cutRay h6)
      rw [h5.fderiv_eq, h5.eq_of_nhds]
      simp only [Pi.zero_def, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, sub_zero,
        map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
  have h5 := integral_mono_of_nonneg (ae_of_all _ fun p => by positivity)
    ((ha2.const_mul (10 / 9)).add (h2.const_mul (2 / 5))) (ae_of_all _ h4)
  rw [integral_add' (ha2.const_mul (10 / 9)) (h2.const_mul (2 / 5)), integral_const_mul,
    integral_const_mul] at h5
  change _ ≤ ∫ p, a p ^ 2
  linarith

private theorem continuous_weight (hU : IsOpen U) (hβ : Continuous β)
    (hh : ContinuousOn h (univ ×ˢ U)) {w : ℝ → ℝ} (hw : Continuous w) (hwU : tsupport w ⊆ U) :
    Continuous fun p : ℝ × ℝ => w p.2 * (β p.1 * ‖h p‖) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ tsupport w
  · exact (hw.comp continuous_snd).continuousAt.mul ((hβ.comp continuous_fst).continuousAt.mul
      ((hh p ⟨mem_univ _, hwU hp⟩).continuousAt
        ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hwU hp⟩)).norm)
  · refine (continuousAt_const (y := (0 : ℝ))).congr (mem_of_superset (((isClosed_tsupport
      w).preimage continuous_snd).isOpen_compl.mem_nhds hp) fun q hq => ?_)
    simp [image_eq_zero_of_notMem_tsupport (f := w) hq]

/-- The mean square over all times, with a weight. -/
private theorem integrable_weight (hU : IsOpen U) (hβ : Continuous β)
    (hβi : Integrable fun t => β t ^ 2) (hh : ContinuousOn h (univ ×ˢ U)) {M : ℝ}
    (hM : ∀ p, ‖h p‖ ≤ M) {w : ℝ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hwU : tsupport w ⊆ U) : (Integrable fun p : ℝ × ℝ => (w p.2 * (β p.1 * ‖h p‖)) ^ 2) ∧
      ∫ p : ℝ × ℝ, (w p.2 * (β p.1 * ‖h p‖)) ^ 2 =
        ∫ x in U, w x ^ 2 * ∫ t, (β t * ‖h (t, x)‖) ^ 2 := by
  have h2 : Integrable fun p : ℝ × ℝ => (w p.2 * (β p.1 * ‖h p‖)) ^ 2 := by
    refine ((hβi.mul_prod ((hw.pow 2).integrable_of_hasCompactSupport (hwc.mono fun x hx h0 =>
      hx (by simp [h0])))).const_mul (M ^ 2)).mono'
        ((continuous_weight hU hβ hh hw hwU).pow 2).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hM p) 2
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
    calc w p.2 ^ 2 * (β p.1 ^ 2 * ‖h p‖ ^ 2) ≤ w p.2 ^ 2 * (β p.1 ^ 2 * M ^ 2) := by gcongr
      _ = M ^ 2 * (β p.1 ^ 2 * w p.2 ^ 2) := by ring
  refine ⟨h2, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod_symm _ h2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
  · simp only [mul_pow, integral_const_mul]
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport fun h3 => hx (hwU h3)]

/-- The inequality for a solution that is cut off where the coefficients are smooth. -/
private theorem weighted_le (hU : IsOpen U) (hc : ContDiff ℝ ∞ c)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hcφ : ∀ x ∈ tsupport φ, 0 < c x ∧ κ * c x ≤ ‖m‖ ∧ 10 * |deriv c x| ≤ ‖m‖)
    (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ t, 10 * |deriv β t| ≤ κ * β t) (hβ0 : ∀ t, 0 ≤ β t)
    (hβi : Integrable fun t => β t ^ 2) (hh : ContDiffOn ℝ ∞ h (univ ×ˢ U)) {M : ℝ}
    (hM : ∀ p, ‖h p‖ ≤ M)
    (h1 : ∀ t, ∀ x ∈ U, fderiv ℝ h (t, x) (0, 1) = I * fderiv ℝ h (t, x) (1, 0) +
      2 * I * m / c x * conj (h (t, x)) - (deriv c x / c x * (h (t, x)).re : ℝ)) :
    Continuous (fun x => ‖m‖ / c x * φ x) ∧
      153 / 50 * ∫ x in U, (‖m‖ / c x * φ x) ^ 2 * ∫ t, (β t * ‖h (t, x)‖) ^ 2 ≤
        ∫ x in U, deriv φ x ^ 2 * ∫ t, (β t * ‖h (t, x)‖) ^ 2 := by
  obtain ⟨χ, C, hχ, hχ1⟩ := exists_time_cutoff
  have hC : 0 ≤ C := (abs_nonneg _).trans ((hχ 0).2.2 0).2
  have hs {w : ℝ → ℝ} (hw : ∀ x, φ x = 0 → w x = 0) : tsupport w ⊆ tsupport φ :=
    closure_mono fun x hx h => hx (hw x h)
  have hw₁ : Continuous fun x => ‖m‖ / c x * φ x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · exact (continuousAt_const.div hc.continuous.continuousAt (hcφ x hx).1.ne').mul
        hφ.continuous.continuousAt
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [hy])
  have hw₂ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hw₂' : tsupport (deriv φ) ⊆ tsupport φ :=
    closure_minimal support_deriv_subset (isClosed_tsupport φ)
  obtain ⟨i₁, e₁⟩ := integrable_weight hU hβ.continuous hβi hh.continuousOn hM hw₁
    (hφc.mono fun x hx h => hx (by simp [h])) ((hs fun x h => by simp [h]).trans hφU)
  obtain ⟨i₂, e₂⟩ := integrable_weight hU hβ.continuous hβi hh.continuousOn hM hw₂ hφc.deriv
    (hw₂'.trans hφU)
  refine ⟨hw₁, ?_⟩
  rw [← e₁, ← e₂]
  have t₁ : Tendsto (fun n => ∫ p, (‖m‖ / c p.2 * ‖cutRay (χ n) β φ h p‖) ^ 2) atTop
      (𝓝 (∫ p : ℝ × ℝ, (‖m‖ / c p.2 * φ p.2 * (β p.1 * ‖h p‖)) ^ 2)) := by
    have h2 (n : ℕ) (p : ℝ × ℝ) : (‖m‖ / c p.2 * ‖cutRay (χ n) β φ h p‖) ^ 2 =
        χ n p.1 ^ 2 * (‖m‖ / c p.2 * φ p.2 * (β p.1 * ‖h p‖)) ^ 2 := by
      simp only [cutRay, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp only [h2]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (((hχ n).1.continuous.comp
      continuous_fst).pow 2).aestronglyMeasurable.mul i₁.1) i₁ (fun n => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ ((hχ n).2.2 p.1).1.1 ((hχ n).2.2 p.1).1.2)
    · exact tendsto_const_nhds.congr' ((hχ1 p.1).mono fun n hn => by simp [hn.1])
  have t₂ : Tendsto (fun n => ∫ p : ℝ × ℝ,
      ((|deriv φ p.2| * χ n p.1 + |deriv (χ n) p.1| * |φ p.2|) * (β p.1 * ‖h p‖)) ^ 2) atTop
        (𝓝 (∫ p : ℝ × ℝ, (deriv φ p.2 * (β p.1 * ‖h p‖)) ^ 2)) := by
    have hw₃ : tsupport (fun x => |deriv φ x| + C * |φ x|) ⊆ tsupport φ :=
      closure_minimal (fun x hx => by
        by_contra h2
        exact hx (by simp [image_eq_zero_of_notMem_tsupport h2,
          Function.notMem_support.1 fun h => h2 (support_deriv_subset h)])) (isClosed_tsupport φ)
    obtain ⟨i₃, -⟩ := integrable_weight hU hβ.continuous hβi hh.continuousOn hM
      (w := fun x => |deriv φ x| + C * |φ x|)
      (hw₂.abs.add (continuous_const.mul hφ.continuous.abs))
      (hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) hw₃) (hw₃.trans hφU)
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) i₃
      (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · have h2 := (((hχ n).1.continuous.comp continuous_fst).mul (continuous_weight hU hβ.continuous
        hh.continuousOn hw₂.abs ((closure_mono fun x (hx : |deriv φ x| ≠ 0) =>
          abs_ne_zero.1 hx).trans (hw₂'.trans hφU)))).add ((((hχ n).1.continuous_deriv
            (by simp)).comp continuous_fst).abs.mul (continuous_weight hU hβ.continuous
              hh.continuousOn hφ.continuous.abs ((hs fun x h => by simp [h]).trans hφU)))
      refine ((h2.pow 2).congr fun p => ?_).aestronglyMeasurable
      simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      ring
    · rw [Real.norm_of_nonneg (by positivity)]
      obtain ⟨h2, h3⟩ := (hχ n).2.2 p.1
      have h4 : |deriv φ p.2| * χ n p.1 + |deriv (χ n) p.1| * |φ p.2| ≤
          |deriv φ p.2| + C * |φ p.2| :=
        add_le_add (mul_le_of_le_one_right (abs_nonneg _) h2.2)
          (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
      have h5 := h2.1
      have h6 := hβ0 p.1
      gcongr
    · refine tendsto_const_nhds.congr' ((hχ1 p.1).mono fun n hn => ?_)
      simp [hn.1, hn.2, mul_pow]
  exact le_of_tendsto_of_tendsto' (t₁.const_mul _) t₂ fun n => integral_cutRay_le hU hc hφ hφc hφU
    hcφ hβ hβ' hβ0 hh h1 (hχ n).1 (hχ n).2.1 fun t => ((hχ n).2.2 t).1.1

end Ray

/-! ### Functions with which the end of a ray is cut off -/

/-- Functions that are zero near the origin. -/
private theorem exists_end_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧
    l =ᶠ[𝓝 0] 0 ∧ (∀ x, l x ∈ Icc 0 1) ∧ (∀ x, 2 * ε ≤ |x| → l x = 1) ∧
      (∀ x, 2 * ε < |x| → deriv l x = 0) ∧ ∀ x, ε * |deriv l x| ≤ C := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hρ : ContDiff ℝ ∞ ρ := ρ.contDiff
  obtain ⟨C, hC⟩ := (hρ.continuous_deriv (by simp)).bounded_above_of_compact_support
    ρ.hasCompactSupport.deriv
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun ε hε => ?_⟩
  have h1 (x : ℝ) (hx : 2 * ε ≤ |x|) : 1 - ρ (ε⁻¹ * x) = 1 := by
    rw [sub_eq_self]
    refine ρ.zero_of_le_dist ?_
    rwa [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div,
      le_div_iff₀ hε]
  refine ⟨fun x => 1 - ρ (ε⁻¹ * x), contDiff_const.sub (hρ.comp (contDiff_const.mul contDiff_id)),
    ?_, fun x => ⟨sub_nonneg.2 ρ.le_one, sub_le_self _ ρ.nonneg⟩, h1, fun x hx => ?_, fun x => ?_⟩
  · filter_upwards [ball_mem_nhds (0 : ℝ) hε] with x hx
    refine sub_eq_zero.2 (ρ.one_of_mem_closedBall ?_).symm
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hε)]
    exact (inv_mul_le_one₀ hε).2 hx.le
  · have h2 : (fun x => 1 - ρ (ε⁻¹ * x)) =ᶠ[𝓝 x] fun _ => 1 :=
      (continuous_abs.continuousAt.eventually (eventually_gt_nhds hx)).mono fun y hy => h1 y hy.le
    rw [h2.deriv_eq, deriv_const]
  · rw [deriv_const_sub, deriv_comp_mul_left, abs_neg, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hε), mul_inv_cancel_left₀ hε.ne']
    exact hC _

/-- Functions that are zero near the origin and grow slowly from there. -/
private theorem exists_slow_end_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ε ≤ 1 → ∃ l : ℝ → ℝ,
    ContDiff ℝ ∞ l ∧ l =ᶠ[𝓝 0] 0 ∧ (∀ x, l x ∈ Icc 0 1) ∧ (∀ x, 2 * ε ≤ |x| → 1 / 2 ≤ l x) ∧
      ∀ x, |x| * |deriv l x| ≤ 2 * l x + C * |x| := by
  obtain ⟨C, hC0, hC⟩ := exists_end_cutoff
  refine ⟨4 * C, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨l, hl, h0, h1, h2, h3, h4⟩ := hC (ε ^ 2) (by positivity)
  have hp (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hg (x : ℝ) : HasDerivAt (fun x => x ^ 2 / (x ^ 2 + ε ^ 2))
      (2 * x * ε ^ 2 / (x ^ 2 + ε ^ 2) ^ 2) x := by
    have h5 := (hasDerivAt_pow 2 x).fun_div ((hasDerivAt_pow 2 x).add_const (ε ^ 2)) (hp x).ne'
    refine h5.congr_deriv ?_
    congr 1
    simp
    ring
  have hg1 (x : ℝ) : x ^ 2 / (x ^ 2 + ε ^ 2) ≤ 1 :=
    (div_le_one (hp x)).2 (le_add_of_nonneg_right (sq_nonneg ε))
  refine ⟨fun x => x ^ 2 / (x ^ 2 + ε ^ 2) * l x, ?_, ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_,
    fun x => ?_⟩
  · exact ((contDiff_id.pow 2).div ((contDiff_id.pow 2).add contDiff_const) fun x =>
      (hp x).ne').mul hl
  · exact h0.mono fun x hx => by simp [hx]
  · exact mul_nonneg (by positivity) (h1 x).1
  · exact mul_le_one₀ (hg1 x) (h1 x).1 (h1 x).2
  · beta_reduce
    rw [h2 x ((mul_le_mul_of_nonneg_left (by nlinarith) zero_le_two).trans hx), mul_one,
      div_le_div_iff₀ two_pos (hp x), ← sq_abs x]
    nlinarith
  · rw [((hg x).fun_mul (hl.differentiable (by simp) x).hasDerivAt).deriv]
    have h5 : |x| * |2 * x * ε ^ 2 / (x ^ 2 + ε ^ 2) ^ 2| ≤ 2 * (x ^ 2 / (x ^ 2 + ε ^ 2)) := by
      have h6 : |x| * |2 * x * ε ^ 2 / (x ^ 2 + ε ^ 2) ^ 2| =
          2 * (x ^ 2 / (x ^ 2 + ε ^ 2)) * (ε ^ 2 / (x ^ 2 + ε ^ 2)) := by
        rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (pow_pos (hp x) 2),
          abs_of_pos (pow_pos hε 2), ← sq_abs x]
        field_simp
      rw [h6]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (hp x)).2 (le_add_of_nonneg_left (sq_nonneg x)))
    have h6 : x ^ 2 / (x ^ 2 + ε ^ 2) * |deriv l x| ≤ 4 * C := by
      rcases le_or_gt |x| (2 * ε ^ 2) with hx | hx
      · have h7 : x ^ 2 / (x ^ 2 + ε ^ 2) ≤ 4 * ε ^ 2 := by
          rw [div_le_iff₀ (hp x)]
          nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2, sq_abs x, sq_nonneg (ε * x)]
        refine (mul_le_mul_of_nonneg_right h7 (abs_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h4 x) (by norm_num)
      · rw [h3 x hx, abs_zero, mul_zero]
        positivity
    have h7 := abs_add_le (2 * x * ε ^ 2 / (x ^ 2 + ε ^ 2) ^ 2 * l x)
      (x ^ 2 / (x ^ 2 + ε ^ 2) * deriv l x)
    rw [abs_mul, abs_mul, abs_of_nonneg (h1 x).1, abs_of_nonneg (by positivity :
      0 ≤ x ^ 2 / (x ^ 2 + ε ^ 2))] at h7
    refine (mul_le_mul_of_nonneg_left h7 (abs_nonneg x)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h5 (h1 x).1, mul_le_mul_of_nonneg_left h6 (abs_nonneg x)]

/-! ### The end of a ray -/

section End

variable {F p ψ l : ℝ → ℝ} {U : Set ℝ} {M r : ℝ}

/-- A function is cut off at the boundary of an open set where another function is zero. -/
private theorem exists_indicator (hU : IsOpen U) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hl : ContDiff ℝ ∞ l) (h : ∀ x ∈ tsupport ψ, x ∈ closure U → x ∈ U ∨ l =ᶠ[𝓝 x] 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∩ tsupport ψ ∧
      ∀ x ∈ U, φ x = ψ x * l x ∧ deriv φ x = deriv ψ x * l x + ψ x * deriv l x := by
  have h1 (x : ℝ) (hx : x ∈ U) : U.indicator (fun x => ψ x * l x) =ᶠ[𝓝 x] fun x => ψ x * l x :=
    (hU.eventually_mem hx).mono fun y hy => indicator_of_mem hy _
  have h2 (x : ℝ) (hx : x ∉ U) : U.indicator (fun x => ψ x * l x) =ᶠ[𝓝 x] 0 := by
    by_cases hx' : x ∈ closure U
    · have h3 : ∀ᶠ y in 𝓝 x, ψ y * l y = 0 := by
        by_cases h4 : x ∈ tsupport ψ
        · exact ((h x h4 hx').resolve_left hx).mono fun y hy => by simp [hy]
        · exact (notMem_tsupport_iff_eventuallyEq.1 h4).mono fun y hy => by simp [hy]
      exact h3.mono fun y hy => by simp [hy]
    · exact (isClosed_closure.isOpen_compl.eventually_mem hx').mono fun y hy =>
        indicator_of_notMem (fun h => hy (subset_closure h)) _
  have h3 : tsupport (U.indicator fun x => ψ x * l x) ⊆ tsupport ψ := closure_mono fun x hx h0 =>
    hx (by simp [h0])
  refine ⟨U.indicator fun x => ψ x * l x, contDiff_iff_contDiffAt.2 fun x => ?_,
    hψc.isCompact.of_isClosed_subset (isClosed_tsupport _) h3, fun x hx => ⟨?_, h3 hx⟩, fun x hx =>
      ⟨indicator_of_mem hx _, ?_⟩⟩
  · by_cases hx : x ∈ U
    · exact (hψ.mul hl).contDiffAt.congr_of_eventuallyEq (h1 x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (h2 x hx)
  · by_contra hx'
    exact notMem_tsupport_iff_eventuallyEq.2 (h2 x hx') hx
  · rw [(h1 x hx).deriv_eq, ((hψ.differentiable (by simp) x).hasDerivAt.fun_mul
      (hl.differentiable (by simp) x).hasDerivAt).deriv]

/-- The inequality for a function that is cut off at the end of the ray. -/
private theorem cut_le (hU : IsOpen U) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hB : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U ∩ tsupport ψ →
      IntegrableOn (fun x => (p x * φ x) ^ 2 * F x) U ∧
        153 / 50 * ∫ x in U, (p x * φ x) ^ 2 * F x ≤ ∫ x in U, deriv φ x ^ 2 * F x)
    (hl : ContDiff ℝ ∞ l) (h : ∀ x ∈ tsupport ψ, x ∈ closure U → x ∈ U ∨ l =ᶠ[𝓝 x] 0) :
    IntegrableOn (fun x => (p x * (ψ x * l x)) ^ 2 * F x) U ∧
      153 / 50 * ∫ x in U, (p x * (ψ x * l x)) ^ 2 * F x ≤
        ∫ x in U, (deriv ψ x * l x + ψ x * deriv l x) ^ 2 * F x := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_indicator hU hψ hψc hl h
  obtain ⟨h5, h6⟩ := hB φ h1 h2 h3
  have h7 : EqOn (fun x => (p x * φ x) ^ 2 * F x) (fun x => (p x * (ψ x * l x)) ^ 2 * F x) U :=
    fun x hx => by simp only [(h4 x hx).1]
  refine ⟨h5.congr_fun h7 hU.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hU.measurableSet h7]
  exact h6.trans_eq (setIntegral_congr_fun hU.measurableSet fun x hx => by simp only [(h4 x hx).2])

/-- Products with a bounded function. -/
private theorem integrableOn_mul (hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ M)
    (hFm : AEStronglyMeasurable F (volume.restrict U)) {k : ℝ → ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) : IntegrableOn (fun x => k x * F x) U := by
  refine ((hk.integrable_of_hasCompactSupport hkc).norm.mul_const M).integrableOn.mono'
    (hk.aestronglyMeasurable.mul hFm) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hF0 x)]
  exact mul_le_mul_of_nonneg_left (hFM x) (norm_nonneg _)

/-- The part of the derivative that comes from the function with which the end is cut off. -/
private theorem sq_deriv_le {C : ℝ} (hr : 0 < r) {x a b d t w : ℝ} (hx : x ≠ 0)
    (hb : b ∈ Icc 0 1) (hd : |x| * |d| ≤ 2 * b + C * |x|) (hw : a ≠ 0 → |x| < r → 9 ≤ w * |x|) :
    (t * b + a * d) ^ 2 ≤ 16 / 81 * (w * (a * b)) ^ 2 +
      ((16 / r ^ 2 + 4 * C ^ 2) * a ^ 2 + 2 * t ^ 2) := by
  have hx0 : 0 < |x| := abs_pos.2 hx
  have h1 : d ^ 2 ≤ 8 * b ^ 2 / |x| ^ 2 + 2 * C ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity), ← sq_abs d]
    have h2 := pow_le_pow_left₀ (by positivity) hd 2
    nlinarith [sq_nonneg (2 * b - C * |x|)]
  have h2 : (t * b + a * d) ^ 2 ≤ 2 * t ^ 2 + 2 * a ^ 2 * d ^ 2 := by
    have h3 : (t * b) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ hb.1 hb.2)
    nlinarith [sq_nonneg (t * b - a * d)]
  have h3 : a ^ 2 * (8 * b ^ 2 / |x| ^ 2) ≤ 8 / 81 * (w * (a * b)) ^ 2 + 8 / r ^ 2 * a ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases lt_or_ge |x| r with hxr | hxr
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h4 := pow_le_pow_left₀ (by norm_num) (hw ha hxr) 2
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (a * b))]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ (by norm_num)
        (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hb.1 hb.2)) (by positivity)
          (pow_le_pow_left₀ hr.le hxr 2)) (sq_nonneg a)
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have h5 : (16 / r ^ 2 + 4 * C ^ 2) * a ^ 2 = 2 * (8 / r ^ 2 * a ^ 2) + 4 * C ^ 2 * a ^ 2 := by
    ring
  rw [h5]
  linarith

/-- A bounded solution is square integrable up to the end of the ray. -/
private theorem integrableOn_end (hU : IsOpen U) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ M) (hFm : AEStronglyMeasurable F (volume.restrict U))
    (hpm : Measurable p) (hB : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ tsupport ψ → IntegrableOn (fun x => (p x * φ x) ^ 2 * F x) U ∧
        153 / 50 * ∫ x in U, (p x * φ x) ^ 2 * F x ≤ ∫ x in U, deriv φ x ^ 2 * F x)
    (h0 : ∀ x ∈ tsupport ψ, x ∈ closure U → x ∈ U ∨ x = 0) (hU0 : (0 : ℝ) ∉ U) (hr : 0 < r)
    (hp : ∀ x ∈ U, x ∈ tsupport ψ → |x| < r → 9 ≤ p x * |x|) :
    IntegrableOn (fun x => (p x * ψ x) ^ 2 * F x) U := by
  obtain ⟨C, hC0, hC⟩ := exists_slow_end_cutoff
  have hk : IntegrableOn (fun x => ((16 / r ^ 2 + 4 * C ^ 2) * ψ x ^ 2 + 2 * deriv ψ x ^ 2) * F x)
      U := by
    refine integrableOn_mul hF0 hFM hFm ((continuous_const.mul (hψ.continuous.pow 2)).add
      (continuous_const.mul ((hψ.continuous_deriv (by simp)).pow 2))) (hψc.mono' fun x hx => ?_)
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h,
      Function.notMem_support.1 fun h' => h (support_deriv_subset h')])
  have h1 (n : ℕ) : ∃ l : ℝ → ℝ, Continuous l ∧ (∀ x, 2 / (n + 1 : ℝ) ≤ |x| → 1 / 2 ≤ l x) ∧
      IntegrableOn (fun x => (p x * (ψ x * l x)) ^ 2 * F x) U ∧
        ∫ x in U, (p x * (ψ x * l x)) ^ 2 * F x ≤
          ∫ x in U, ((16 / r ^ 2 + 4 * C ^ 2) * ψ x ^ 2 + 2 * deriv ψ x ^ 2) * F x := by
    obtain ⟨l, hl, h2, h3, h4, h5⟩ := hC (1 / (n + 1)) (by positivity)
      ((div_le_one (by positivity)).2 (by simp))
    obtain ⟨h6, h7⟩ := cut_le hU hψ hψc hB hl fun x hx hx' =>
      (h0 x hx hx').imp id (by rintro rfl; exact h2)
    refine ⟨l, hl.continuous, fun x hx => h4 x ?_, h6, ?_⟩
    · rwa [mul_one_div]
    · have h8 := integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg
        (deriv ψ x * l x + ψ x * deriv l x)) (hF0 x)) ((h6.const_mul (16 / 81)).add hk)
        (ae_restrict_of_forall_mem hU.measurableSet fun x hx => (mul_le_mul_of_nonneg_right
          (sq_deriv_le hr (fun h => hU0 (h ▸ hx)) (h3 x) (h5 x) fun h => hp x hx
            (subset_tsupport ψ h)) (hF0 x)).trans_eq (by
              simp only [Pi.add_apply]
              ring))
      rw [integral_add' (h6.const_mul _) hk, integral_const_mul] at h8
      have h9 : 0 ≤ ∫ x in U, (p x * (ψ x * l x)) ^ 2 * F x :=
        integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hF0 x)
      linarith
  choose l hl h2 h3 h4 using h1
  have h5 : AECover (volume.restrict U) atTop fun n : ℕ => {x : ℝ | 2 / (n + 1 : ℝ) ≤ |x|} := by
    refine ⟨ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_, fun n =>
      (isClosed_le continuous_const continuous_abs).measurableSet⟩
    have h6 : Tendsto (fun n : ℕ => 2 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat 2).comp (tendsto_add_atTop_nat 1)).congr
        fun n => by simp
    exact (h6.eventually_le_const (abs_pos.2 fun h => hU0 (h ▸ hx)))
  have h6 (n : ℕ) (x : ℝ) (hx : x ∈ {x : ℝ | 2 / (n + 1 : ℝ) ≤ |x|}) :
      (p x * ψ x) ^ 2 * F x ≤ 4 * ((p x * (ψ x * l n x)) ^ 2 * F x) := by
    have h7 := h2 n x hx
    have h8 : (p x * ψ x) ^ 2 ≤ 4 * (p x * (ψ x * l n x)) ^ 2 := by
      have h9 : 1 ≤ 4 * l n x ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg (p x * ψ x))]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h8 (hF0 x)
  have h7 (n : ℕ) : IntegrableOn (fun x => (p x * ψ x) ^ 2 * F x) {x : ℝ | 2 / (n + 1 : ℝ) ≤ |x|}
      (volume.restrict U) := by
    refine ((h3 n).const_mul 4).integrableOn.mono' ((((hpm.mul hψ.continuous.measurable).pow_const
      2).aestronglyMeasurable.mul hFm).restrict) (ae_restrict_of_forall_mem (h5.measurableSet n)
        fun x hx => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hF0 x))]
    exact h6 n x hx
  refine h5.integrable_of_integral_bounded_of_nonneg_ae
    (4 * ∫ x in U, ((16 / r ^ 2 + 4 * C ^ 2) * ψ x ^ 2 + 2 * deriv ψ x ^ 2) * F x) (fun n => ?_)
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hF0 x)) (Eventually.of_forall fun n => ?_)
  · exact h7 n
  · refine (setIntegral_mono_on (h7 n) ((h3 n).const_mul 4).integrableOn (h5.measurableSet n)
      (h6 n)).trans ?_
    refine (setIntegral_le_integral ((h3 n).const_mul 4) (ae_of_all _ fun x => ?_)).trans ?_
    · exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hF0 x))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h4 n) (by norm_num)

/-- The part of the derivative that comes from a function that is one far from the end. -/
private theorem sq_deriv_le' {C : ℝ} (hr : 0 < r) {x a b d t w : ℝ} (hx : x ≠ 0)
    (hb : b ∈ Icc 0 1) (hd : |x| * |d| ≤ C) (hw : a ≠ 0 → |x| < r → 9 ≤ w * |x|) :
    (t * b + a * d) ^ 2 ≤ C ^ 2 * (w * a) ^ 2 + (2 * C ^ 2 / r ^ 2 * a ^ 2 + 2 * t ^ 2) := by
  have hx0 : 0 < |x| := abs_pos.2 hx
  have h1 : d ^ 2 ≤ C ^ 2 / |x| ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← sq_abs d, ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) hd 2
  have h2 : (t * b + a * d) ^ 2 ≤ 2 * t ^ 2 + 2 * a ^ 2 * d ^ 2 := by
    have h3 : (t * b) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ hb.1 hb.2)
    nlinarith [sq_nonneg (t * b - a * d)]
  have h3 : 2 * a ^ 2 * (C ^ 2 / |x| ^ 2) ≤ C ^ 2 * (w * a) ^ 2 + 2 * C ^ 2 / r ^ 2 * a ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases lt_or_ge |x| r with hxr | hxr
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h4 := pow_le_pow_left₀ (by norm_num) (hw ha hxr) 2
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (a * C))]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg C) (by positivity)
        (pow_le_pow_left₀ hr.le hxr 2)) (by positivity : 0 ≤ 2 * a ^ 2)
      exact h4.trans_eq (by ring)
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * a ^ 2)
  linarith

/-- The inequality up to the end of the ray. -/
private theorem end_le (hU : IsOpen U) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ M) (hFm : AEStronglyMeasurable F (volume.restrict U))
    (hpm : Measurable p) (hB : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ tsupport ψ → IntegrableOn (fun x => (p x * φ x) ^ 2 * F x) U ∧
        153 / 50 * ∫ x in U, (p x * φ x) ^ 2 * F x ≤ ∫ x in U, deriv φ x ^ 2 * F x)
    (h0 : ∀ x ∈ tsupport ψ, x ∈ closure U → x ∈ U ∨ x = 0) (hU0 : (0 : ℝ) ∉ U) (hr : 0 < r)
    (hp : ∀ x ∈ U, x ∈ tsupport ψ → |x| < r → 9 ≤ p x * |x|) :
    153 / 50 * ∫ x in U, (p x * ψ x) ^ 2 * F x ≤ ∫ x in U, deriv ψ x ^ 2 * F x := by
  have h1 := integrableOn_end hU hψ hψc hF0 hFM hFm hpm hB h0 hU0 hr hp
  obtain ⟨C, hC0, hC⟩ := exists_end_cutoff
  choose l hl h2 h3 h4 h5 h6 using fun n : ℕ => hC (1 / (n + 1)) (by positivity)
  have h7 (n : ℕ) := cut_le hU hψ hψc hB (hl n) fun x hx hx' => (h0 x hx hx').imp id (by
    rintro rfl; exact h2 n)
  have hn {x : ℝ} (hx : x ∈ U) : ∀ᶠ n in atTop, l n x = 1 ∧ deriv (l n) x = 0 := by
    have h8 : Tendsto (fun n : ℕ => 2 * (1 / (n + 1 : ℝ))) atTop (𝓝 (2 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
    rw [mul_zero] at h8
    exact (h8.eventually_lt_const (abs_pos.2 fun h => hU0 (h ▸ hx))).mono fun n h =>
      ⟨h4 n x h.le, h5 n x h⟩
  have hl' (n : ℕ) (x : ℝ) : |x| * |deriv (l n) x| ≤ 2 * C := by
    rcases le_or_gt |x| (2 * (1 / (n + 1))) with hx | hx
    · have h8 := mul_le_mul_of_nonneg_right hx (abs_nonneg (deriv (l n) x))
      linarith [h6 n x]
    · rw [h5 n x hx, abs_zero, mul_zero]
      positivity
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hk : IntegrableOn (fun x => (2 * (2 * C) ^ 2 / r ^ 2 * ψ x ^ 2 + 2 * deriv ψ x ^ 2) * F x)
      U := by
    refine integrableOn_mul hF0 hFM hFm ((continuous_const.mul (hψ.continuous.pow 2)).add
      (continuous_const.mul (hψ'.pow 2))) (hψc.mono' fun x hx => ?_)
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h,
      Function.notMem_support.1 fun h' => h (support_deriv_subset h')])
  refine le_of_tendsto_of_tendsto' (Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence _
    (fun n => (h7 n).1.aestronglyMeasurable) h1 (fun n => ae_of_all _ fun x => ?_)
      (ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_)))
    (tendsto_integral_of_dominated_convergence (fun x => (2 * C) ^ 2 * ((p x * ψ x) ^ 2 * F x) +
      (2 * (2 * C) ^ 2 / r ^ 2 * ψ x ^ 2 + 2 * deriv ψ x ^ 2) * F x) (fun n => ?_)
      ((h1.const_mul _).add hk) (fun n => ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_)
      (ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_)) fun n => (h7 n).2
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hF0 x)), ← mul_assoc (p x),
      mul_pow _ (l n x)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (h3 n x).1 (h3 n x).2)) (hF0 x)
  · exact tendsto_const_nhds.congr' ((hn hx).mono fun n h => by simp [h.1])
  · exact ((((hψ'.mul (hl n).continuous).add (hψ.continuous.mul ((hl n).continuous_deriv
      (by simp)))).pow 2).aestronglyMeasurable.mul hFm)
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hF0 x)), ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (sq_deriv_le' hr (fun h => hU0 (h ▸ hx)) (h3 n x) (hl' n x)
      fun h => hp x hx (subset_tsupport ψ h)) (hF0 x)
  · exact tendsto_const_nhds.congr' ((hn hx).mono fun n h => by simp [h.1, h.2])

end End

/-- Near a zero the length is small, compared with the distance. -/
private theorem exists_nine_le {m : ℂ} {c : ℝ → ℝ} {A : Set ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hc : ContDiff ℝ ∞ c) (h0 : c 0 = 0)
    (hA : ∀ x ∈ A, 0 < c x ∧ κ * c x ≤ ‖m‖ ∧ 10 * |deriv c x| ≤ ‖m‖) :
    ∃ r > 0, ∀ x ∈ A, |x| < r → 9 ≤ ‖m‖ / c x * |x| := by
  by_cases h : (0 : ℝ) ∈ closure A
  · have h1 : 10 * |deriv c 0| ≤ ‖m‖ := closure_minimal (fun x hx => (hA x hx).2.2)
      (isClosed_le (continuous_const.mul (hc.continuous_deriv (by simp)).abs) continuous_const) h
    have h2 : 0 < ‖m‖ := by
      obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨0, h⟩
      exact (mul_pos hκ (hA x hx).1).trans_le (hA x hx).2.1
    have h3 := (hasDerivAt_iff_isLittleO.1 (hc.differentiable (by simp) 0).hasDerivAt).def
      (by positivity : 0 < ‖m‖ / 90)
    obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨r, hr, fun x hx hxr => ?_⟩
    have h5 := h4 (y := x) (by simpa using hxr)
    simp only [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h5
    have h6 := (abs_le.1 h5).2
    have h7 := (le_abs_self (x * deriv c 0)).trans_eq (abs_mul _ _)
    have h8 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
    rw [div_mul_eq_mul_div, le_div_iff₀ (hA x hx).1]
    linarith
  · obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl 0 h
    exact ⟨r, hr, fun x hx hxr => (h1 (by simpa using hxr) (subset_closure hx)).elim⟩

/-- **Bounded solutions along a ray** that ends at a zero of the field are small near the zero. -/
theorem integral_ray_le {m : ℂ} {c β ψ : ℝ → ℝ} {U : Set ℝ} {κ : ℝ} {h : ℝ × ℝ → ℂ} (hκ : 0 < κ)
    (hU : IsOpen U) (hc : ContDiff ℝ ∞ c) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hcU : ∀ x ∈ tsupport ψ,
      (x ∈ U → 0 < c x ∧ κ * c x ≤ ‖m‖ ∧ 10 * |deriv c x| ≤ ‖m‖) ∧
        (x ∈ closure U → x ∈ U ∨ x = 0 ∧ c 0 = 0))
    (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ t, 10 * |deriv β t| ≤ κ * β t)
    (hβi : Integrable fun t => β t ^ 2) (hh : ContDiffOn ℝ ∞ h (univ ×ˢ U))
    (hM : ∃ M, ∀ p, ‖h p‖ ≤ M)
    (h1 : ∀ t, ∀ x ∈ U, fderiv ℝ h (t, x) (0, 1) = I * fderiv ℝ h (t, x) (1, 0) +
      2 * I * m / c x * conj (h (t, x)) - (deriv c x / c x * (h (t, x)).re : ℝ)) :
    3 * κ ^ 2 * ∫ x in U, ∫ t, (ψ x * β t * ‖h (t, x)‖) ^ 2 ≤
      ∫ x in U, ∫ t, (deriv ψ x * β t * ‖h (t, x)‖) ^ 2 := by
  obtain ⟨M, hM⟩ := hM
  have hβ0 (t : ℝ) : 0 ≤ β t := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (hβ' t)) hκ
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = ∫ t, (β t * ‖h (t, x)‖) ^ 2 := ⟨_, fun x => rfl⟩
  have hF0 (x : ℝ) : 0 ≤ F x := by
    rw [hF]
    exact integral_nonneg fun t => sq_nonneg _
  have h2 (t x : ℝ) : (β t * ‖h (t, x)‖) ^ 2 ≤ M ^ 2 * β t ^ 2 := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2) (sq_nonneg _)
  have hFM (x : ℝ) : F x ≤ ∫ t, M ^ 2 * β t ^ 2 := by
    rw [hF]
    exact integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _) (hβi.const_mul _)
      (ae_of_all _ fun t => h2 t x)
  have hFm : AEStronglyMeasurable F (volume.restrict U) := by
    have h3 : ContinuousOn (fun x => ∫ t, (β t * ‖h (t, x)‖) ^ 2) U := by
      refine continuousOn_of_dominated (bound := fun t => M ^ 2 * β t ^ 2) (fun x hx => ?_)
        (fun x _ => ae_of_all _ fun t => ?_) (hβi.const_mul _) (ae_of_all _ fun t => ?_)
      · exact ((hβ.continuous.mul (hh.continuousOn.comp_continuous (continuous_id.prodMk
          continuous_const) fun t => ⟨mem_univ _, hx⟩).norm).pow 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h2 t x
      · exact (continuousOn_const.mul (hh.continuousOn.comp (continuous_const.prodMk
          continuous_id).continuousOn fun x hx => ⟨mem_univ _, hx⟩).norm).pow 2
    exact (h3.congr fun x _ => hF x).aestronglyMeasurable hU.measurableSet
  simp only [mul_assoc, mul_pow (ψ _), mul_pow (deriv ψ _), integral_const_mul, ← hF]
  have hB (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφU : tsupport φ ⊆ U ∩ tsupport ψ) :
      IntegrableOn (fun x => (‖m‖ / c x * φ x) ^ 2 * F x) U ∧
        153 / 50 * ∫ x in U, (‖m‖ / c x * φ x) ^ 2 * F x ≤ ∫ x in U, deriv φ x ^ 2 * F x := by
    have h3 := weighted_le hU hc hφ hφc (hφU.trans inter_subset_left)
      (fun x hx => (hcU x (hφU hx).2).1 (hφU hx).1) hβ hβ' hβ0 hβi hh hM h1
    simp only [← hF] at h3
    exact ⟨integrableOn_mul hF0 hFM hFm (h3.1.pow 2) (hφc.mono fun x hx h => hx (by simp [h])),
      h3.2⟩
  have h3 : IntegrableOn (fun x => (‖m‖ / c x * ψ x) ^ 2 * F x) U ∧
      153 / 50 * ∫ x in U, (‖m‖ / c x * ψ x) ^ 2 * F x ≤ ∫ x in U, deriv ψ x ^ 2 * F x := by
    by_cases h0 : ∀ x ∈ tsupport ψ, x ∈ closure U → x ∈ U
    · simpa using cut_le hU hψ hψc hB contDiff_const (l := fun _ => 1) fun x hx hx' =>
        .inl (h0 x hx hx')
    · push Not at h0
      obtain ⟨x, hx, hx', hxU⟩ := h0
      obtain ⟨rfl, h0⟩ := ((hcU x hx).2 hx').resolve_left hxU
      obtain ⟨r, hr, h4⟩ := exists_nine_le (A := U ∩ tsupport ψ) hκ hc h0 fun x hx =>
        (hcU x hx.2).1 hx.1
      have h5 (x : ℝ) (hx : x ∈ tsupport ψ) (hx' : x ∈ closure U) : x ∈ U ∨ x = 0 :=
        ((hcU x hx).2 hx').imp id And.left
      have h6 : Measurable fun x => ‖m‖ / c x := hc.continuous.measurable.const_div _
      exact ⟨integrableOn_end hU hψ hψc hF0 hFM hFm h6 hB h5 hxU hr fun x hx hx' => h4 x ⟨hx, hx'⟩,
        end_le hU hψ hψc hF0 hFM hFm h6 hB h5 hxU hr fun x hx hx' => h4 x ⟨hx, hx'⟩⟩
  have h4 : ∫ x in U, κ ^ 2 * (ψ x ^ 2 * F x) ≤ ∫ x in U, (‖m‖ / c x * ψ x) ^ 2 * F x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg κ)
      (mul_nonneg (sq_nonneg _) (hF0 x))) h3.1 (ae_restrict_of_forall_mem hU.measurableSet
        fun x hx => ?_)
    beta_reduce
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (hF0 x)
    by_cases hx' : x ∈ tsupport ψ
    · obtain ⟨h4, h5, -⟩ := (hcU x hx').1 hx
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ.le ((le_div_iff₀ h4).2 h5) 2)
        (sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx']
  have h5 : 0 ≤ ∫ x in U, (‖m‖ / c x * ψ x) ^ 2 * F x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hF0 x)
  rw [integral_const_mul] at h4
  linarith [h3.2]

end SeibergWitten.VortexEnd
