/-
Solutions of the Seiberg-Witten equations in scaled coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionChange
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic
import Canon.Lemmas.SeibergWitten.VortexPosition.TestFunctions

/-!
# Vortex sections in scaled coordinates

In coordinates `p` with `q = a + T p`, where `T` multiplies both coordinates by complex numbers of
length `σ ≤ 1`, a vortex section for the perturbation `r` is one for `σ² r`.

## Main results

* `SeibergWitten.VortexPosition.isVortexSection_dilation`, `hasSmallTorsion_dilation`,
  `hasVortexTrace_dilation`: the equations.
* `SeibergWitten.VortexPosition.integral_norm_windingForm_dilation`: the mass of the zeros.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

variable {K K' r σ : ℝ} {U V : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  {J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {α β : ℂ} {a : ℂ × ℂ} {T : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ}

/-- Multiplication of the coordinates by complex numbers. -/
theorem exists_dilation (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ T : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ, ∀ x, T x = (α * x.1, β * x.2) :=
  ⟨(ContinuousLinearEquiv.smulLeft (Units.mk0 α hα)).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 β hβ)), fun _ => rfl⟩

theorem norm_dilation (hT : ∀ x, T x = (α * x.1, β * x.2)) (hα : ‖α‖ = σ) (hβ : ‖β‖ = σ)
    (x : ℂ × ℂ) : ‖T x‖ = σ * ‖x‖ := by
  rw [hT, Prod.norm_mk, norm_mul, norm_mul, hα, hβ, Prod.norm_def,
    mul_max_of_nonneg _ _ (hα ▸ norm_nonneg α)]

theorem fderiv_dilation (a : ℂ × ℂ) (T : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) :
    fderiv ℝ (fun p => a + T p) = fun _ => T.toContinuousLinearMap :=
  funext fun _ => (T.toContinuousLinearMap.hasFDerivAt.const_add a).fderiv

theorem connectionCurvature_dilation (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) {p : ℂ × ℂ}
    (hp : a + T p ∈ U) (x y : ℂ × ℂ) :
    connectionCurvature (fun p => (A (a + T p)).comp T.toContinuousLinearMap) p x y =
      connectionCurvature A (a + T p) (T x) (T y) := by
  have h := connectionCurvature_comp (ψ := fun p => a + T p) (p := p)
    ((hA.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    (contDiff_const.add T.contDiff).contDiffAt x y
  simpa only [fderiv_dilation, ContinuousLinearEquiv.coe_coe] using h

theorem covariantDeriv_dilation (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) {p : ℂ × ℂ}
    (hp : a + T p ∈ U) (x : ℂ × ℂ) :
    covariantDeriv (fun p => (A (a + T p)).comp T.toContinuousLinearMap) (fun p => w (a + T p)) p
      x = covariantDeriv A w (a + T p) (T x) := by
  have h := covariantDeriv_comp (A := A) (ψ := fun p => a + T p) (p := p)
    ((hw.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    ((contDiff_const.add T.contDiff).contDiffAt.differentiableAt one_ne_zero) x
  simpa only [fderiv_dilation, ContinuousLinearEquiv.coe_coe] using h

/-- Two-forms on complex lines. -/
theorem connectionCurvature_smul (q x : ℂ × ℂ) (c : ℂ) :
    connectionCurvature A q (c • x) (c • I • x) = ‖c‖ ^ 2 * connectionCurvature A q x (I • x) := by
  have h1 (y : ℂ × ℂ) : c • y = c.re • y + c.im • I • y := by
    rw [← coe_smul, ← coe_smul, smul_smul, ← add_smul, re_add_im]
  have h2 : I • I • x = -x := by rw [smul_smul, I_mul_I, neg_one_smul]
  rw [h1, h1, h2, ← normSq_eq_norm_sq, normSq_apply]
  simp only [connectionCurvature, map_add, map_smul, map_neg, smul_neg, add_apply, smul_apply,
    neg_apply, smul_eq_mul]
  ring

/-- The trace of a two-form on the lines `ℂ × 0` and `0 × ℂ` in scaled coordinates. -/
theorem trace_dilation (hT : ∀ x, T x = (α * x.1, β * x.2)) (hα : ‖α‖ = σ) (hβ : ‖β‖ = σ)
    (q : ℂ × ℂ) :
    connectionCurvature A q (T (1, 0)) (T (I, 0)) + connectionCurvature A q (T (0, 1)) (T (0, I)) =
      σ ^ 2 * (connectionCurvature A q (1, 0) (I, 0) + connectionCurvature A q (0, 1) (0, I)) := by
  have h1 := connectionCurvature_smul (A := A) q (1, 0) α
  have h2 := connectionCurvature_smul (A := A) q (0, 1) β
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h1 h2
  simp only [hT, mul_one, mul_zero, h1, h2, hα, hβ]
  ring

/-- Integrals in other coordinates. -/
theorem integral_dilation (g : ℂ × ℂ → ℝ) :
    ∫ q, g q = |T.toContinuousLinearMap.det| * ∫ p, g (a + T p) := by
  have h := integral_image_affine (a := a) (T := T) MeasurableSet.univ g
  have h1 : (fun p => a + T p) '' univ = univ :=
    image_univ_of_surjective fun q => ⟨T.symm (q - a), by simp⟩
  rwa [h1, setIntegral_univ, setIntegral_univ] at h

section Equations

variable (hK : 0 < K) (hσ : σ ∈ Ioc (0 : ℝ) 1) (hT : ∀ x, T x = (α * x.1, β * x.2)) (hα : ‖α‖ = σ)
  (hβ : ‖β‖ = σ) (hJ : ∀ p x, J p x = I • x) (hU : IsOpen U) (hV : MapsTo (fun p => a + T p) V U)

include hK hσ hT hα hβ hJ hU hV in
/-- **Vortex sections** in scaled coordinates. -/
theorem isVortexSection_dilation (h : IsVortexSection J K r U w A) :
    IsVortexSection J K (σ ^ 2 * r) V (fun p => w (a + T p))
      fun p => (A (a + T p)).comp T.toContinuousLinearMap := by
  have hc : ContDiff ℝ ∞ fun p => a + T p := contDiff_const.add T.contDiff
  have hn := norm_dilation hT hα hβ
  have hI (x : ℂ × ℂ) : T (I • x) = I • T x := by
    simp only [hT, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm _ I]
  have hr' : √(σ ^ 2 * r) = σ * √r := by rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.1.le]
  have hD {p : ℂ × ℂ} (hp : p ∈ V) (x : ℂ × ℂ) := covariantDeriv_dilation (A := A) hU
    h.contDiffOn (hV hp) x
  have hF {p : ℂ × ℂ} (hp : p ∈ V) (x y : ℂ × ℂ) := connectionCurvature_dilation hU
    h.contDiffOn_form (hV hp) x y
  have hσ2 : σ ^ 2 ≤ σ := by nlinarith [hσ.1, hσ.2]
  constructor
  · exact h.contDiffOn.comp hc.contDiffOn hV
  · exact (h.contDiffOn_form.comp hc.contDiffOn hV).clm_comp contDiffOn_const
  · exact fun p hp => h.norm_le _ (hV hp)
  · intro p hp x
    rw [hD hp, hr']
    exact (h.norm_covariantDeriv_le _ (hV hp) _).trans_eq (by rw [hn]; ring)
  · intro p hp x
    have h1 := h.norm_sub_le _ (hV hp) (T x)
    rw [hJ, hn] at h1
    rw [hD hp, hD hp, hJ, hI]
    refine h1.trans ?_
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg x) hσ.2
  · intro p hp x y
    rw [hF hp]
    exact (h.abs_curvature_le _ (hV hp) _ _).trans_eq (by rw [hn, hn]; ring)
  · intro p hp x
    have h1 := h.curvature_le _ (hV hp) (T x)
    rw [hJ, hn] at h1
    rw [hF hp, hJ, hI, hr']
    refine h1.trans ?_
    calc K * √r * (σ * ‖x‖) ^ 2 = K * (σ ^ 2 * √r) * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · intro p hp x y
    have h1 := h.abs_curvature_sub_le _ (hV hp) (T x) (T y)
    rw [hJ, hJ, hn, hn] at h1
    rw [hF hp, hF hp, hJ, hJ, hI, hI, hr']
    refine h1.trans ?_
    calc K * √r * (σ * ‖x‖) * (σ * ‖y‖) = K * (σ ^ 2 * √r) * ‖x‖ * ‖y‖ := by ring
      _ ≤ _ := by gcongr
  · intro p hp
    have h1 := mul_le_mul_of_nonneg_left (h.le_neg_curvature _ (hV hp)) (sq_nonneg σ)
    have h2 := trace_dilation (A := A) hT hα hβ (a + T p)
    have h3 : K * (K * (σ ^ 2 * √r)) ≤ K * (K * (σ * √r)) := by gcongr
    simp only [hJ, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h1 ⊢
    rw [hF hp, hF hp, hr', sub_sub, h2]
    linarith
  · intro p hp hw
    have h1 (x : ℂ × ℂ) (hx : x ∈ closedBall (a + T p) (K / √r)) :
        T.symm (x - a) ∈ closedBall p (K / √(σ ^ 2 * r)) := by
      have h2 := hn (T.symm (x - a) - p)
      rw [map_sub, T.apply_symm_apply, sub_sub] at h2
      rw [mem_closedBall_iff_norm] at hx ⊢
      rw [hr', mul_comm, ← div_div, le_div_iff₀ hσ.1, mul_comm, ← h2]
      exact hx
    have h2 (x : ℂ × ℂ) : a + T (T.symm (x - a)) = x := by simp
    obtain ⟨q, hq, h3⟩ := h.exists_norm_sq_lt (a + T p)
      (fun x hx => h2 x ▸ hV (hp (h1 x hx))) hw
    exact ⟨_, h1 q hq, by rwa [h2]⟩

omit hJ in
include hσ hT hα hβ in
/-- The derivatives of a function in scaled coordinates. -/
theorem abs_add_mul_dilation_le {f : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℂ × ℂ) {m : ℝ}
    (hm : 0 ≤ m) :
    σ ^ 2 * (|f (a + T p)| + (‖fderiv ℝ f (a + T p)‖ + ‖fderiv ℝ (fderiv ℝ f) (a + T p)‖) * m) ≤
      |f (a + T p)| + (‖fderiv ℝ (fun p => f (a + T p)) p‖ +
        ‖fderiv ℝ (fderiv ℝ fun p => f (a + T p)) p‖) * m := by
  have hσ0 := hσ.1
  have hn (x : ℂ × ℂ) : ‖T.symm x‖ = ‖x‖ / σ := by
    rw [eq_div_iff hσ0.ne', mul_comm, ← norm_dilation hT hα hβ, T.apply_symm_apply]
  have hc : ContDiff ℝ ∞ fun p => a + T p := contDiff_const.add T.contDiff
  have h1 (p : ℂ × ℂ) : fderiv ℝ (fun p => f (a + T p)) p =
      (fderiv ℝ f (a + T p)).comp (fderiv ℝ (fun p => a + T p) p) :=
    fderiv_comp p (hf.differentiable (by simp) _) (hc.differentiable (by simp) p)
  have h2 (x y : ℂ × ℂ) : fderiv ℝ (fderiv ℝ fun p => f (a + T p)) p x y =
      fderiv ℝ (fderiv ℝ f) (a + T p) (T x) (T y) := by
    rw [funext h1, fderiv_comp_fderiv_apply ((hf.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero _)
        (hc.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), fderiv_dilation]
    simp
  have h3 : σ * ‖fderiv ℝ f (a + T p)‖ ≤ ‖fderiv ℝ (fun p => f (a + T p)) p‖ := by
    rw [← le_div_iff₀' hσ0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h4 : fderiv ℝ (fun p => f (a + T p)) p (T.symm x) = fderiv ℝ f (a + T p) x := by
      rw [h1, fderiv_dilation]
      simp
    rw [← h4, div_mul_eq_mul_div, mul_div_assoc, ← hn]
    exact ContinuousLinearMap.le_opNorm _ _
  have h4 : σ ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (a + T p)‖ ≤
      ‖fderiv ℝ (fderiv ℝ fun p => f (a + T p)) p‖ := by
    rw [← le_div_iff₀' (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
    have h4 := h2 (T.symm x) (T.symm y)
    rw [T.apply_symm_apply, T.apply_symm_apply] at h4
    rw [← h4]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans_eq ?_
    rw [hn, hn]
    ring
  have h5 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ0.le hσ.2
  have h6 : σ ^ 2 * ‖fderiv ℝ f (a + T p)‖ ≤ σ * ‖fderiv ℝ f (a + T p)‖ := by
    gcongr
    exact pow_le_of_le_one hσ0.le hσ.2 two_ne_zero
  rw [mul_add, ← mul_assoc, mul_add]
  gcongr
  · exact mul_le_of_le_one_left (abs_nonneg _) h5
  · exact h6.trans h3

include hK hσ hT hα hβ hJ hU hV in
/-- **The part of type `(0, 2)`** in scaled coordinates. -/
theorem hasSmallTorsion_dilation (hKK : K ≤ K') (hr : 0 < r)
    (hw : IsVortexSection J K r U w A) (h : HasSmallTorsion J K r U w A) :
    HasSmallTorsion J K' (σ ^ 2 * r) V (fun p => w (a + T p))
      fun p => (A (a + T p)).comp T.toContinuousLinearMap := by
  have hn := norm_dilation hT hα hβ
  have hI (x : ℂ × ℂ) : T (I • x) = I • T x := by
    simp only [hT, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm _ I]
  have hr' : √(σ ^ 2 * r) = σ * √r := by rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.1.le]
  have hF {p : ℂ × ℂ} (hp : p ∈ V) (x y : ℂ × ℂ) := connectionCurvature_dilation hU
    hw.contDiffOn_form (hV hp) x y
  have hσ0 := hσ.1
  have hK' := hK.trans_le hKK
  have hσr : 0 < σ ^ 2 * r := by positivity
  have hrr : σ ^ 2 * r ≤ r := mul_le_of_le_one_left hr.le (pow_le_one₀ hσ.1.le hσ.2)
  have hKr : K / r ≤ K' / (σ ^ 2 * r) := by gcongr
  constructor
  · intro p hp
    linarith [h.le_one_sub _ (hV hp)]
  · intro p s hs hp hw
    have h1 (x : ℂ × ℂ) (hx : x ∈ closedBall (a + T p) (σ * s)) :
        T.symm (x - a) ∈ closedBall p s := by
      have h2 := hn (T.symm (x - a) - p)
      rw [map_sub, T.apply_symm_apply, sub_sub] at h2
      rw [mem_closedBall_iff_norm] at hx ⊢
      rwa [h2, mul_le_mul_iff_right₀ hσ.1] at hx
    have h2 (x : ℂ × ℂ) : a + T (T.symm (x - a)) = x := by simp
    obtain ⟨h3, h4⟩ := h.le_exp (a + T p) (σ * s) (by positivity)
      (fun x hx => h2 x ▸ hV (hp (h1 x hx))) fun x hx => h2 x ▸ hw _ (h1 x hx)
    have h5 : √r * (σ * s) = √(σ ^ 2 * r) * s := by rw [hr']; ring
    rw [h5] at h3 h4
    refine ⟨h3.trans (by gcongr), fun x y => ?_⟩
    rw [hF (hp (mem_closedBall_self hs))]
    refine (h4 _ _).trans ?_
    rw [hn, hn]
    have h6 : Real.exp (-(√(σ ^ 2 * r) * s / K)) ≤ Real.exp (-(√(σ ^ 2 * r) * s / K')) := by gcongr
    set m := Real.exp (-(√(σ ^ 2 * r) * s / K))
    calc K * (r * m + 1) * (σ * ‖x‖) * (σ * ‖y‖) = K * (σ ^ 2 * r * m + σ ^ 2) * ‖x‖ * ‖y‖ := by
          ring
      _ ≤ K' * (σ ^ 2 * r * Real.exp (-(√(σ ^ 2 * r) * s / K')) + 1) * ‖x‖ * ‖y‖ := by
          gcongr
          exact pow_le_one₀ hσ.1.le hσ.2
  · intro h' hh' hc hs x y
    set f := fun q => h' (T.symm (q - a)) with hf
    have h1 (p : ℂ × ℂ) : f (a + T p) = h' p := by simp [hf]
    have hfc : ContDiff ℝ ∞ f := hh'.comp (T.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    have h2 : IsCompact ((fun p => a + T p) '' tsupport h') :=
      hc.isCompact.image (continuous_const.add T.continuous)
    have h3 : tsupport f ⊆ (fun p => a + T p) '' tsupport h' :=
      closure_minimal (fun q hq => ⟨T.symm (q - a), subset_tsupport _ hq, by simp⟩) h2.isClosed
    let G q := f q * (connectionCurvature A q (J q (T x)) (J q (T y)) -
      connectionCurvature A q (T x) (T y))
    let M q := |f q| + (‖fderiv ℝ f q‖ + ‖fderiv ℝ (fderiv ℝ f) q‖) * (1 - ‖w q‖ ^ 2 + K / r)
    have h4 : |∫ q, G q| ≤ K * ‖T x‖ * ‖T y‖ * ∫ q, M q :=
      h.abs_integral_le f hfc (h2.of_isClosed_subset (isClosed_tsupport f) h3)
        (h3.trans (image_subset_iff.2 fun p hp => hV (hs hp))) (T x) (T y)
    have h5 : 0 < |T.toContinuousLinearMap.det| := abs_pos.2 (det_ne_zero_of_le_norm (K := σ⁻¹)
      fun x => by rw [ContinuousLinearEquiv.coe_coe, hn, inv_mul_cancel_left₀ hσ0.ne'])
    rw [integral_dilation (a := a) (T := T) G, integral_dilation (a := a) (T := T) M, abs_mul,
      abs_abs, mul_left_comm, mul_le_mul_iff_right₀ h5, hn, hn] at h4
    have h6 : ∫ p, h' p * (connectionCurvature (fun p => (A (a + T p)).comp
        T.toContinuousLinearMap) p (J p x) (J p y) - connectionCurvature (fun p =>
          (A (a + T p)).comp T.toContinuousLinearMap) p x y) = ∫ p, G (a + T p) := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [G]
      by_cases hp : p ∈ tsupport h'
      · rw [hF (hs hp), hF (hs hp), h1, hJ, hJ, hJ, hJ, hI, hI]
      · rw [h1, image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_mul]
    have h7 (p : ℂ × ℂ) (hp : p ∉ tsupport h') : M (a + T p) = 0 := by
      refine abs_add_mul_eq_zero (fun hp' => hp ?_) _
      obtain ⟨p', h8, h9⟩ := h3 hp'
      rwa [← T.injective (add_left_cancel h9)]
    have h8 (p : ℂ × ℂ) : 0 ≤ σ ^ 2 * M (a + T p) := by
      by_cases hp : p ∈ tsupport h'
      · have h8 := h.le_one_sub _ (hV (hs hp))
        positivity
      · rw [h7 p hp, mul_zero]
    rw [h6]
    calc _ ≤ K * ‖x‖ * ‖y‖ * ∫ p, σ ^ 2 * M (a + T p) := h4.trans_eq (by
          rw [integral_const_mul]
          ring)
      _ ≤ _ := by
          refine mul_le_mul (by gcongr) (integral_mono_of_nonneg (ae_of_all _ h8)
            (integrable_add_mul hh' hc ?_) (ae_of_all _ fun p => ?_)) (integral_nonneg h8)
              (by positivity)
          · exact (continuousOn_const.sub (((hw.contDiffOn.continuousOn.comp
              (continuous_const.add T.continuous).continuousOn hV).mono hs).norm.pow 2)).add
                continuousOn_const
          · dsimp only
            by_cases hp : p ∈ tsupport h'
            · have h9 := h.le_one_sub _ (hV (hs hp))
              refine (abs_add_mul_dilation_le hσ hT hα hβ hfc p h9).trans ?_
              rw [funext h1, h1]
              gcongr
            · rw [h7 p hp, mul_zero]
              exact (abs_add_mul_eq_zero hp _).ge

include hK hσ hT hα hβ hU hV in
/-- **The trace of the curvature** in scaled coordinates. -/
theorem hasVortexTrace_dilation (hL : ∀ p x, L p x = x) (hKK : K ≤ K') (hr : 0 < r)
    (hA : ContDiffOn ℝ ∞ A U) (h : HasVortexTrace L K r U w A) :
    HasVortexTrace L K' (σ ^ 2 * r) V (fun p => w (a + T p))
      fun p => (A (a + T p)).comp T.toContinuousLinearMap := by
  have hn := norm_dilation hT hα hβ
  have hr' : √(σ ^ 2 * r) = σ * √r := by rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.1.le]
  intro p hp
  obtain ⟨h1, h2⟩ := h _ (hV hp)
  simp only [hL] at h1 h2 ⊢
  refine ⟨fun x => ?_, fun q hq => ?_⟩
  · have h3 := (h1 x).1.trans (mul_le_mul_of_nonneg_right hKK (norm_nonneg x))
    exact ⟨h3, h3⟩
  · rw [connectionCurvature_dilation hU hA (hV hq), connectionCurvature_dilation hU hA (hV hq),
      trace_dilation hT hα hβ]
    have h3 (s m : ℝ) : σ ^ 2 * s + σ ^ 2 * r / 2 * m = σ ^ 2 * (s + r / 2 * m) := by ring
    rw [h3, abs_mul, abs_of_nonneg (sq_nonneg σ), hr']
    refine (mul_le_mul_of_nonneg_left (h2 _ (hV hq)) (sq_nonneg σ)).trans ?_
    rw [add_sub_add_left_eq_sub, ← map_sub, hn]
    have hσ0 := hσ.1
    have hK' := hK.trans_le hKK
    calc _ = K * (σ ^ 2 * √r + σ * (σ ^ 2 * r * ‖q - p‖)) := by ring
      _ ≤ K' * (σ * √r + 1 * (σ ^ 2 * r * ‖q - p‖)) := by
        gcongr
        · exact pow_le_of_le_one hσ0.le hσ.2 two_ne_zero
        · exact hσ.2
      _ = _ := by rw [one_mul]

include hσ hT hα hβ hU hV in
/-- **The mass of the zeros** in scaled coordinates. -/
theorem integral_norm_windingForm_dilation (hr : 0 < r) (hw : IsVortexSection J K r U w A)
    (hUb : Bornology.IsBounded U) (hVm : MeasurableSet V) :
    σ ^ 2 * ∫ p in V, ‖windingForm (fun p => w (a + T p))
      (fun p => (A (a + T p)).comp T.toContinuousLinearMap) p‖ ≤ ∫ q in U, ‖windingForm w A q‖ := by
  have hσ0 := hσ.1
  have hn := norm_dilation hT hα hβ
  -- the volume
  have h1 := abs_det_le_pow T.symm.toContinuousLinearMap (C := σ⁻¹) (by positivity) fun y => by
    rw [ContinuousLinearEquiv.coe_coe, ← div_eq_inv_mul, le_div_iff₀' hσ0, ← hn,
      T.apply_symm_apply]
  have h2 : T.symm.toContinuousLinearMap.det * T.toContinuousLinearMap.det = 1 :=
    LinearEquiv.det_symm_mul_det T.toLinearEquiv
  have h3 : σ ^ 4 ≤ |T.toContinuousLinearMap.det| := by
    simp only [Module.finrank_prod, finrank_real_complex] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 (abs_nonneg T.toContinuousLinearMap.det)
    rwa [← abs_mul, h2, abs_one, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
      one_mul] at h3
  have hi : IntegrableOn (fun q => ‖windingForm w A q‖) U :=
    IntegrableOn.of_bound hUb.measure_lt_top ((contDiffOn_windingForm hU hw.contDiffOn
      hw.contDiffOn_form).continuousOn.norm.aestronglyMeasurable hU.measurableSet) _
        (ae_restrict_of_forall_mem hU.measurableSet fun q hq => (norm_norm _).trans_le
          (hw.norm_windingForm_le hU hr hq))
  let g q := ‖(windingForm w A q).compContinuousLinearMap T.toContinuousLinearMap‖
  have hVU := image_subset_iff.2 hV
  have h4 : ∫ q in (fun p => a + T p) '' V, g q ≤ σ ^ 2 * ∫ q in U, ‖windingForm w A q‖ := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (ae_of_all _ fun q => norm_nonneg _)
      ((hi.mono_set hVU).const_mul (σ ^ 2)) (ae_of_all _ fun q => ?_)).trans
        (setIntegral_mono_set (hi.const_mul _) (.of_forall fun q => by positivity) hVU.eventuallyLE)
    refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Fintype.card_fin, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ hσ0.le fun x => (hn x).le) 2) (norm_nonneg _)
  have h5 : ∫ p in V, ‖windingForm (fun p => w (a + T p))
      (fun p => (A (a + T p)).comp T.toContinuousLinearMap) p‖ = ∫ p in V, g (a + T p) := by
    refine setIntegral_congr_fun hVm fun p hp => ?_
    have h6 := windingForm_comp hU hw.contDiffOn hw.contDiffOn_form
      (contDiff_const.add T.contDiff).contDiffAt (hV hp)
    simp only [fderiv_dilation] at h6
    exact congrArg norm h6
  have h6 : 0 ≤ ∫ p in V, g (a + T p) := integral_nonneg fun _ => norm_nonneg _
  rw [integral_image_affine hVm] at h4
  rw [h5, ← mul_le_mul_iff_right₀ (pow_pos hσ0 2), ← mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_right h3 h6).trans h4

end Equations

end SeibergWitten.VortexPosition
