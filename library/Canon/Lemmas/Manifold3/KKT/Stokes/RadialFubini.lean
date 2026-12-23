/-
Integrals against the radial derivative of a cutoff.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.Blocks
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrals against the radial derivative of a cutoff

A density that follows the dilations of the offsets like a form of top degree, times the radial
derivative of a cutoff, has an integral that does not depend on the cutoff: along each ray the
radial derivative integrates to one.

## Main definitions

* `Manifold3.KKT.BlockMap.movedPart`: the radial vector of the dilations.
* `Manifold3.KKT.BlockMap.bumpProduct`: a cutoff given by homogeneous linear maps.

## Main results

* `Manifold3.KKT.BlockMap.integral_mul_radial_eq`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi.PointClusters
open scoped Topology ENNReal

noncomputable section

namespace Manifold3.KKT

/-- A factor of total integral one on almost every ray can be inserted. -/
theorem integral_eq_integral_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {A : X → ℝ} (hA : Integrable A μ) {F : ℝ → X → ℝ}
    (hF : Measurable (Function.uncurry F)) (K : ℝ)
    (hK : ∀ q, IntegrableOn (fun r => F r q) (Ioi 0) ∧ ∫ r in Ioi (0 : ℝ), |F r q| ≤ K)
    (h1 : ∀ᵐ q ∂μ, ∫ r in Ioi (0 : ℝ), F r q = 1) :
    ∫ q, A q ∂μ = ∫ r in Ioi (0 : ℝ), ∫ q, A q * F r q ∂μ := by
  have hm : AEStronglyMeasurable (Function.uncurry fun r q => A q * F r q)
      ((volume.restrict (Ioi 0)).prod μ) :=
    hA.1.comp_snd.mul hF.aestronglyMeasurable
  have hi : Integrable (Function.uncurry fun r q => A q * F r q)
      ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff' hm).2 ⟨Eventually.of_forall fun q => (hK q).1.const_mul (A q), ?_⟩
    refine (hA.norm.mul_const K).mono'
      (hm.norm.prod_swap.integral_prod_right') (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, norm_mul, integral_const_mul, Real.norm_eq_abs, abs_abs]
    rw [abs_of_nonneg (integral_nonneg fun r => abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK q).2 (abs_nonneg _)
  rw [integral_integral_swap hi]
  refine integral_congr_ae (h1.mono fun q hq => ?_)
  simp only [integral_const_mul, hq, mul_one]

namespace BlockMap

variable {m : ℕ} {ι κ : Type*} {cl : Option (Fin m) → ι} (f : BlockMap cl)

/-- The part of the moved points: the derivative of the dilations. -/
def movedPart : (Fin m → E3) →L[ℝ] Fin m → E3 :=
  f.dilation 1 - f.dilation 0

theorem dilation_eq (s : ℝ) : f.dilation s = f.dilation 0 + s • f.movedPart := by
  refine ContinuousLinearMap.ext fun q => funext fun v => ?_
  simp only [dilation, movedPart, add_apply, smul_apply, sub_apply, ContinuousLinearMap.pi_apply,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem movedPart_dilation (s : ℝ) (q : Fin m → E3) :
    f.movedPart (f.dilation s q) = s • f.movedPart q := by
  funext v
  simp only [dilation, movedPart, sub_apply, ContinuousLinearMap.pi_apply, Pi.sub_apply,
    Pi.smul_apply]
  split_ifs with h <;> simp [h]

theorem hasDerivAt_dilation (q : Fin m → E3) (s : ℝ) :
    HasDerivAt (fun r => f.dilation r q) (f.movedPart q) s := by
  rw [show (fun r => f.dilation r q) = fun r => f.dilation 0 q + r • f.movedPart q from
    funext fun r => by rw [f.dilation_eq r]; rfl]
  simpa using ((hasDerivAt_id s).smul_const (f.movedPart q)).const_add (f.dilation 0 q)

/-- The product of bumps of homogeneous linear maps. -/
def bumpProduct (s : Finset κ) (ℓ : κ → (Fin m → E3) →L[ℝ] E3) (q : Fin m → E3) : ℝ :=
  ∏ k ∈ s, pairBump (ℓ k q)

variable {s : Finset κ} {ℓ : κ → (Fin m → E3) →L[ℝ] E3}

theorem contDiff_bumpProduct : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpProduct s ℓ) :=
  contDiff_prod fun k _ => contDiff_pairBump.comp (ℓ k).contDiff

/-- The derivative of a product of bumps along the dilations. -/
theorem hasDerivAt_bumpProduct_dilation (q : Fin m → E3) (r : ℝ) :
    HasDerivAt (fun u => bumpProduct s ℓ (f.dilation u q))
      (fderiv ℝ (bumpProduct s ℓ) (f.dilation r q) (f.movedPart q)) r :=
  ((contDiff_bumpProduct.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r
    (f.hasDerivAt_dilation q r)

variable (hℓ : ∀ k ∈ s, ∀ r q, ℓ k (f.dilation r q) = r • ℓ k q)
include hℓ

theorem movedPart_of_homogeneous {k : κ} (hk : k ∈ s) (q : Fin m → E3) :
    ℓ k (f.movedPart q) = ℓ k q := by
  rw [movedPart, sub_apply, map_sub, hℓ k hk, hℓ k hk]
  simp

/-- The derivative lives in windows of the ray. -/
theorem exists_abs_fderiv_bumpProduct_le : ∃ C, 0 ≤ C ∧ ∀ (q : Fin m → E3) (r : ℝ), 0 < r →
    |fderiv ℝ (bumpProduct s ℓ) (f.dilation r q) (f.movedPart q)| ≤
      ∑ k ∈ s, if 1 ≤ r * ‖ℓ k q‖ ∧ r * ‖ℓ k q‖ ≤ 2 then C / r else 0 := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_pairBump
  refine ⟨2 * C, by positivity, fun q r hr => ?_⟩
  have hd : HasFDerivAt (bumpProduct s ℓ) (∑ k ∈ s,
      (∏ k' ∈ s.erase k, pairBump (ℓ k' (f.dilation r q))) •
        (fderiv ℝ pairBump (ℓ k (f.dilation r q))).comp (ℓ k)) (f.dilation r q) :=
    HasFDerivAt.finsetProd fun k _ =>
      ((contDiff_pairBump.differentiable (by simp)) _).hasFDerivAt.comp (f.dilation r q)
        (ℓ k).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ => pairBump_nonneg _),
    f.movedPart_of_homogeneous hℓ hk]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (Finset.prod_le_one (fun _ _ => pairBump_nonneg _) fun _ _ => pairBump_le_one _)).trans ?_
  have hnorm : ‖ℓ k (f.dilation r q)‖ = r * ‖ℓ k q‖ := by
    rw [hℓ k hk, norm_smul, Real.norm_of_nonneg hr.le]
  split_ifs with h
  · rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ pairBump _).le_opNorm _).trans ?_
    rw [le_div_iff₀ hr, mul_assoc, mul_comm ‖ℓ k q‖, mul_comm (2 : ℝ)]
    exact mul_le_mul (hC _) h.2 (by positivity) hC0
  · rw [fderiv_pairBump_eq_zero]
    · simp
    · rw [hnorm]
      exact not_and_or.1 h |>.imp not_le.1 not_le.1

/-- Far out on a generic ray the product is one, at its origin it is zero. -/
theorem bumpProduct_dilation_of_large {q : Fin m → E3} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k ∈ s, 2 ≤ r * ‖ℓ k q‖) : bumpProduct s ℓ (f.dilation r q) = 1 :=
  Finset.prod_eq_one fun k hk => pairBump_of_ge (by
    rw [hℓ k hk, norm_smul, Real.norm_of_nonneg hr]
    exact h k hk)

/-- The radial derivative on one ray: its absolute integral is bounded and its integral is one. -/
theorem integral_ray (hs : s.Nonempty) : ∃ C : ℝ, ∀ q : Fin m → E3,
    IntegrableOn (fun r => fderiv ℝ (bumpProduct s ℓ) (f.dilation r q) (f.movedPart q)) (Ioi 0) ∧
    IntegrableOn (fun r => r⁻¹ * r⁻¹ *
      fderiv ℝ (bumpProduct s ℓ) (f.dilation r⁻¹ q) (f.movedPart q)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), |fderiv ℝ (bumpProduct s ℓ) (f.dilation r q) (f.movedPart q)|) ≤ C ∧
    (∫ r in Ioi (0 : ℝ), |r⁻¹ * r⁻¹ *
      fderiv ℝ (bumpProduct s ℓ) (f.dilation r⁻¹ q) (f.movedPart q)|) ≤ C ∧
    ((∀ k ∈ s, ℓ k q ≠ 0) →
      (∫ r in Ioi (0 : ℝ), fderiv ℝ (bumpProduct s ℓ) (f.dilation r q) (f.movedPart q)) = 1 ∧
      (∫ r in Ioi (0 : ℝ), r⁻¹ * r⁻¹ *
        fderiv ℝ (bumpProduct s ℓ) (f.dilation r⁻¹ q) (f.movedPart q)) = 1) := by
  classical
  obtain ⟨C, hC0, hC⟩ := f.exists_abs_fderiv_bumpProduct_le hℓ
  refine ⟨∑ _k ∈ s, C, fun q => ?_⟩
  set b : ℝ → ℝ := fun r => fderiv ℝ (bumpProduct s ℓ) (f.dilation r q) (f.movedPart q) with hb
  set b' : ℝ → ℝ := fun r => r⁻¹ * r⁻¹ * b r⁻¹ with hb'
  have hbc : Continuous b := ((contDiff_bumpProduct.continuous_fderiv (by simp)).comp
    (continuous_iff_continuousAt.2 fun r =>
      (f.hasDerivAt_dilation q r).continuousAt)).clm_apply continuous_const
  -- the two dominating functions
  set L : κ → ℝ := fun k => ‖ℓ k q‖
  set D : κ → ℝ → ℝ := fun k r => if 0 < L k then
    (Icc (L k)⁻¹ (2 * (L k)⁻¹)).indicator (fun _ => C * L k) r else 0 with hD
  set D' : κ → ℝ → ℝ := fun k r => if 0 < L k then
    (Icc (L k / 2) (L k)).indicator (fun _ => C * (2 / L k)) r else 0 with hD'
  have hDb : ∀ r, 0 < r → |b r| ≤ ∑ k ∈ s, D k r := fun r hr => by
    refine (hC q r hr).trans (Finset.sum_le_sum fun k _ => ?_)
    simp only [hD]
    split_ifs with h hL hL
    · have hmem : r ∈ Icc (L k)⁻¹ (2 * (L k)⁻¹) := by
        rw [mem_Icc, inv_le_iff_one_le_mul₀ hL, ← div_eq_mul_inv, le_div_iff₀ hL]
        exact h
      rw [indicator_of_mem hmem, div_le_iff₀ hr, mul_assoc, mul_comm (L k)]
      exact le_mul_of_one_le_right hC0 h.1
    · exfalso
      have h0 : L k = 0 := le_antisymm (not_lt.1 hL) (norm_nonneg _)
      simp only [L] at h0
      rw [h0, mul_zero] at h
      linarith [h.1]
    · exact indicator_nonneg (fun _ _ => by positivity) r
    · exact le_rfl
  have hDb' : ∀ r, 0 < r → |b' r| ≤ ∑ k ∈ s, D' k r := fun r hr => by
    simp only [hb']
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hC q r⁻¹ (inv_pos.2 hr)) (mul_self_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [hD']
    split_ifs with h hL hL
    · have h1 : r ≤ L k := by
        have := h.1
        rwa [inv_mul_eq_div, le_div_iff₀ hr, one_mul] at this
      have h2 : L k / 2 ≤ r := by
        have := h.2
        rw [inv_mul_eq_div, div_le_iff₀ hr] at this
        linarith
      rw [indicator_of_mem (show r ∈ Icc (L k / 2) (L k) from ⟨h2, h1⟩)]
      have e : r⁻¹ * r⁻¹ * (C / r⁻¹) = C * r⁻¹ := by field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      rw [inv_le_iff_one_le_mul₀ hr, div_mul_eq_mul_div, le_div_iff₀ hL]
      linarith
    · exfalso
      have h0 : L k = 0 := le_antisymm (not_lt.1 hL) (norm_nonneg _)
      simp only [L] at h0
      rw [h0, mul_zero] at h
      linarith [h.1]
    · rw [mul_zero]
      exact indicator_nonneg (fun _ _ => by positivity) r
    · rw [mul_zero]
  have hint : ∀ k, IntegrableOn (D k) (Ioi 0) ∧ IntegrableOn (D' k) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), D k r) ≤ C ∧ (∫ r in Ioi (0 : ℝ), D' k r) ≤ C := fun k => by
    simp only [hD, hD']
    by_cases hL : 0 < L k
    · simp only [if_pos hL]
      have hI : ∀ (u v c : ℝ), 0 ≤ c → u ≤ v →
          IntegrableOn ((Icc u v).indicator fun _ : ℝ => c) (Ioi 0) ∧
            (∫ r in Ioi (0 : ℝ), (Icc u v).indicator (fun _ : ℝ => c) r) ≤ (v - u) * c := by
        intro u v c hc huv
        have hi : Integrable ((Icc u v).indicator fun _ : ℝ => c) :=
          (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const
            (by simp [Real.volume_Icc]))
        refine ⟨hi.integrableOn, (setIntegral_le_integral hi
          (Eventually.of_forall fun r => indicator_nonneg (fun _ _ => hc) r)).trans_eq ?_⟩
        rw [integral_indicator_const c measurableSet_Icc, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      obtain ⟨i1, v1⟩ := hI (L k)⁻¹ (2 * (L k)⁻¹) (C * L k) (by positivity)
        (by linarith [inv_pos.2 hL])
      obtain ⟨i2, v2⟩ := hI (L k / 2) (L k) (C * (2 / L k)) (by positivity) (by linarith)
      refine ⟨i1, i2, v1.trans_eq ?_, v2.trans_eq ?_⟩
      · field_simp
        ring
      · field_simp
        ring
    · simp [if_neg hL, hC0]
  have hb'c : ContinuousOn b' (Ioi 0) :=
    ((continuousOn_inv₀.mono fun r hr => ne_of_gt hr).mul
      (continuousOn_inv₀.mono fun r hr => ne_of_gt hr)).mul
      (hbc.comp_continuousOn (continuousOn_inv₀.mono fun r hr => ne_of_gt hr))
  have hbi : IntegrableOn b (Ioi 0) := by
    refine Integrable.mono' (integrable_finsetSum s fun k _ => (hint k).1)
      hbc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hDb r hr
  have hb'i : IntegrableOn b' (Ioi 0) := by
    refine Integrable.mono' (integrable_finsetSum s fun k _ => (hint k).2.1)
      (hb'c.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hDb' r hr
  refine ⟨hbi, hb'i, ?_, ?_, fun hq => ⟨?_, ?_⟩⟩
  · refine (setIntegral_mono_on hbi.abs (integrable_finsetSum s fun k _ => (hint k).1)
      measurableSet_Ioi hDb).trans ?_
    rw [integral_finsetSum _ fun k _ => (hint k).1]
    exact Finset.sum_le_sum fun k _ => (hint k).2.2.1
  · refine (setIntegral_mono_on hb'i.abs (integrable_finsetSum s fun k _ => (hint k).2.1)
      measurableSet_Ioi hDb').trans ?_
    rw [integral_finsetSum _ fun k _ => (hint k).2.1]
    exact Finset.sum_le_sum fun k _ => (hint k).2.2.2
  all_goals obtain ⟨k₀, hk₀⟩ := hs
  all_goals have hevr : ∀ᶠ r in atTop, ∀ k ∈ s, 2 ≤ r * ‖ℓ k q‖ :=
      s.eventually_all.2 fun k hk =>
        (tendsto_id.atTop_mul_const (norm_pos_iff.2 (hq k hk))).eventually_ge_atTop 2
  · have hzero : bumpProduct s ℓ (f.dilation 0 q) = 0 := Finset.prod_eq_zero hk₀
      (pairBump_of_le (by simp [hℓ k₀ hk₀]))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun r => bumpProduct s ℓ (f.dilation r q))
      (fun r _ => f.hasDerivAt_bumpProduct_dilation q r) hbi (m := 1) ?_, hzero, sub_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hevr, eventually_ge_atTop 0] with r h1 h2
    exact (f.bumpProduct_dilation_of_large hℓ h2 h1).symm
  · -- the ray read backwards
    set c : ℝ → ℝ := fun r => if r ≤ 0 then -1 else -bumpProduct s ℓ (f.dilation r⁻¹ q) with hc
    have hnear : c =ᶠ[𝓝[≥] 0] fun _ => -1 := by
      obtain ⟨R, hR⟩ := hevr.exists_forall_of_atTop
      have hpos : (0 : ℝ) < (max R 1)⁻¹ := inv_pos.2 (lt_max_of_lt_right one_pos)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos), self_mem_nhdsWithin] with r hr hr0
      simp only [hc]
      split_ifs with h
      · rfl
      · have hr' : 0 < r := not_le.1 h
        rw [f.bumpProduct_dilation_of_large hℓ (inv_pos.2 hr').le (hR r⁻¹ ?_)]
        exact (le_max_left R 1).trans ((le_inv_comm₀ hr' (lt_max_of_lt_right one_pos)).1 hr.le)
    have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt c (b' r) r := fun r hr => by
      have h1 : HasDerivAt (fun r : ℝ => -bumpProduct s ℓ (f.dilation r⁻¹ q)) (b' r) r := by
        refine (((f.hasDerivAt_bumpProduct_dilation q r⁻¹).comp r
          (hasDerivAt_inv (ne_of_gt hr))).fun_neg).congr_deriv ?_
        simp only [hb', hb]
        field_simp
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr] with u hu
      simp [hc, not_le.2 (mem_Ioi.1 hu)]
    have hlim : Tendsto c atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => -bumpProduct s ℓ (f.dilation r⁻¹ q)) atTop (𝓝 0) := by
        have hcont : Continuous fun u => -bumpProduct s ℓ (f.dilation u q) :=
          (continuous_iff_continuousAt.2 fun u =>
            (f.hasDerivAt_bumpProduct_dilation q u).continuousAt).neg
        have hzero : -bumpProduct s ℓ (f.dilation 0 q) = 0 := by
          rw [show bumpProduct s ℓ (f.dilation 0 q) = 0 from Finset.prod_eq_zero hk₀
            (pairBump_of_le (by simp [hℓ k₀ hk₀])), neg_zero]
        rw [← hzero]
        exact (hcont.tendsto 0).comp tendsto_inv_atTop_zero
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      simp [hc, not_le.2 hr]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := c)
      (continuousWithinAt_const.congr_of_eventuallyEq hnear (by simp [hc])) hderiv hb'i hlim]
    simp [hc]

omit hℓ in
/-- Substitution of a dilation. -/
theorem integral_comp_dilation {r : ℝ} (hr : 0 < r) (G : (Fin m → E3) → ℝ) :
    ∫ q, G q = ∫ q, (f.dilation r).det * G (f.dilation r q) := by
  have hinv : ∀ q, f.dilation r⁻¹ (f.dilation r q) = q := fun q => by
    rw [f.dilation_dilation, inv_mul_cancel₀ hr.ne', f.dilation_one]
  have hinv' : ∀ q, f.dilation r (f.dilation r⁻¹ q) = q := fun q => by
    rw [f.dilation_dilation, mul_inv_cancel₀ hr.ne', f.dilation_one]
  have hdet : 0 ≤ (f.dilation r).det := by
    rw [show r = √r * √r from (Real.mul_self_sqrt hr.le).symm,
      show f.dilation (√r * √r) = (f.dilation √r).comp (f.dilation √r) from
        ContinuousLinearMap.ext fun q => (f.dilation_dilation _ _ q).symm]
    exact (mul_self_nonneg _).trans_eq (LinearMap.det_comp _ _).symm
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin m → E3))
    MeasurableSet.univ (f' := fun _ => f.dilation r)
    (fun q _ => (f.dilation r).hasFDerivWithinAt) (Function.LeftInverse.injective hinv).injOn G
  rw [image_univ, (Function.RightInverse.surjective hinv').range_eq, setIntegral_univ,
    setIntegral_univ] at h
  simp only [smul_eq_mul, abs_of_nonneg hdet] at h
  exact h

variable {s' : Finset κ} {ℓ' : κ → (Fin m → E3) →L[ℝ] E3}

/-- **The integral against a radial derivative does not depend on the cutoff.** -/
theorem integral_mul_radial_eq (hℓ' : ∀ k ∈ s', ∀ r q, ℓ' k (f.dilation r q) = r • ℓ' k q)
    (hs : s.Nonempty) (hs' : s'.Nonempty) (hne : ∀ᵐ q : Fin m → E3, ∀ k ∈ s, ℓ k q ≠ 0)
    (hne' : ∀ᵐ q : Fin m → E3, ∀ k ∈ s', ℓ' k q ≠ 0) {g : (Fin m → E3) → ℝ}
    (hg : ∀ r, 0 < r → ∀ q, (f.dilation r).det * g (f.dilation r q) = g q)
    (hi : Integrable fun q => g q * fderiv ℝ (bumpProduct s ℓ) q (f.movedPart q))
    (hi' : Integrable fun q => g q * fderiv ℝ (bumpProduct s' ℓ') q (f.movedPart q)) :
    ∫ q, g q * fderiv ℝ (bumpProduct s ℓ) q (f.movedPart q) =
      ∫ q, g q * fderiv ℝ (bumpProduct s' ℓ') q (f.movedPart q) := by
  set a : (Fin m → E3) → ℝ := fun q => g q * fderiv ℝ (bumpProduct s ℓ) q (f.movedPart q) with ha
  set a' : (Fin m → E3) → ℝ := fun q => g q * fderiv ℝ (bumpProduct s' ℓ') q (f.movedPart q)
    with ha'
  set b' : ℝ → (Fin m → E3) → ℝ := fun r q =>
    fderiv ℝ (bumpProduct s' ℓ') (f.dilation r q) (f.movedPart q) with hb'
  set b : ℝ → (Fin m → E3) → ℝ := fun r q =>
    r⁻¹ * r⁻¹ * fderiv ℝ (bumpProduct s ℓ) (f.dilation r⁻¹ q) (f.movedPart q) with hb
  obtain ⟨C', hC'⟩ := f.integral_ray hℓ' hs'
  obtain ⟨C, hC⟩ := f.integral_ray hℓ hs
  have hcD : Continuous fun z : ℝ × (Fin m → E3) => f.dilation z.1 z.2 := by
    rw [show (fun z : ℝ × (Fin m → E3) => f.dilation z.1 z.2) =
      fun z => f.dilation 0 z.2 + z.1 • f.movedPart z.2 from
      funext fun z => by rw [f.dilation_eq z.1]; rfl]
    fun_prop
  have hfd : ∀ (t : Finset κ) (l : κ → (Fin m → E3) →L[ℝ] E3),
      Measurable fun z : ℝ × (Fin m → E3) =>
        fderiv ℝ (bumpProduct t l) (f.dilation z.1 z.2) (f.movedPart z.2) := fun t l =>
    (((contDiff_bumpProduct.continuous_fderiv (by simp)).comp hcD).clm_apply
      (f.movedPart.continuous.comp continuous_snd)).measurable
  have hm : Measurable fun z : ℝ × (Fin m → E3) => z.1⁻¹ * z.1⁻¹ *
      fderiv ℝ (bumpProduct s ℓ) (f.dilation z.1⁻¹ z.2) (f.movedPart z.2) := by
    have h1 : Measurable fun z : ℝ × (Fin m → E3) => z.1⁻¹ := measurable_fst.inv
    have h2 : Measurable fun z : ℝ × (Fin m → E3) => (z.1⁻¹, z.2) := h1.prodMk measurable_snd
    have h3 := (hfd s ℓ).comp h2
    simp only [Function.comp_def] at h3
    exact (h1.mul h1).mul h3
  have hray : ∫ q, a q = ∫ r in Ioi (0 : ℝ), ∫ q, a q * b' r q :=
    integral_eq_integral_integral_mul hi (hfd s' ℓ') C'
      (fun q => ⟨(hC' q).1, (hC' q).2.2.1⟩) (hne'.mono fun q hq => ((hC' q).2.2.2.2 hq).1)
  have hray' : ∫ q, a' q = ∫ r in Ioi (0 : ℝ), ∫ q, a' q * b r q :=
    integral_eq_integral_integral_mul hi' hm C
      (fun q => ⟨(hC q).2.1, (hC q).2.2.2.1⟩) (hne.mono fun q hq => ((hC q).2.2.2.2 hq).2)
  rw [hray, hray']
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [f.integral_comp_dilation (inv_pos.2 hr) fun q => a q * b' r q]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [ha, ha', hb, hb', f.dilation_dilation, mul_inv_cancel₀ (ne_of_gt (mem_Ioi.1 hr)),
    f.dilation_one, movedPart_dilation, map_smul, smul_eq_mul]
  have := hg r⁻¹ (inv_pos.2 hr) q
  linear_combination (r⁻¹ * r⁻¹ * fderiv ℝ (bumpProduct s ℓ) (f.dilation r⁻¹ q) (f.movedPart q) *
    fderiv ℝ (bumpProduct s' ℓ') q (f.movedPart q)) * this

end BlockMap

end Manifold3.KKT

end
