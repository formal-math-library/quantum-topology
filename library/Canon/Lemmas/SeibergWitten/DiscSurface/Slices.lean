/-
Estimates for elliptic equations on the plane from estimates on the horizontal lines.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Estimates from the horizontal lines

An elliptic operator of order one on functions on the plane is nearly the sum of the derivative
across the horizontal lines and an operator along them. If the latter is symmetric and changes
slowly from line to line, then an estimate for it on each line gives one on the plane.

## Main results

* `SeibergWitten.DiscSurface.integral_eq_integral_lines`: integrals on the plane by lines.
* `SeibergWitten.DiscSurface.integral_norm_sq_le_of_slices`: the estimate.
-/

open Complex MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

/-- An integral over the plane is one over the horizontal lines. -/
theorem integral_eq_integral_lines {f : ℂ → ℝ} (hf : Integrable f) :
    ∫ z, f z = ∫ y : ℝ, ∫ x : ℝ, f (x + y * I) ∧
      Integrable fun y : ℝ => ∫ x : ℝ, f (x + y * I) := by
  have h1 := volume_preserving_equiv_real_prod.symm
  have h2 := (h1.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).2 hf
  have h3 (p : ℝ × ℝ) : measurableEquivRealProd.symm p = p.1 + p.2 * I := mk_eq_add_mul_I _ _
  rw [← h1.integral_comp measurableEquivRealProd.symm.measurableEmbedding]
  simp only [Function.comp_def, h3, Measure.volume_eq_prod] at h2 ⊢
  exact ⟨integral_prod_symm _ h2, h2.integral_prod_right⟩

/-- An estimate for integrals on the horizontal lines gives one on the plane. -/
theorem integral_le_mul_of_lines {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g) {k : ℝ}
    (h : ∀ y : ℝ, ∫ x : ℝ, f (x + y * I) ≤ k * ∫ x : ℝ, g (x + y * I)) :
    ∫ z, f z ≤ k * ∫ z, g z := by
  obtain ⟨hf1, hf2⟩ := integral_eq_integral_lines hf
  obtain ⟨hg1, hg2⟩ := integral_eq_integral_lines hg
  rw [hf1, hg1, ← integral_const_mul]
  exact integral_mono hf2 (hg2.const_mul k) h

/-- Integration by parts for the real inner product of smooth functions on the plane. -/
theorem integral_inner_fderiv {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (v : ℂ) :
    ∫ z, ⟪f z, fderiv ℝ g z v⟫ = -∫ z, ⟪fderiv ℝ f z v, g z⟫ := by
  have hf' := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hg' := (hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  refine integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ) ?_ ?_ ?_
    (fun z _ => hf.differentiable (by simp) z) fun z _ => hg.differentiable (by simp) z
  · exact (hf'.inner hg.continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply ℝ v).mono fun z hz h => hz (by simp [h]))
  · exact (hf.continuous.inner hg').integrable_of_hasCompactSupport
      (hfc.mono fun z hz h => hz (by simp [h]))
  · exact (hf.continuous.inner hg.continuous).integrable_of_hasCompactSupport
      (hfc.mono fun z hz h => hz (by simp [h]))

variable {U : Set ℂ} {S : ℂ → ℂ →L[ℝ] ℂ} {w : ℂ → ℂ}

/-- The value of a linear map with smooth coefficients at a test function is smooth. -/
theorem IsPlaneTest.contDiff_clm_apply (hw : IsPlaneTest U w) (hU : IsOpen U)
    (hS : ContDiffOn ℝ ∞ S U) : ContDiff ℝ ∞ fun z => S z (w z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport w
  · exact (hS.contDiffAt (hU.mem_nhds (hw.tsupport_subset hz))).clm_apply hw.contDiff.contDiffAt
  · refine contDiffAt_const (c := 0).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
    rw [hx, Pi.zero_apply, map_zero]

/-- The mixed term of a symmetric operator along the lines and the derivative across them. -/
theorem IsPlaneTest.two_mul_integral_inner (hw : IsPlaneTest U w) (hU : IsOpen U)
    (hS : ContDiffOn ℝ ∞ S U) (hSs : ∀ z ∈ U, ∀ a b : ℂ, ⟪S z a, b⟫ = ⟪a, S z b⟫) :
    2 * ∫ z, ⟪fderiv ℝ w z I, I * fderiv ℝ w z 1 + S z (w z)⟫ =
      -∫ z, ⟪w z, fderiv ℝ S z I (w z)⟫ := by
  have hI (a b : ℂ) : ⟪a, I * b⟫ = -⟪b, I * a⟫ := by
    simp only [Complex.inner, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
    ring
  have hc := hw.hasCompactSupport
  have hd (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ w z v :=
    (hw.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hS' := hw.contDiff_clm_apply hU hS
  have hint {f g : ℂ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) :
      Integrable fun z => ⟪f z, g z⟫ :=
    (hf.inner hg).integrable_of_hasCompactSupport (hfc.mono fun z hz h => hz (by simp [h]))
  -- the derivatives along and across the lines commute
  have h1 : ∫ z, ⟪fderiv ℝ w z I, I * fderiv ℝ w z 1⟫ = 0 := by
    have h2 (u v : ℂ) : ∫ z, ⟪w z, I * fderiv ℝ (fderiv ℝ w) z v u⟫ =
        -∫ z, ⟪fderiv ℝ w z v, I * fderiv ℝ w z u⟫ := by
      rw [← integral_inner_fderiv (hw.contDiff.of_le (by simp))
        ((contDiff_const.mul (hd u)).of_le (by simp)) hc]
      refine integral_congr_ae (.of_forall fun z => ?_)
      have h3 : DifferentiableAt ℝ (fderiv ℝ w) z :=
        (hw.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
      have h4 := ((h3.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).const_mul I).fderiv
      simp only [h4]
      simp
    have h3 : ∫ z, ⟪w z, I * fderiv ℝ (fderiv ℝ w) z I 1⟫ =
        ∫ z, ⟪w z, I * fderiv ℝ (fderiv ℝ w) z 1 I⟫ :=
      integral_congr_ae (.of_forall fun z => congrArg (fun x => ⟪w z, I * x⟫)
        (((hw.contDiff.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt
          (by simp)).eq I 1))
    rw [h2, h2] at h3
    simp only [hI (fderiv ℝ w _ 1), integral_neg] at h3
    linarith
  have h2 := integral_inner_fderiv (hw.contDiff.of_le (by simp)) (hS'.of_le (by simp)) hc I
  have h3 (z : ℂ) : ⟪w z, fderiv ℝ S z I (w z)⟫ =
      ⟪w z, fderiv ℝ (fun z => S z (w z)) z I⟫ - ⟪fderiv ℝ w z I, S z (w z)⟫ := by
    by_cases hz : z ∈ tsupport w
    · have hzU := hw.tsupport_subset hz
      have h4 := ((((hS.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
        ).clm_apply (hw.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
      rw [h4, real_inner_comm _ (fderiv ℝ w z I), hSs z hzU, ← inner_sub_right]
      simp
    · rw [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
      simp
  simp only [h3, inner_add_right]
  rw [integral_sub, integral_add, h1, h2]
  · ring
  · exact hint (hd I).continuous (hc.fderiv_apply ℝ I) (continuous_const.mul (hd 1).continuous)
  · exact hint (hd I).continuous (hc.fderiv_apply ℝ I) hS'.continuous
  · exact hint hw.contDiff.continuous hc
      ((hS'.continuous_fderiv (by simp)).clm_apply continuous_const)
  · exact hint (hd I).continuous (hc.fderiv_apply ℝ I) hS'.continuous

/-- **Estimates on the plane from those on the horizontal lines.** The operator along the lines is
the symmetric one `I * u' + S u`. The coefficient `N` of the derivative across the lines is near
`1` or near `-1`, and the derivative of `S` across the lines and the operator `R` are small. The
functions are measured with a weight `ρ`. -/
theorem integral_norm_sq_le_of_slices (hU : IsOpen U) {R : ℂ → ℂ →L[ℝ] ℂ} {N : ℂ → ℂ} {ρ : ℂ → ℝ}
    {τ c : ℝ} (hτ : |τ| = 1) (hc₀ : 0 ≤ c) (hS : ContDiffOn ℝ ∞ S U) (hR : ContinuousOn R U)
    (hN : ContinuousOn N U) (hρ : ContinuousOn ρ U)
    (hSs : ∀ z ∈ U, ∀ a b : ℂ, ⟪S z a, b⟫ = ⟪a, S z b⟫)
    (hNτ : ∀ z ∈ U, ‖N z - τ‖ ≤ 1 / 8)
    (h : ∀ (y : ℝ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ x ∈ tsupport u, (x + y * I : ℂ) ∈ U) →
        let E := ∫ x : ℝ, ‖I * deriv u x + S (x + y * I) (u x)‖ ^ 2
        ∫ x : ℝ, ρ (x + y * I) * ‖u x‖ ^ 2 ≤ c * E ∧
          ∫ x : ℝ, |⟪u x, fderiv ℝ S (x + y * I) I (u x)⟫| ≤ E / 4 ∧
            ∫ x : ℝ, ‖R (x + y * I) (u x)‖ ^ 2 ≤ E / 64) (hw : IsPlaneTest U w) :
    ∫ z, ρ z * ‖w z‖ ^ 2 ≤ 4 * c *
      ∫ z, ‖N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z) + R z (w z)‖ ^ 2 := by
  have hc := hw.hasCompactSupport
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
    (hw.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd0 {z : ℂ} (hz : z ∉ tsupport w) (v : ℂ) : fderiv ℝ w z v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hw0 {z : ℂ} (hz : z ∉ tsupport w) : w z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hint {f : ℂ → ℝ} (hf : ContinuousOn f U) (h0 : ∀ z ∉ tsupport w, f z = 0) :
      Integrable f := by
    have h1 : tsupport f ⊆ tsupport w :=
      closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) (isClosed_tsupport w)
    exact (hf.continuous_of_tsupport_subset hU (h1.trans hw.tsupport_subset)
      ).integrable_of_hasCompactSupport (hc.of_isClosed_subset (isClosed_tsupport _) h1)
  let L (z : ℂ) : ℂ := I * fderiv ℝ w z 1 + S z (w z)
  have hL : Continuous L :=
    (continuous_const.mul (hd 1)).add (hw.contDiff_clm_apply hU hS).continuous
  have hLi : Integrable fun z => ‖L z‖ ^ 2 :=
    hint (hL.norm.pow 2).continuousOn fun z hz => by simp [L, hd0 hz, hw0 hz]
  have hRw : ContinuousOn (fun z => R z (w z)) U := hR.clm_apply hw.contDiff.continuous.continuousOn
  have hRi : Integrable fun z => ‖R z (w z)‖ ^ 2 :=
    hint (hRw.norm.pow 2) fun z hz => by simp [hw0 hz]
  have hSc : ContinuousOn (fun z => ⟪w z, fderiv ℝ S z I (w z)⟫) U :=
    hw.contDiff.continuous.continuousOn.inner (((hS.continuousOn_fderiv_of_isOpen hU
      (by simp)).clm_apply continuousOn_const).clm_apply hw.contDiff.continuous.continuousOn)
  have hSi := hint hSc fun z hz => by simp [hw0 hz]
  -- the estimates on the lines
  have hline (y : ℝ) := h y (fun x => w (x + y * I))
    (hw.contDiff.comp (ofRealCLM.contDiff.add contDiff_const))
    (.intro (hc.isCompact.image continuous_re) fun x hx => hw0 fun h => hx ⟨_, h, by simp⟩)
    fun x hx => hw.tsupport_subset
      (tsupport_comp_subset_preimage w (f := fun x : ℝ => (x + y * I : ℂ)) (by fun_prop) hx)
  have hdu (x y : ℝ) : deriv (fun x : ℝ => w (x + y * I)) x = fderiv ℝ w (x + y * I) 1 :=
    ((hw.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
      ((ofRealCLM.hasDerivAt (x := x)).add_const (y * I))).deriv
  simp only [hdu] at hline
  have hwi : Integrable fun z => ρ z * ‖w z‖ ^ 2 :=
    hint (hρ.mul (hw.contDiff.continuous.norm.pow 2).continuousOn) fun z hz => by simp [hw0 hz]
  have h1 : ∫ z, ρ z * ‖w z‖ ^ 2 ≤ c * ∫ z, ‖L z‖ ^ 2 :=
    integral_le_mul_of_lines hwi hLi fun y => (hline y).1
  have h2 : ∫ z, |⟪w z, fderiv ℝ S z I (w z)⟫| ≤ 4⁻¹ * ∫ z, ‖L z‖ ^ 2 :=
    integral_le_mul_of_lines hSi.abs hLi fun y => (hline y).2.1.trans_eq (div_eq_inv_mul _ _)
  have h3 : ∫ z, ‖R z (w z)‖ ^ 2 ≤ 64⁻¹ * ∫ z, ‖L z‖ ^ 2 :=
    integral_le_mul_of_lines hRi hLi fun y => (hline y).2.2.trans_eq (div_eq_inv_mul _ _)
  have h4 : 2 * ∫ z, ⟪fderiv ℝ w z I, L z⟫ = _ := hw.two_mul_integral_inner hU hS hSs
  let P (z : ℂ) : ℂ := N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z) + R z (w z)
  have hPi : Integrable fun z => ‖P z‖ ^ 2 :=
    hint (((((hN.mul (hd I).continuousOn).add (continuous_const.mul (hd 1)).continuousOn).add
      (hw.contDiff_clm_apply hU hS).continuous.continuousOn).add hRw).norm.pow 2)
      fun z hz => by simp [P, hd0 hz, hw0 hz]
  have hXi : Integrable fun z => ⟪fderiv ℝ w z I, L z⟫ :=
    hint ((hd I).inner hL).continuousOn fun z hz => by simp [hd0 hz]
  have h5 (z : ℂ) : 1 / 2 * ‖L z‖ ^ 2 + τ * ⟪fderiv ℝ w z I, L z⟫ ≤
      ‖P z‖ ^ 2 + 2 * ‖R z (w z)‖ ^ 2 := by
    have hN' : ‖(N z - τ) * fderiv ℝ w z I‖ ≤ 1 / 8 * ‖fderiv ℝ w z I‖ := by
      by_cases hz : z ∈ tsupport w
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hNτ z (hw.tsupport_subset hz)) (norm_nonneg _)
      · simp [hd0 hz]
    have h6 : ‖(τ : ℂ) * fderiv ℝ w z I + L z‖ ^ 2 =
        ‖fderiv ℝ w z I‖ ^ 2 + 2 * (τ * ⟪fderiv ℝ w z I, L z⟫) + ‖L z‖ ^ 2 := by
      rw [← real_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hτ, one_mul,
        real_inner_smul_left]
    have h7 : ‖(τ : ℂ) * fderiv ℝ w z I + L z‖ ≤
        ‖P z‖ + (1 / 8 * ‖fderiv ℝ w z I‖ + ‖R z (w z)‖) := by
      have h8 : (τ : ℂ) * fderiv ℝ w z I + L z =
          P z - ((N z - τ) * fderiv ℝ w z I + R z (w z)) := by
        simp only [P, L]
        ring
      rw [h8]
      exact (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
        (add_le_add_left hN' _)) _)
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    rw [h6] at h8
    nlinarith [sq_nonneg (‖P z‖ - (1 / 8 * ‖fderiv ℝ w z I‖ + ‖R z (w z)‖)),
      sq_nonneg (1 / 8 * ‖fderiv ℝ w z I‖ - ‖R z (w z)‖), sq_nonneg ‖fderiv ℝ w z I‖]
  have h6 : ∫ z, (1 / 2 * ‖L z‖ ^ 2 + τ * ⟪fderiv ℝ w z I, L z⟫) ≤
      ∫ z, (‖P z‖ ^ 2 + 2 * ‖R z (w z)‖ ^ 2) :=
    integral_mono ((hLi.const_mul _).add (hXi.const_mul τ)) (hPi.add (hRi.const_mul 2)) h5
  rw [integral_add (hLi.const_mul _) (hXi.const_mul τ), integral_add hPi (hRi.const_mul 2)] at h6
  simp only [integral_const_mul] at h6
  have h7 : 0 ≤ ∫ z, ‖L z‖ ^ 2 := integral_nonneg fun _ => by positivity
  have h8 : ∫ z, ‖L z‖ ^ 2 ≤ 4 * ∫ z, ‖P z‖ ^ 2 := by
    have h9 := (congrArg abs h4).trans (abs_neg _) |>.trans_le
      (abs_integral_le_integral_abs.trans h2)
    have h10 := neg_abs_le (τ * ∫ z, ⟪fderiv ℝ w z I, L z⟫)
    rw [abs_mul, abs_two] at h9
    rw [abs_mul, hτ, one_mul] at h10
    linarith
  calc ∫ z, ρ z * ‖w z‖ ^ 2 ≤ c * (4 * ∫ z, ‖P z‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h8 hc₀)
    _ = 4 * c * ∫ z, ‖P z‖ ^ 2 := by ring

end SeibergWitten.DiscSurface

end
