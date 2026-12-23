/-
The stress identity of the perturbed energy.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.FirstVariation
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Inner variations of the perturbed energy

Moving a map `u` of the sphere by `Du X`, for a test vector field `X` of the plane, moves the
domain.  With `w = (1 + 2 e)^(a - 1)` and `r = w e - ((1 + 2 e)^a - 1) / (2 a)` the first variation
along it is `2 Re ∫ (w φ̄ ∂̄X + ρ r ∂X + r ∂ρ X)`, where `φ` is the Hopf density and `ρ` the round
density.

## Main definitions

* `Riemannian.Width.stressDefect`: the function `r`.
* `Riemannian.Width.weightedHopf`: the function `w φ̄`.

## Main results

* `Riemannian.Width.perturbedVariation_fderiv_apply`: the identity.
* `Riemannian.Width.norm_wirtinger_roundDensity_le`: `|∂ρ| ≤ ρ`.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff
open StableMappingClass.Moduli

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : E → E →L[ℝ] E →L[ℝ] ℝ)

/-- The excess of the tangent slope times the density over the perturbed density. -/
def stressDefect (a : ℝ) (u : ℂ → E) (z : ℂ) : ℝ :=
  (1 + 2 * roundEnergyDensity G u z) ^ (a - 1) * roundEnergyDensity G u z -
    perturb a (roundEnergyDensity G u z)

/-- The weighted conjugate Hopf density. -/
def weightedHopf (a : ℝ) (u : ℂ → E) (z : ℂ) : ℂ :=
  ((1 + 2 * roundEnergyDensity G u z) ^ (a - 1) : ℝ) * conj (hopfDensity G u z)

variable {G} {u : ℂ → E}

/-- A continuously differentiable field gives a continuously differentiable energy density. -/
theorem contDiff_meanDensity (hG : ContDiff ℝ 1 G) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (meanDensity G u) := by
  have hd : ∀ v : ℂ, ContDiff ℝ 1 fun z => fderiv ℝ u z v := fun v =>
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hc : ContDiff ℝ 1 fun z => G (u z) := hG.comp (hu.of_le (by norm_num))
  exact (((hc.clm_apply (hd 1)).clm_apply (hd 1)).add
    ((hc.clm_apply (hd I)).clm_apply (hd I))).div_const 2

/-- The round density is smooth. -/
theorem contDiff_roundDensity : ContDiff ℝ 1 roundDensity := by
  have h : roundDensity = fun z : ℂ => 4 / (1 + ‖z‖ ^ 2) ^ 2 :=
    funext fun z => by rw [roundDensity, normSq_eq_norm_sq]
  rw [h]
  exact contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2) fun z => by positivity

/-- The density against the round area is continuously differentiable. -/
theorem contDiff_roundEnergyDensity (hG : ContDiff ℝ 1 G) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (roundEnergyDensity G u) :=
  (contDiff_meanDensity hG hu).div contDiff_roundDensity fun z => (roundDensity_pos z).ne'

/-- Twice the real part of `∂g · v` is the derivative of a real function `g` along `v`. -/
theorem two_mul_re_wirtinger_ofReal {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    2 * (wirtinger (fun w => (g w : ℂ)) z * v).re = fderiv ℝ g z v := by
  have h : fderiv ℝ (fun w => (g w : ℂ)) z = ofRealCLM.comp (fderiv ℝ g z) :=
    (ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  conv_rhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [Complex.real_smul],
    map_add, map_smul, map_smul]
  simp only [wirtinger, h, ContinuousLinearMap.comp_apply, ofRealCLM_apply, mul_re, div_re, div_im,
    sub_re, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, smul_eq_mul, Complex.re_ofNat,
    Complex.im_ofNat, normSq_ofNat]
  ring

/-- **The inner variation at a point**: along `Du X` the energy density changes by its derivative
along `X` and by the pairing of the stress with the derivative of `X`. -/
theorem meanVariation_fderiv_apply (hs : ∀ x v w, G x v w = G x w v) (hG : ContDiff ℝ 1 G)
    (hu : ContDiff ℝ 2 u) {X : ℂ → ℂ} (hX : ContDiff ℝ 1 X) (z : ℂ) :
    meanVariation G u (fun w => fderiv ℝ u w (X w)) z =
      fderiv ℝ (meanDensity G u) z (X z) + 2 * (wirtinger X z).re * meanDensity G u z +
        2 * (conj (hopfDensity G u z) * wirtingerBar X z).re := by
  set D := fderiv ℝ u with hD
  have hDd : DifferentiableAt ℝ D z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hXd : DifferentiableAt ℝ X z := hX.differentiable one_ne_zero z
  have hsymm : ∀ v w : ℂ, fderiv ℝ D z v w = fderiv ℝ D z w v := fun v w =>
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have hξ : ∀ v : ℂ, fderiv ℝ (fun w => D w (X w)) z v =
      fderiv ℝ D z (X z) v +
        ((fderiv ℝ X z v).re • D z 1 + (fderiv ℝ X z v).im • D z I) := fun v => by
    rw [(hDd.hasFDerivAt.clm_apply hXd.hasFDerivAt).fderiv, ← map_smul, ← map_smul, ← map_add]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rw [hsymm v (X z), add_comm]
    congr 2
    apply Complex.ext <;> simp
  have hc : HasFDerivAt (fun w => G (u w)) ((fderiv ℝ G (u z)).comp (D z)) z :=
    (hG.differentiable one_ne_zero _).hasFDerivAt.comp z
      (hu.differentiable two_ne_zero z).hasFDerivAt
  have hv : ∀ v : ℂ, HasFDerivAt (fun w => D w v) ((fderiv ℝ D z).flip v) z := fun v => by
    simpa using hDd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hm : HasFDerivAt (meanDensity G u) ((2 : ℝ)⁻¹ •
      ((((G (u z)) (D z 1)).comp ((fderiv ℝ D z).flip 1) +
          (((G (u z)).comp ((fderiv ℝ D z).flip 1) +
            ((fderiv ℝ G (u z)).comp (D z)).flip (D z 1))).flip (D z 1)) +
        (((G (u z)) (D z I)).comp ((fderiv ℝ D z).flip I) +
          (((G (u z)).comp ((fderiv ℝ D z).flip I) +
            ((fderiv ℝ G (u z)).comp (D z)).flip (D z I))).flip (D z I)))) z := by
    refine ((((hc.clm_apply (hv 1)).clm_apply (hv 1)).add
      ((hc.clm_apply (hv I)).clm_apply (hv I))).const_smul (2 : ℝ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [meanDensity, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hD]
    ring
  simp only [hm.fderiv, meanVariation, ← hD, hξ, meanDensity, hopfDensity, wirtinger, wirtingerBar,
    map_add, map_smul, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hs (u z) (fderiv ℝ D z (X z) 1) (D z 1),
    hs (u z) (fderiv ℝ D z (X z) I) (D z I), hs (u z) (D z I) (D z 1), conj_re, conj_im, mul_re,
    mul_im, div_re, div_im, sub_re, sub_im, add_re, add_im, I_re, I_im, Complex.re_ofNat,
    Complex.im_ofNat, normSq_ofNat]
  ring

/-- **The stress identity.** The first variation of the perturbed energy along `Du X`. -/
theorem perturbedVariation_fderiv_apply (hs : ∀ x v w, G x v w = G x w v)
    (hp : ∀ x v, 0 ≤ G x v v) (hG : ContDiff ℝ 1 G) (hu : ContDiff ℝ 2 u) {a : ℝ} (ha : a ≠ 0)
    {X : ℂ → ℂ} (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) :
    perturbedVariation G a u (fun w => fderiv ℝ u w (X w)) =
      2 * (∫ z, weightedHopf G a u z * wirtingerBar X z +
        ((roundDensity z * stressDefect G a u z : ℝ) : ℂ) * wirtinger X z +
        (stressDefect G a u z : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z * X z).re := by
  set e := roundEnergyDensity G u with he
  have he0 : ∀ z, 0 ≤ e z := fun z =>
    div_nonneg (meanDensity_nonneg hp u z) (roundDensity_pos z).le
  have hpos : ∀ z, 0 < 1 + 2 * e z := fun z => by linarith [he0 z]
  have hes : ContDiff ℝ 1 e := contDiff_roundEnergyDensity hG hu
  have hw : ∀ b : ℝ, ContDiff ℝ 1 fun z => (1 + 2 * e z) ^ b := fun b =>
    (contDiff_const.add (contDiff_const.mul hes)).rpow_const_of_ne fun z => (hpos z).ne'
  have hf : ContDiff ℝ 1 fun z => perturb a (e z) :=
    ((hw a).sub contDiff_const).div_const (2 * a)
  set g : ℂ → ℝ := fun z => roundDensity z * perturb a (e z) with hg
  have hgs : ContDiff ℝ 1 g := contDiff_roundDensity.mul hf
  set P : ℂ → ℂ := fun z => (g z : ℂ) * X z with hP
  have hgc : ContDiff ℝ 1 fun z => (g z : ℂ) := ofRealCLM.contDiff.comp hgs
  have hPs : ContDiff ℝ 1 P := hgc.mul hX
  have hPc : HasCompactSupport P := hXc.mul_left
  -- pointwise
  have hpt : ∀ z, (1 + 2 * e z) ^ (a - 1) *
        meanVariation G u (fun w => fderiv ℝ u w (X w)) z =
      2 * (wirtinger P z).re + 2 * (weightedHopf G a u z * wirtingerBar X z +
        ((roundDensity z * stressDefect G a u z : ℝ) : ℂ) * wirtinger X z +
        (stressDefect G a u z : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z * X z).re := by
    intro z
    have hρ := roundDensity_pos z
    have hρd : DifferentiableAt ℝ roundDensity z :=
      contDiff_roundDensity.differentiable one_ne_zero z
    have hed : DifferentiableAt ℝ e z := hes.differentiable one_ne_zero z
    have hm : meanDensity G u = fun w => roundDensity w * e w := funext fun w => by
      simp only [he, roundEnergyDensity]
      rw [mul_div_cancel₀ _ (roundDensity_pos w).ne']
    have hgd : fderiv ℝ g z (X z) = roundDensity z * ((1 + 2 * e z) ^ (a - 1) *
        fderiv ℝ e z (X z)) + perturb a (e z) * fderiv ℝ roundDensity z (X z) := by
      have h := hρd.hasFDerivAt.mul ((hasDerivAt_perturb ha (he0 z)).comp_hasFDerivAt z hed.hasFDerivAt)
      rw [show g = roundDensity * (perturb a ∘ e) from rfl, h.fderiv]
      simp [smul_eq_mul]
    have hmd : fderiv ℝ (meanDensity G u) z (X z) = roundDensity z * fderiv ℝ e z (X z) +
        e z * fderiv ℝ roundDensity z (X z) := by
      rw [hm, show (fun w => roundDensity w * e w) = roundDensity * e from rfl,
        (hρd.hasFDerivAt.mul hed.hasFDerivAt).fderiv]
      simp [smul_eq_mul]
    rw [meanVariation_fderiv_apply hs hG hu hX z, hmd,
      (wirtinger_mul (hgc.differentiable one_ne_zero z) (hX.differentiable one_ne_zero z)).1,
      show meanDensity G u z = roundDensity z * e z from congrFun hm z]
    have h1 := two_mul_re_wirtinger_ofReal (hgs.differentiable one_ne_zero z) (X z)
    have h2 := two_mul_re_wirtinger_ofReal hρd (X z)
    rw [hgd] at h1
    simp only [hg] at h1
    simp only [weightedHopf, stressDefect, ← he, hg, add_re, mul_re, mul_im, ofReal_re, ofReal_im]
      at h1 h2 ⊢
    linear_combination -h1 - ((1 + 2 * e z) ^ (a - 1) * e z - perturb a (e z)) * h2
  set Q : ℂ → ℂ := fun z => weightedHopf G a u z * wirtingerBar X z +
    ((roundDensity z * stressDefect G a u z : ℝ) : ℂ) * wirtinger X z +
    (stressDefect G a u z : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z * X z with hQ
  have hwX := continuousOn_wirtinger isOpen_univ hX.contDiffOn
  have hwP := continuousOn_wirtinger isOpen_univ hPs.contDiffOn
  have hwρ := continuousOn_wirtinger isOpen_univ
    (ofRealCLM.contDiff.comp contDiff_roundDensity).contDiffOn
  simp only [continuousOn_univ] at hwX hwP hwρ
  have hr : Continuous (stressDefect G a u) :=
    ((hw (a - 1)).mul hes).continuous.sub hf.continuous
  have hφ : Continuous (hopfDensity G u) := by
    have hd : ∀ v : ℂ, Continuous fun z => fderiv ℝ u z v := fun v =>
      (hu.continuous_fderiv two_ne_zero).clm_apply continuous_const
    have hc : ∀ v w : ℂ, Continuous fun z => G (u z) (fderiv ℝ u z v) (fderiv ℝ u z w) := fun v w =>
      ((hG.continuous.comp hu.continuous).clm_apply (hd v)).clm_apply (hd w)
    refine Continuous.congr ((Complex.equivRealProdCLM.symm.continuous).comp
      ((((hc 1 1).sub (hc I I)).div_const 2).prodMk (hc 1 I))) fun z => ?_
    apply Complex.ext <;> simp [hopfDensity]
  have hQc : Continuous Q :=
    ((((continuous_ofReal.comp (hw (a - 1)).continuous).mul (continuous_conj.comp hφ)).mul hwX.2).add
      ((continuous_ofReal.comp (continuous_roundDensity.mul hr)).mul hwX.1)).add
        (((continuous_ofReal.comp hr).mul hwρ.1).mul hX.continuous)
  have hQs : HasCompactSupport Q := by
    refine hXc.mono' fun z hz => ?_
    by_contra hn
    apply hz
    simp [hQ, image_eq_zero_of_notMem_tsupport hn, (wirtinger_of_notMem_tsupport hn).1,
      (wirtinger_of_notMem_tsupport hn).2]
  have hQi : Integrable Q := hQc.integrable_of_hasCompactSupport hQs
  have hPi : Integrable (wirtinger P) :=
    hwP.1.integrable_of_hasCompactSupport (hasCompactSupport_wirtinger hPc).1
  have hmain : perturbedVariation G a u (fun w => fderiv ℝ u w (X w)) =
      ∫ z, (2 * (wirtinger P z).re + 2 * (Q z).re) := integral_congr_ae (ae_of_all _ hpt)
  have hre : ∀ {f : ℂ → ℂ}, Integrable f → ∫ z, (f z).re = (∫ z, f z).re := fun hf =>
    integral_re hf
  have i1 : Integrable fun z => 2 * (wirtinger P z).re := hPi.re.const_mul 2
  have i2 : Integrable fun z => 2 * (Q z).re := hQi.re.const_mul 2
  rw [hmain, integral_add i1 i2, integral_const_mul,
    integral_const_mul, hre hPi, hre hQi, (integral_wirtinger_eq_zero hPs hPc).1]
  simp

/-- The derivative `∂ρ` of the round density is at most `ρ` in length. -/
theorem norm_wirtinger_roundDensity_le (z : ℂ) :
    ‖wirtinger (fun w => (roundDensity w : ℂ)) z‖ ≤ roundDensity z := by
  have h : fderiv ℝ (fun w => (roundDensity w : ℂ)) z = ofRealCLM.comp (fderiv ℝ roundDensity z) :=
    (ofRealCLM.hasFDerivAt.comp z
      (contDiff_roundDensity.differentiable one_ne_zero z).hasFDerivAt).fderiv
  have hn : ∀ w : ℂ, 0 < 1 + ‖w‖ ^ 2 := fun w => by positivity
  have hρ : HasFDerivAt roundDensity
      ((4 * -(2 * (1 + ‖z‖ ^ 2)) / ((1 + ‖z‖ ^ 2) ^ 2) ^ 2) • (2 • innerSL ℝ z)) z := by
    have hq : HasFDerivAt (fun w : ℂ => 1 + ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
      simpa using ((hasFDerivAt_id z).norm_sq).const_add 1
    have hd : HasDerivAt (fun x : ℝ => 4 / x ^ 2)
        (4 * -(2 * (1 + ‖z‖ ^ 2)) / ((1 + ‖z‖ ^ 2) ^ 2) ^ 2) (1 + ‖z‖ ^ 2) := by
      have := ((hasDerivAt_pow 2 (1 + ‖z‖ ^ 2)).inv (by positivity)).const_mul 4
      refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp [div_eq_mul_inv]
      · push_cast
        ring
    refine (hd.comp_hasFDerivAt z hq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => ?_)
    simp [roundDensity, normSq_eq_norm_sq]
  have hw : wirtinger (fun w => (roundDensity w : ℂ)) z =
      ((4 * -(2 * (1 + ‖z‖ ^ 2)) / ((1 + ‖z‖ ^ 2) ^ 2) ^ 2 : ℝ) : ℂ) * conj z := by
    apply Complex.ext <;>
      simp [wirtinger, h, hρ.fderiv, Complex.inner, -ofReal_div, -ofReal_mul, -ofReal_neg] <;> ring
  rw [hw, norm_mul, norm_conj, norm_real, Real.norm_eq_abs, roundDensity, normSq_eq_norm_sq]
  rw [show (4 * -(2 * (1 + ‖z‖ ^ 2)) / ((1 + ‖z‖ ^ 2) ^ 2) ^ 2) =
    -(8 / (1 + ‖z‖ ^ 2) ^ 3) by field_simp [(hn z).ne']; ring, abs_neg,
    abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (pow_nonneg (hn z).le 2) (sq_nonneg (‖z‖ - 1))]

end Riemannian.Width
