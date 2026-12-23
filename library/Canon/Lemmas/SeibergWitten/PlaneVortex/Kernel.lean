/-
The kernel of the linearised vortex equation in degree one.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Cutoff
import Canon.Lemmas.SeibergWitten.PlaneVortex.Translations
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness
import Canon.Lemmas.SeibergWitten.PlaneVortex.ZeroModes
import Canon.Lemmas.SeibergWitten.PlaneVortex.Zeros

/-!
# The kernel of the linearised vortex equation in degree one

At a vortex with one simple zero every square integrable solution of the linearised equation is a
multiple of the variation under translations. A solution whose second component vanishes at the zero
is the section of the vortex times a function `g` there, and `4 ∂∂̄ g = 2 κ |α|² g`, so it vanishes.

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.memLp_translationMode`: the variation is square integrable.
* `SeibergWitten.PlaneVortex.IsVortex.ae_eq_smul_translationMode`: **the kernel**.
-/

open Complex Filter MeasureTheory Polynomial StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α u : ℂ → ℂ} {x : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}

/-- The variation under translations is smooth. -/
theorem IsVortex.contDiff_translationMode (h : IsVortex κ q α) :
    ContDiff ℝ ∞ (translationMode κ q α) := by
  have h1 : ContDiff ℝ ∞ fun z => (‖α z‖ : ℂ) ^ 2 := by
    simpa [Function.comp_def] using ofRealCLM.contDiff.comp (h.contDiff_section.norm_sq ℝ)
  exact contDiff_pair (contDiff_const.mul (contDiff_const.sub h1))
    ((contDiff_dbar h.contDiff_connection h.contDiff_section).2.div_const 2)

/-- The variation under translations is square integrable. -/
theorem IsVortex.memLp_translationMode (h : IsVortex κ q α) (hκ : 0 < κ) :
    MemLp (translationMode κ q α) 2 := by
  have hm := h.contDiff_translationMode.continuous
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  refine ((h.integrable.const_mul (κ / 2)).add
    ((h.integrable_norm_sq_del hκ.le).div_const 4)).mono' (hm.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
  have h1 : ‖translationMode κ q α z‖ ^ 2 =
      κ / 2 * (1 - ‖α z‖ ^ 2) ^ 2 + ‖del q α z‖ ^ 2 / 4 := by
    have h2 : (1 - (‖α z‖ : ℂ) ^ 2) = ((1 - ‖α z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [translationMode, h2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, norm_I, norm_real, norm_div, Complex.norm_ofNat, one_mul, mul_pow, div_pow]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), Real.norm_eq_abs,
      sq_abs]
    norm_num
  have h2 : ‖α z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h.norm_le_one z)
  rw [norm_pow, norm_norm, h1, Pi.add_apply]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  nlinarith [sq_nonneg ‖α z‖]

/-- Division of entire functions by polynomials. -/
theorem exists_eq_eval_add_mul {w : ℂ → ℂ} (hw : Differentiable ℂ w) {P : ℂ[X]} (hP : P.Monic) :
    ∃ (R : ℂ[X]) (f : ℂ → ℂ), R.degree < P.degree ∧ Differentiable ℂ f ∧
      ∀ z, w z = R.eval z + P.eval z * f z := by
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP]
  induction P.roots using Multiset.induction_on with
  | empty => exact ⟨0, w, by simp, hw, fun z => by simp⟩
  | cons a s ih =>
    obtain ⟨R, f, hR, hf, hwf⟩ := ih
    have hd : Differentiable ℂ (dslope f a) :=
      differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hf.differentiableOn)
    rw [Multiset.map_cons, Multiset.prod_cons]
    set Q := (s.map fun a => X - C a).prod
    refine ⟨R + f a • Q, dslope f a, ?_, hd, fun z => ?_⟩
    · have hQ : Q.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
      have h1 : Q.degree < ((X - C a) * Q).degree := by
        rw [degree_eq_natDegree hQ.ne_zero,
          degree_eq_natDegree ((monic_X_sub_C a).mul hQ).ne_zero,
          (monic_X_sub_C a).natDegree_mul hQ, natDegree_X_sub_C]
        exact_mod_cast (by lia : Q.natDegree < 1 + Q.natDegree)
      exact (degree_add_le _ _).trans_lt (max_lt (hR.trans h1) ((degree_smul_le _ _).trans_lt h1))
    · have h1 := sub_smul_dslope f a z
      rw [smul_eq_mul] at h1
      rw [hwf]
      simp only [eval_add, eval_smul, eval_mul, eval_sub, eval_X, eval_C, smul_eq_mul]
      linear_combination -(Q.eval z) * h1

/-- **Solutions of the linearised equation** at a vortex `P exp u`: the second component is
`(R + P γ) exp u` with a polynomial `R` of smaller degree, and the first one is a derivative of
`γ`. -/
theorem IsVortex.exists_eq_mul_exp_of_linearised_eq_zero (h : IsVortex κ q α) {P : ℂ[X]}
    (hP : P.Monic) (hu : ContDiff ℝ ∞ u) (hα : ∀ z, α z = P.eval z * exp (u z))
    (hx : ContDiff ℝ ∞ x) (hL : ∀ z, linearised κ q α x z = 0) : ∃ (R : ℂ[X]) (γ : ℂ → ℂ),
      R.degree < P.degree ∧ ContDiff ℝ ∞ γ ∧
        (∀ z, x z 1 = (R.eval z + P.eval z * γ z) * exp (u z)) ∧
          ∀ z, 2 * wirtingerBar γ z = I * √(2 * κ) * x z 0 := by
  have hx0 := contDiff_apply hx 0
  have hx1 := contDiff_apply hx 1
  have hud := hu.differentiable (by simp)
  have hL1 : ∀ z, dbar q (fun w => x w 1) z - I * √(2 * κ) * α z * x z 0 = 0 :=
    fun z => congrArg (· 1) (hL z)
  have hPd : ∀ z, DifferentiableAt ℂ (fun w => P.eval w) z := P.differentiable
  -- the function `u` trivialises the operator `∂̄ - i q / 2`
  have hqu := h.two_mul_wirtingerBar hP.ne_zero hu hα
  obtain ⟨k, hk, hkx⟩ := exists_contDiff_wirtingerBar_eq
    (contDiff_const.mul hx0 : ContDiff ℝ ∞ fun z => I * √(2 * κ) / 2 * x z 0)
  have hkd := hk.differentiable (by simp)
  set w : ℂ → ℂ := fun z => exp (-u z) * x z 1 + -1 * (P.eval z * k z)
  have hw : Differentiable ℂ w := fun z => by
    have d1 := (hud z).fun_neg.cexp
    have d2 := hx1.differentiable (by simp) z
    have d3 := (hPd z).restrictScalars ℝ
    refine differentiableAt_of_wirtingerBar_eq_zero
      ((d1.mul d2).add ((d3.mul (hkd z)).const_mul (-1))) ?_
    have h1 := hL1 z
    have h2 : wirtingerBar (fun w => -u w) z = -wirtingerBar u z := by
      simpa using (wirtinger_const_mul (-1) (hud z)).2
    have h3 : exp (-u z) * exp (u z) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [dbar, hα] at h1
    rw [(wirtinger_add (d1.fun_mul d2) ((d3.fun_mul (hkd z)).const_mul (-1))).2,
      (wirtinger_mul d1 d2).2, (wirtinger_const_mul _ (d3.fun_mul (hkd z))).2,
      (wirtinger_mul d3 (hkd z)).2, (wirtinger_exp (hud z).fun_neg).2, h2,
      (wirtinger_of_differentiableAt (hPd z)).2, hkx]
    linear_combination exp (-u z) / 2 * h1 - exp (-u z) * x z 1 / 2 * hqu z +
      I * √(2 * κ) / 2 * P.eval z * x z 0 * h3
  obtain ⟨R, f, hR, hf, hwf⟩ := exists_eq_eval_add_mul hw hP
  refine ⟨R, fun z => k z + f z, hR, hk.add ((hf.contDiff (n := ∞)).restrict_scalars ℝ),
    fun z => ?_, fun z => ?_⟩
  · have h1 := hwf z
    have h3 : exp (-u z) * exp (u z) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination exp (u z) * h1 - x z 1 * h3
  · rw [(wirtinger_add (hkd z) ((hf z).restrictScalars ℝ)).2, hkx,
      (wirtinger_of_differentiableAt (hf z)).2, add_zero]
    ring

/-- **A solution of the linearised equation vanishes** if its second component is a multiple of the
vortex. -/
theorem IsVortex.eq_zero_of_eq_mul (h : IsVortex κ q α) (hκ : 0 < κ) {γ : ℂ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (hx : ContDiff ℝ ∞ x) (hx2 : MemLp x 2)
    (hL : ∀ z, linearised κ q α x z = 0) (hxγ : ∀ z, x z 1 = α z * γ z)
    (hγx : ∀ z, 2 * wirtingerBar γ z = I * √(2 * κ) * x z 0) (z : ℂ) : x z = 0 := by
  have hx0 := contDiff_apply hx 0
  have hL0 : ∀ z, 2 * wirtinger (fun w => x w 0) z + I * √(2 * κ) * conj (α z) * x z 1 = 0 :=
    fun z => congrArg (· 0) (hL z)
  have hγw : ∀ z, wirtingerBar γ z = I * √(2 * κ) / 2 * x z 0 := fun z => by
    linear_combination hγx z / 2
  obtain ⟨R, hR⟩ := h.exists_lt_norm_sq hκ
  have hs : (√(2 * κ) : ℂ) ^ 2 = 2 * κ := by
    exact_mod_cast congrArg ofReal (Real.sq_sqrt (mul_pos two_pos hκ).le)
  have he : ∀ z, 4 * wirtinger (wirtingerBar γ) z = (2 * κ * ‖α z‖ ^ 2 : ℝ) * γ z := fun z => by
    have h1 := hL0 z
    rw [hxγ] at h1
    rw [funext hγw, (wirtinger_const_mul _ (hx0.differentiable (by simp) z)).1]
    push_cast
    rw [← conj_mul']
    linear_combination I * √(2 * κ) * h1 + conj (α z) * α z * γ z * hs -
      (√(2 * κ) : ℂ) ^ 2 * conj (α z) * α z * γ z * I_sq
  have hi : Integrable fun z => 2 * κ * ‖α z‖ ^ 2 * ‖γ z‖ ^ 2 := by
    have h1 := (memLp_two_iff_integrable_sq_norm hx.continuous.aestronglyMeasurable).1 hx2
    refine (h1.const_mul (2 * κ)).mono' (by
      have := h.contDiff_section.continuous
      have := hγ.continuous
      fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← mul_pow, ← norm_mul, ← hxγ]
    gcongr
    exact PiLp.norm_apply_le (x z) 1
  have hz := eq_zero_of_wirtinger_wirtingerBar (m := fun z => 2 * κ * ‖α z‖ ^ 2) hγ
    (continuous_const.mul (h.contDiff_section.continuous.norm.pow 2)) (fun z => by positivity)
    he hκ (fun z hz => by nlinarith [hR z hz]) hi z
  have h1 : 0 ≤ 2 * κ * ‖α z‖ ^ 2 * ‖γ z‖ ^ 2 := by positivity
  have h2 : ‖wirtingerBar γ z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖wirtingerBar γ z‖]
  have h3 : 2 * κ * ‖x z 1‖ ^ 2 = 0 := by
    rw [hxγ, norm_mul, mul_pow]
    linarith
  have h4 : x z 0 = 0 := by
    rw [hγw, sq_eq_zero_iff, norm_eq_zero] at h2
    have h5 : √(2 * κ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h2).resolve_left (by simpa using h5)
  ext i
  fin_cases i
  · exact h4
  · simpa [hκ.ne'] using h3

/-- **The kernel in degree one**: every square integrable solution of the linearised vortex equation
is a multiple of the variation under translations. -/
theorem IsVortex.ae_eq_smul_translationMode (h : IsVortex κ q α) (hκ : 0 < κ)
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) {x : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : MemLp x 2) (h0 : ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y →
      HasCompactSupport y → ∫ z, inner ℂ (x z) (adjointLinearised κ q α y z) = 0) :
    ∃ c : ℂ, x =ᵐ[volume] fun z => c • translationMode κ q α z := by
  obtain ⟨x', hx', hxx', hL⟩ := exists_contDiff_of_weak (κ := κ) (f := 0) h.contDiff_connection
    h.contDiff_section hx contDiff_const fun y hy hys => by simpa using h0 y hy hys
  obtain ⟨P, u, hP, hu, hα, hPd⟩ := h.exists_eq_mul_exp hκ
  have hP1 : P.natDegree = 1 := by
    have h1 := hPd.symm.trans hd
    have h2 : (P.natDegree : ℝ) = 1 := by
      have := Real.pi_pos
      nlinarith
    exact_mod_cast h2
  set z₀ := -P.coeff 0
  have hα' : ∀ z, α z = (z - z₀) * exp (u z) := fun z => by
    rw [hα, hP.eq_X_add_C hP1]
    simp [z₀]
  have hm0 : translationMode κ q α z₀ 1 ≠ 0 := by
    have h1 : DifferentiableAt ℂ (fun w => w - z₀) z₀ := by fun_prop
    have h2 := hu.differentiable (by simp) z₀
    have h3 : wirtinger α z₀ = exp (u z₀) := by
      rw [funext hα', (wirtinger_mul (h1.restrictScalars ℝ) h2.cexp).1,
        (wirtinger_of_differentiableAt h1).1]
      simp
    have h4 : α z₀ = 0 := by simp [hα']
    simp [translationMode, del, h3, h4]
  have hm := h.contDiff_translationMode
  refine ⟨x' z₀ 1 / translationMode κ q α z₀ 1, hxx'.trans (ae_of_all _ fun z => ?_)⟩
  set c := x' z₀ 1 / translationMode κ q α z₀ 1
  have hy : ContDiff ℝ ∞ (x' + -c • translationMode κ q α) := hx'.add (contDiff_const.smul hm)
  have hLy (z : ℂ) : linearised κ q α (x' + -c • translationMode κ q α) z = 0 := by
    rw [linearised_add_smul hx' hm, hL, h.linearised_translationMode hκ.le]
    simp
  obtain ⟨R, γ, hR, hγ, hyγ, hγy⟩ := h.exists_eq_mul_exp_of_linearised_eq_zero hP hu hα hy hLy
  have hR0 : R = 0 := by
    have h1 : P.eval z₀ = 0 := by
      rw [hP.eq_X_add_C hP1]
      simp [z₀]
    have h2 : R.degree ≤ 0 := by
      rw [degree_eq_natDegree hP.ne_zero, hP1] at hR
      exact Nat.WithBot.lt_one_iff_le_zero.1 hR
    have h3 := hyγ z₀
    rw [eq_C_of_degree_le_zero h2] at h3 ⊢
    simpa [h1, c, hm0] using h3
  have h1 := h.eq_zero_of_eq_mul hκ hγ hy (((memLp_congr_ae hxx').1 hx).add
    ((h.memLp_translationMode hκ).const_smul _)) hLy (fun z => by
      rw [hyγ, hR0, eval_zero, zero_add, hα]
      ring) hγy z
  simpa [neg_smul, add_neg_eq_zero] using h1

end SeibergWitten.PlaneVortex
