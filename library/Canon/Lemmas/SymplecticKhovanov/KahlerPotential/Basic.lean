import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Levi
import Canon.SymplecticKhovanov.Invariant.KahlerPotential

/-!
# The form of a Kähler potential

The two-form `-ddᶜΦ` in second derivatives of `Φ`, its relation to the Levi form and its value for
the flat potential `‖y‖² / 4`.

## Main results

* `KahlerPotential.kahlerForm_eq`
* `KahlerPotential.kahlerForm_self_smul_I`
* `KahlerPotential.kahlerForm_flat`, `KahlerPotential.liouvilleForm_flat`
-/

open EmbeddedKahler
open scoped ContDiff InnerProductSpace

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {y v w : E}

/-- The one-form in an argument of a direction, differentiated. -/
theorem fderiv_liouvilleForm (hΦ : ContDiff ℝ 2 Φ) :
    fderiv ℝ (fun z => liouvilleForm Φ z w) y v = -fderiv ℝ (fderiv ℝ Φ) y v (Complex.I • w) := by
  have h : DifferentiableAt ℝ (fderiv ℝ Φ) y :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) y
  have h' : HasFDerivAt (fun z => liouvilleForm Φ z w) _ y :=
    (h.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • w) y)).neg
  rw [h'.fderiv]
  simp

/-- **The form in second derivatives.** -/
theorem kahlerForm_eq (hΦ : ContDiff ℝ 2 Φ) : kahlerForm Φ y v w =
    fderiv ℝ (fderiv ℝ Φ) y w (Complex.I • v) - fderiv ℝ (fderiv ℝ Φ) y v (Complex.I • w) := by
  rw [kahlerForm, fderiv_liouvilleForm hΦ, fderiv_liouvilleForm hΦ]
  ring

/-- On `v` and `i v` the form is the Levi form. -/
theorem kahlerForm_self_smul_I (hΦ : ContDiff ℝ 2 Φ) :
    kahlerForm Φ y v (Complex.I • v) = SeidelSmith.levi Φ y v := by
  rw [kahlerForm_eq hΦ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, SeidelSmith.levi]
  ring

theorem kahlerForm_swap : kahlerForm Φ y v w = -kahlerForm Φ y w v :=
  (neg_sub _ _).symm

/-- The form does not change if both vectors are multiplied by `i`. -/
theorem kahlerForm_smul_I (hΦ : ContDiff ℝ 2 Φ) :
    kahlerForm Φ y (Complex.I • v) (Complex.I • w) = kahlerForm Φ y v w := by
  have h : IsSymmSndFDerivAt ℝ Φ y := hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [kahlerForm_eq hΦ, kahlerForm_eq hΦ, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_one_smul, map_neg, map_neg, h.eq w, h.eq v]
  ring

/-- The one-form of the flat potential. -/
theorem liouvilleForm_flat :
    liouvilleForm (fun z : E => ‖z‖ ^ 2 / 4) y v = EmbeddedKahler.liouvilleForm y v := by
  let := InnerProductSpace.complexToReal (G := E)
  have h : HasFDerivAt (fun z : E => ‖z‖ ^ 2 / 4) ((4 : ℝ)⁻¹ • 2 • innerSL ℝ y) y := by
    simpa only [div_eq_inv_mul] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (4 : ℝ)⁻¹
  rw [liouvilleForm, h.fderiv, EmbeddedKahler.liouvilleForm, symplecticForm]
  simp [real_inner_eq_re_inner ℂ, inner_smul_right]
  ring

/-- **The form of the flat potential** is the flat one. -/
theorem kahlerForm_flat : kahlerForm (fun z : E => ‖z‖ ^ 2 / 4) y v w = symplecticForm v w := by
  have h : ∀ v w : E, fderiv ℝ (fun z : E => liouvilleForm (fun z : E => ‖z‖ ^ 2 / 4) z w) y v =
      symplecticForm v w / 2 := fun v w => by
    let L : E →L[ℝ] ℝ := (2 : ℝ)⁻¹ • Complex.imCLM.comp
      ((isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).toContinuousLinearMap.flip w)
    have h1 : (fun z : E => liouvilleForm (fun z : E => ‖z‖ ^ 2 / 4) z w) = L := funext fun z => by
      rw [liouvilleForm_flat, EmbeddedKahler.liouvilleForm, symplecticForm, div_eq_inv_mul]
      rfl
    rw [h1, L.fderiv, symplecticForm, div_eq_inv_mul]
    rfl
  rw [kahlerForm, h, h, symplecticForm, symplecticForm, ← inner_conj_symm w v, Complex.conj_im]
  ring

/-- The flat potential is a Kähler potential. -/
theorem isKahlerPotential_flat : IsKahlerPotential fun z : E => ‖z‖ ^ 2 / 4 where
  contDiff := (contDiff_norm_sq ℂ).div_const 4
  pos y v hv := by
    rw [kahlerForm_flat, symplecticForm, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have := norm_pos_iff.2 hv
    simpa [← Complex.ofReal_pow] using pow_pos this 2

end KahlerPotential
