/-
The formal adjoint of the linearised vortex equation.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# The formal adjoint

The linearised vortex equation and its formal adjoint are adjoint for pairs of functions of which
one has compact support. At a vortex the square of the formal adjoint is a sum of squares and a
derivative.

## Main results

* `SeibergWitten.PlaneVortex.integral_inner_linearised`: integration by parts.
* `SeibergWitten.PlaneVortex.IsVortex.integral_norm_adjointLinearised`: the formula of Weitzenböck.
-/

open Complex MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The components of a smooth pair of functions are smooth. -/
theorem contDiff_apply {n : ℕ∞ω} (hx : ContDiff ℝ n x) (i : Fin 2) : ContDiff ℝ n fun z => x z i :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hx

/-- A pair of smooth functions is smooth. -/
theorem contDiff_pair {n : ℕ∞ω} {f g : ℂ → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun z => (!₂[f z, g z] : EuclideanSpace ℂ (Fin 2)) := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff).comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> assumption

/-- The operators of a smooth connection take smooth functions to smooth functions. -/
theorem contDiff_dbar {η : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (dbar q η) ∧ ContDiff ℝ ∞ (del q η) :=
  ⟨(contDiff_const.mul (contDiff_wirtinger hη).2).sub ((contDiff_const.mul hq).mul hη),
    (contDiff_const.mul (contDiff_wirtinger hη).1).sub
      ((contDiff_const.mul (conjCLE.contDiff.comp hq)).mul hη)⟩

/-- The linearised vortex equation takes smooth pairs to smooth pairs. -/
theorem contDiff_linearised (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (linearised κ q α x) :=
  contDiff_pair
    ((contDiff_const.mul (contDiff_wirtinger (contDiff_apply hx 0)).1).add
      ((contDiff_const.mul (conjCLE.contDiff.comp hα)).mul (contDiff_apply hx 1)))
    ((contDiff_dbar hq (contDiff_apply hx 1)).1.sub
      ((contDiff_const.mul hα).mul (contDiff_apply hx 0)))

/-- The formal adjoint takes smooth pairs to smooth pairs. -/
theorem contDiff_adjointLinearised (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (adjointLinearised κ q α y) :=
  contDiff_pair
    ((contDiff_const.mul (contDiff_wirtinger (contDiff_apply hy 0)).2).neg.add
      ((contDiff_const.mul (conjCLE.contDiff.comp hα)).mul (contDiff_apply hy 1)))
    ((contDiff_dbar hq (contDiff_apply hy 1)).2.neg.sub
      ((contDiff_const.mul hα).mul (contDiff_apply hy 0)))

/-- The components of a pair with compact support have compact support. -/
theorem hasCompactSupport_apply (hx : HasCompactSupport x) (i : Fin 2) :
    HasCompactSupport fun z => x z i :=
  hx.comp_left (g := fun v : EuclideanSpace ℂ (Fin 2) => v i) rfl

/-- The formal adjoint keeps compact support. -/
theorem hasCompactSupport_adjointLinearised (hy : HasCompactSupport y) :
    HasCompactSupport (adjointLinearised κ q α y) := by
  refine hy.mono' fun z hz => by_contra fun h => hz ?_
  have h' (i : Fin 2) : z ∉ tsupport fun w => y w i := fun h' =>
    h (closure_mono (fun w (hw : y w i ≠ 0) (hw' : y w = 0) => hw (by rw [hw']; rfl)) h')
  have h0 (i : Fin 2) : y z i = 0 := by rw [image_eq_zero_of_notMem_tsupport h]; rfl
  simp [adjointLinearised, del, h0, (wirtinger_of_notMem_tsupport (h' 0)).2,
    (wirtinger_of_notMem_tsupport (h' 1)).1]

/-- At each point the two sides of the equation of the formal adjoint differ by derivatives of
products. -/
theorem inner_linearised (κ : ℝ) (q α : ℂ → ℂ) {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (hy : DifferentiableAt ℝ y z) :
    inner ℂ (linearised κ q α x z) (y z) = inner ℂ (x z) (adjointLinearised κ q α y z) +
      (2 * wirtingerBar (fun w => conj (x w 0) * y w 0) z +
        2 * wirtinger (fun w => conj (x w 1) * y w 1) z) := by
  have h {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : DifferentiableAt ℝ x z) (i : Fin 2) :
      DifferentiableAt ℝ (fun w => x w i) z :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).differentiableAt.comp z hx
  have hc (i : Fin 2) : DifferentiableAt ℝ (fun w => conj (x w i)) z :=
    conjCLE.differentiableAt.comp z (h hx i)
  rw [(wirtinger_mul (hc 0) (h hy 0)).2, (wirtinger_mul (hc 1) (h hy 1)).1,
    (wirtinger_conj (h hx 0)).2, (wirtinger_conj (h hx 1)).1]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, linearised, adjointLinearised,
    dbar, del, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, conj_I,
    conj_ofReal, Complex.conj_ofNat, conj_conj]
  ring

/-- **The formal adjoint** of the linearised vortex equation. -/
theorem integral_inner_linearised (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hc : HasCompactSupport x ∨ HasCompactSupport y) :
    ∫ z, inner ℂ (linearised κ q α x z) (y z) =
      ∫ z, inner ℂ (x z) (adjointLinearised κ q α y z) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ fun z => conj (x z i : ℂ) * y z i :=
    (conjCLE.contDiff.comp (contDiff_apply hx i)).mul (contDiff_apply hy i)
  have h' (i : Fin 2) : HasCompactSupport fun z => conj (x z i : ℂ) * y z i :=
    hc.elim (fun hc => ((hasCompactSupport_apply hc i).comp_left (map_zero conj)).mul_right)
      fun hc => (hasCompactSupport_apply hc i).mul_left
  have hi : Integrable fun z => inner ℂ (x z) (adjointLinearised κ q α y z) := by
    refine (hx.continuous.inner (𝕜 := ℂ)
      (contDiff_adjointLinearised hq hα hy).continuous).integrable_of_hasCompactSupport ?_
    refine hc.elim (fun hc => hc.mono fun z hz hz' => hz ?_) fun hc =>
      (hasCompactSupport_adjointLinearised (κ := κ) (q := q) (α := α) hc).mono fun z hz hz' => hz ?_
    · simp [hz']
    · simp [hz']
  have h₀ := ((contDiff_wirtinger (h 0)).2.continuous.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_wirtinger (h' 0)).2).const_mul 2
  have h₁ := ((contDiff_wirtinger (h 1)).1.continuous.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_wirtinger (h' 1)).1).const_mul 2
  simp only [fun z => inner_linearised κ q α (hx.differentiable (by simp) z)
    (hy.differentiable (by simp) z)]
  rw [integral_add hi (h₀.fun_add h₁), integral_add h₀ h₁, integral_const_mul, integral_const_mul,
    (integral_wirtinger_eq_zero ((h 0).of_le (by simp)) (h' 0)).2,
    (integral_wirtinger_eq_zero ((h 1).of_le (by simp)) (h' 1)).1, mul_zero, add_zero, add_zero]

/-- At each point the square of the formal adjoint at a vortex is a sum of squares and a derivative
of a product. -/
theorem IsVortex.norm_adjointLinearised (h : IsVortex κ q α) (hκ : 0 ≤ κ) {z : ℂ}
    (hy : DifferentiableAt ℝ y z) :
    ‖adjointLinearised κ q α y z‖ ^ 2 =
      ‖2 * wirtingerBar (fun w => y w 0) z‖ ^ 2 + 2 * κ * ‖α z‖ ^ 2 * ‖y z 0‖ ^ 2 +
        ‖del q (fun w => y w 1) z‖ ^ 2 + 2 * κ * ‖α z‖ ^ 2 * ‖y z 1‖ ^ 2 +
        (2 * √(2 * κ) * I * (2 * wirtingerBar (fun w => α w * (y w 0 * conj (y w 1))) z)).re := by
  have hy' (i : Fin 2) : DifferentiableAt ℝ (fun w => y w i) z :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).differentiableAt.comp z hy
  have hc : DifferentiableAt ℝ (fun w => conj (y w 1)) z := conjCLE.differentiableAt.comp z (hy' 1)
  have hα : DifferentiableAt ℝ α z := h.contDiff_section.differentiable (by simp) z
  have hα' : 2 * wirtingerBar α z = I * q z * α z := sub_eq_zero.1 (h.dbar_eq_zero z)
  rw [(wirtinger_mul hα ((hy' 0).fun_mul hc)).2, (wirtinger_mul (hy' 0) hc).2,
    (wirtinger_conj (hy' 1)).2]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, adjointLinearised, Matrix.cons_val_zero,
    Matrix.cons_val_one, del]
  generalize wirtingerBar (fun w => y w 0) z = a
  generalize wirtinger (fun w => y w 1) z = b
  generalize y z 0 = y₀
  generalize y z 1 = y₁
  rw [mul_add, ← mul_assoc (2 : ℂ) (wirtingerBar α z), hα']
  have hs : √(2 * κ) * √(2 * κ) = 2 * κ := Real.mul_self_sqrt (by positivity)
  generalize √(2 * κ) = s at *
  generalize α z = α₀ at *
  generalize q z = q₀ at *
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, neg_re, neg_im, mul_re,
    mul_im, I_re, I_im, ofReal_re, ofReal_im, conj_re, conj_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination ((α₀.re ^ 2 + α₀.im ^ 2) *
    (y₁.re ^ 2 + y₁.im ^ 2 + y₀.re ^ 2 + y₀.im ^ 2)) * hs

/-- **The formula of Weitzenböck** for the formal adjoint at a vortex. -/
theorem IsVortex.integral_norm_adjointLinearised (h : IsVortex κ q α) (hκ : 0 ≤ κ)
    {y : ℂ → EuclideanSpace ℂ (Fin 2)} (hy : ContDiff ℝ ∞ y) (hc : HasCompactSupport y) :
    ∫ z, ‖adjointLinearised κ q α y z‖ ^ 2 =
      ∫ z, (‖2 * wirtingerBar (fun w => y w 0) z‖ ^ 2 + 2 * κ * ‖α z‖ ^ 2 * ‖y z 0‖ ^ 2 +
        ‖del q (fun w => y w 1) z‖ ^ 2 + 2 * κ * ‖α z‖ ^ 2 * ‖y z 1‖ ^ 2) := by
  have hF : ContDiff ℝ ∞ fun w => α w * (y w 0 * conj (y w 1 : ℂ)) :=
    h.contDiff_section.mul ((contDiff_apply hy 0).mul (conjCLE.contDiff.comp (contDiff_apply hy 1)))
  have hF' : HasCompactSupport fun w => α w * (y w 0 * conj (y w 1 : ℂ)) :=
    (hasCompactSupport_apply hc 0).mul_right.mul_left
  set D := wirtingerBar fun w => α w * (y w 0 * conj (y w 1 : ℂ)) with hD
  have hi : Integrable fun z => 2 * √(2 * κ) * I * (2 * D z) :=
    (((contDiff_wirtinger hF).2.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hF').2).const_mul 2).const_mul (2 * √(2 * κ) * I)
  have h₀ : ∫ z, (2 * √(2 * κ) * I * (2 * D z)).re = 0 := by
    refine (reCLM.integral_comp_comm hi).trans ?_
    rw [integral_const_mul, integral_const_mul,
      (integral_wirtinger_eq_zero (hF.of_le (by simp)) hF').2, mul_zero, mul_zero, map_zero]
  have h₁ : Integrable fun z => (2 * √(2 * κ) * I * (2 * D z)).re := reCLM.integrable_comp hi
  have hs : Continuous (adjointLinearised κ q α y) :=
    (contDiff_adjointLinearised h.contDiff_connection h.contDiff_section hy).continuous
  have hs' : HasCompactSupport (adjointLinearised κ q α y) := hasCompactSupport_adjointLinearised hc
  have hi' : Integrable fun z => ‖adjointLinearised κ q α y z‖ ^ 2 :=
    (hs.norm.pow 2).integrable_of_hasCompactSupport
      (hs'.mono fun z hz hz' => hz (by
        change ‖adjointLinearised κ q α y z‖ ^ 2 = 0
        rw [hz', norm_zero, zero_pow two_ne_zero]))
  have h₂ := integral_sub hi' h₁
  rw [h₀, sub_zero] at h₂
  rw [← h₂]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact sub_eq_iff_eq_add.2 (h.norm_adjointLinearised hκ (hy.differentiable (by simp) z))

end SeibergWitten.PlaneVortex
