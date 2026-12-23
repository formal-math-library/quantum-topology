/-
The moments of a Gaussian measure and integration by parts.
-/
import Canon.Lemmas.Plumbing.GaussianIntegral
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Moments of a Gaussian

For a positive definite matrix `A` the integral of a polynomial against `exp (-uᵀ A u)` is a
linear functional `L` with `L (u_a p) = ∑ b, (A⁻¹ a b / 2) L (∂_b p)`, by integration by parts.

## Main definitions

* `QuantisationTheory.BVBFV.GaussianSector.gaussianFunctional`: the functional.

## Main results

* `QuantisationTheory.BVBFV.GaussianSector.gaussianFunctional_X_mul`: the recursion of the moments.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory MvPolynomial Matrix

noncomputable section

namespace QuantisationTheory.BVBFV.GaussianSector

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

/-- A polynomial grows at most like a power of `1 + ‖u‖`. -/
theorem exists_abs_eval_le (p : MvPolynomial ι ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ u : ι → ℝ, |eval u p| ≤ C * (1 + ‖u‖) ^ N := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨|r|, 0, abs_nonneg r, fun u => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, N, hC, hp⟩ := hp
    obtain ⟨C', N', hC', hq⟩ := hq
    refine ⟨C + C', max N N', by positivity, fun u => ?_⟩
    rw [map_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((hp u).trans ?_) ((hq u).trans ?_))
    · gcongr
      · linarith [norm_nonneg u]
      · exact le_max_left _ _
    · gcongr
      · linarith [norm_nonneg u]
      · exact le_max_right _ _
  | mul_X p i hp =>
    obtain ⟨C, N, hC, hp⟩ := hp
    refine ⟨C, N + 1, hC, fun u => ?_⟩
    have hi : |u i| ≤ 1 + ‖u‖ := by
      linarith [(Real.norm_eq_abs _ ▸ norm_le_pi_norm u i : |u i| ≤ ‖u‖)]
    rw [map_mul, eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp u) hi (abs_nonneg _) (by positivity)

/-- A polynomial is integrable against the Gaussian. -/
theorem integrable_eval_mul_exp (hA : A.PosDef) (p : MvPolynomial ι ℝ) :
    Integrable fun u : ι → ℝ => eval u p * Real.exp (-(u ⬝ᵥ A *ᵥ u)) := by
  classical
  obtain ⟨C, N, hC, hp⟩ := exists_abs_eval_le p
  refine ((Plumbing.integrable_pow_mul_gauss hA 0 N).const_mul C).mono' ?_
    (Filter.Eventually.of_forall fun u => ?_)
  · exact ((continuous_eval p).mul (Real.continuous_exp.comp
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).neg))
      |>.aestronglyMeasurable
  · have hs : Plumbing.shiftPoint 0 u = fun v => (u v : ℂ) := by
      funext v; simp [Plumbing.shiftPoint]
    have hn : ‖fun v => (u v : ℂ)‖ = ‖u‖ := by
      simp [Pi.norm_def]
    rw [hs, hn, Plumbing.gauss, Plumbing.ofReal_dotProduct_mulVec, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.abs_exp, ← mul_assoc]
    gcongr
    exact hp u

/-- The derivative of the evaluation of a polynomial. -/
theorem hasFDerivAt_eval [DecidableEq ι] (p : MvPolynomial ι ℝ) (u : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ => eval x p)
      (∑ b, eval u (pderiv b p) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b)
      u := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using hasFDerivAt_const r u
  | add p q hp hq =>
    simpa only [map_add, add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    have h := hp.fun_mul (hasFDerivAt_apply i u)
    simp only [map_mul, eval_X]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, apply_ite (eval u),
      map_zero, mul_ite, mul_one, mul_zero, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      _root_.sum_apply, ContinuousLinearMap.proj_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun b _ => by ring)

/-- The quadratic form of a matrix as a polynomial. -/
def quadraticPolynomial (A : Matrix ι ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i, ∑ j, C (A i j) * (X i * X j)

/-- The polynomial of the quadratic form takes its values. -/
theorem eval_quadraticPolynomial (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    eval u (quadraticPolynomial A) = u ⬝ᵥ A *ᵥ u := by
  simp [quadraticPolynomial, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]

/-- The derivative of the quadratic form of a symmetric matrix. -/
theorem eval_pderiv_quadraticPolynomial [DecidableEq ι] (hA : A.IsSymm) (a : ι) (u : ι → ℝ) :
    eval u (pderiv a (quadraticPolynomial A)) = 2 * (A *ᵥ u) a := by
  simp only [quadraticPolynomial, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul,
    map_add, pderiv_X, eval_C, eval_X, Pi.single_apply, apply_ite (eval u), map_one, map_zero,
    mul_add, Finset.sum_add_distrib]
  simp [mulVec, dotProduct, hA.apply, two_mul]

/-- **The integral of a polynomial against the Gaussian**, as a linear functional. -/
def gaussianFunctional (hA : A.PosDef) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ u : ι → ℝ, eval u p * Real.exp (-(u ⬝ᵥ A *ᵥ u))
  map_add' p q := by
    simp only [map_add, add_mul]
    exact integral_add (integrable_eval_mul_exp hA p) (integrable_eval_mul_exp hA q)
  map_smul' r p := by
    simp only [smul_eval, mul_assoc, integral_const_mul, RingHom.id_apply, smul_eq_mul]

/-- The value of the functional. -/
theorem gaussianFunctional_apply (hA : A.PosDef) (p : MvPolynomial ι ℝ) :
    gaussianFunctional hA p = ∫ u : ι → ℝ, eval u p * Real.exp (-(u ⬝ᵥ A *ᵥ u)) :=
  rfl

/-- Integration by parts in a coordinate direction. -/
theorem sum_mul_gaussianFunctional [DecidableEq ι] (hA : A.PosDef) (a : ι)
    (p : MvPolynomial ι ℝ) :
    2 * ∑ c, A a c * gaussianFunctional hA (X c * p) = gaussianFunctional hA (pderiv a p) := by
  have hsymm : A.IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
  have hf : ∀ u : ι → ℝ, fderiv ℝ (fun x : ι → ℝ => eval x p) u (Pi.single a 1) =
      eval u (pderiv a p) := fun u => by
    rw [(hasFDerivAt_eval p u).fderiv]
    simp [Pi.single_apply]
  have hd : ∀ u : ι → ℝ, HasFDerivAt (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ A *ᵥ x)))
      (Real.exp (-(u ⬝ᵥ A *ᵥ u)) • -∑ b, eval u (pderiv b (quadraticPolynomial A)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b) u := fun u => by
    have h := (hasFDerivAt_eval (quadraticPolynomial A) u).fun_neg.exp
    simpa only [eval_quadraticPolynomial] using h
  have hg : ∀ u : ι → ℝ, eval u p *
      fderiv ℝ (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ A *ᵥ x))) u (Pi.single a 1) =
      -(eval u (∑ c, C (2 * A a c) * (X c * p)) * Real.exp (-(u ⬝ᵥ A *ᵥ u))) := fun u => by
    rw [(hd u).fderiv]
    simp only [_root_.smul_apply, _root_.neg_apply, smul_eq_mul, _root_.sum_apply, ContinuousLinearMap.proj_apply,
      eval_pderiv_quadraticPolynomial hsymm, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sum, map_mul, eval_C, eval_X]
    simp only [mulVec, dotProduct]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_inj]
    exact Finset.sum_congr rfl fun c _ => by ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x : ι → ℝ => eval x p) (g := fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ A *ᵥ x)))
    (v := Pi.single a (1 : ℝ)) (by simp only [hf]; exact integrable_eval_mul_exp hA _)
    (by simp only [hg]; exact (integrable_eval_mul_exp hA _).neg)
    (integrable_eval_mul_exp hA p) (fun u _ => (hasFDerivAt_eval p u).differentiableAt)
    (fun u _ => (hd u).differentiableAt)
  simp only [hg, hf, integral_neg, neg_inj, ← gaussianFunctional_apply hA] at key
  rw [← key, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_assoc]

/-- **The recursion of the moments.** -/
theorem gaussianFunctional_X_mul [DecidableEq ι] (hA : A.PosDef) (a : ι) (p : MvPolynomial ι ℝ) :
    gaussianFunctional hA (X a * p) =
      ∑ b, (A⁻¹ a b / 2) * gaussianFunctional hA (pderiv b p) := by
  set v : ι → ℝ := fun c => gaussianFunctional hA (X c * p) with hv
  set w : ι → ℝ := fun b => gaussianFunctional hA (pderiv b p) with hw
  have h : A *ᵥ v = (2 : ℝ)⁻¹ • w := funext fun b => by
    rw [Pi.smul_apply, smul_eq_mul, hw]
    dsimp only
    rw [← sum_mul_gaussianFunctional hA b p, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
    rfl
  have h' : v = A⁻¹ *ᵥ ((2 : ℝ)⁻¹ • w) := by
    rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.det_pos.ne'.isUnit, one_mulVec]
  calc gaussianFunctional hA (X a * p) = v a := rfl
    _ = ∑ b, (A⁻¹ a b / 2) * gaussianFunctional hA (pderiv b p) := by
      rw [h']
      exact Finset.sum_congr rfl fun b _ => by simp [hw]; ring

end QuantisationTheory.BVBFV.GaussianSector

end
