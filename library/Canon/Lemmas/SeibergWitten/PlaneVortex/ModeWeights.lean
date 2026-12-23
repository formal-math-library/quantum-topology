/-
The zero modes of a vortex under rotations.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.PolynomialMode
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The zero modes of a vortex under rotations

The vortices with a zero at the origin only are invariant under rotations up to a change of gauge.
The rotations act on their zero modes with different weights.

## Main results

* `SeibergWitten.PlaneVortex.polynomialMode_comp_mul`: the variations under rotations.
* `SeibergWitten.PlaneVortex.IsVortex.exists_basis_zeroModes_pow`: the weights.
-/

open Complex Polynomial StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {u : ℂ → ℂ} {P Q R S : ℂ[X]} {a c z : ℂ}

/-- The derivatives of the potential under rotations. -/
private theorem lineDerivPotential_comp_mul (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree)
    (hQ : Q.Monic) (hS : S.degree < Q.degree) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hPQ : ∀ z, Q.eval z = a * P.eval (c * z)) (hRS : ∀ z, S.eval z = a * R.eval (c * z)) (z : ℂ) :
    lineDerivPotential κ Q S z = lineDerivPotential κ P R (c * z) := by
  refine congrArg (fun f => deriv f 0) (funext fun t : ℝ => potential_eq_comp_mul hκ
    (monic_add_C_mul hP hR t).1 (monic_add_C_mul hQ hS t).1 ha hc (fun z => ?_) z)
  rw [eval_add, eval_add, eval_mul, eval_mul, eval_C, eval_C, hPQ, hRS]
  ring

/-- The variations under rotations. -/
theorem polynomialMode_comp_mul (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree)
    (hQ : Q.Monic) (hS : S.degree < Q.degree) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hPQ : ∀ z, Q.eval z = a * P.eval (c * z)) (hRS : ∀ z, S.eval z = a * R.eval (c * z))
    (hu : ∀ z, u (c * z) = u z) (z : ℂ) :
    polynomialMode κ u P R (c * z) 0 = c * polynomialMode κ u Q S z 0 ∧
      a * polynomialMode κ u P R (c * z) 1 = polynomialMode κ u Q S z 1 := by
  have h1 (z : ℂ) : variation κ Q S z = variation κ P R (c * z) := by
    rw [variation, variation, lineDerivPotential_comp_mul hκ hP hR hQ hS ha hc hPQ hRS,
      lineDerivPotential_comp_mul hκ hP ((degree_C_mul I_ne_zero).trans_lt hR) hQ
        ((degree_C_mul I_ne_zero).trans_lt hS) ha hc hPQ fun z => ?_]
    rw [eval_mul, eval_mul, eval_C, eval_C, hRS]
    exact mul_left_comm _ _ _
  constructor
  · have h2 := (wirtinger_comp_mul_left
      ((contDiff_variation hκ hP hR).differentiable (by simp) (c * z))).2.2
    have h3 : c * conj c = 1 := by rw [mul_conj', hc, ofReal_one, one_pow]
    change 2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) (c * z) =
      c * (2 / (I * √(2 * κ)) * wirtingerBar (variation κ Q S) z)
    rw [funext h1, h2]
    linear_combination -(2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) (c * z)) * h3
  · change a * ((R.eval (c * z) + P.eval (c * z) * variation κ P R (c * z)) * exp (u (c * z))) =
      (S.eval z + Q.eval z * variation κ Q S z) * exp (u z)
    rw [h1, hPQ, hRS, hu]
    ring

/-- A function with a weight under rotations. -/
private theorem fderiv_apply_I_mul {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) {k : ℂ}
    (h : ∀ t : ℝ, f (exp (t * I) * z) = exp (t * k) * f z) : fderiv ℝ f z (I * z) = k * f z := by
  have h1 (k : ℂ) : HasDerivAt (fun t : ℝ => exp (t * k)) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const k).cexp
  have h2 : HasDerivAt (fun t : ℝ => f (exp (t * I) * z)) (fderiv ℝ f z (I * z)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hf.hasFDerivAt ((h1 I).mul_const z) (by simp)
  rw [funext h] at h2
  exact h2.unique ((h1 k).mul_const (f z))

/-- **The zero modes of a vortex with one zero** have the weights `1 - m, …, 0` and `0, …, m - 1`
under rotations. -/
theorem IsVortex.exists_basis_zeroModes_pow {m : ℕ} {g : ℂ → ℝ} (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z)) :
    ∃ b : Module.Basis (Fin m) ℂ (zeroModes κ (realConnection g) fun z => z ^ m * Real.exp (g z)),
      ∀ j z, fderiv ℝ (fun w => (b j).1 w 0) z (I * z) = I * (j + 1 - m) * (b j).1 z 0 ∧
        fderiv ℝ (fun w => (b j).1 w 1) z (I * z) = I * j * (b j).1 z 1 := by
  have hP : (X ^ m : ℂ[X]).Monic := monic_X_pow m
  have hα (z : ℂ) : z ^ m * (Real.exp (g z) : ℂ) = (X ^ m : ℂ[X]).eval z * exp (g z) := by simp
  have hu : ContDiff ℝ ∞ fun z => (g z : ℂ) := ofRealCLM.contDiff.comp hg
  have hgc {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) : g (c * z) = g z := by
    have h1 := potential_eq hκ hP hg (by simpa using h)
    rw [← h1]
    refine (potential_eq_comp_mul hκ hP hP (a := conj c ^ m) (by simp [hc]) hc (fun z => ?_) z).symm
    simp only [eval_pow, eval_X]
    rw [← mul_pow, ← mul_assoc, conj_mul', hc, ofReal_one, one_pow, one_mul]
  obtain ⟨b, hb⟩ := h.exists_basis_polynomialMode hκ hP hu hα
  refine ⟨b.reindex (finCongr (natDegree_X_pow m)), fun j z => ?_⟩
  have hR : (X ^ (j : ℕ) : ℂ[X]).degree < (X ^ m : ℂ[X]).degree := by
    rw [degree_X_pow, degree_X_pow]
    exact_mod_cast j.2
  have hd := contDiff_polynomialMode hκ hP hR hu
  rw [Module.Basis.reindex_apply, hb]
  change fderiv ℝ (fun w => polynomialMode κ (fun z => (g z : ℂ)) (X ^ m) (X ^ (j : ℕ)) w 0) z _ =
    _ * polynomialMode κ (fun z => (g z : ℂ)) (X ^ m) (X ^ (j : ℕ)) z 0 ∧
    fderiv ℝ (fun w => polynomialMode κ (fun z => (g z : ℂ)) (X ^ m) (X ^ (j : ℕ)) w 1) z _ =
    _ * polynomialMode κ (fun z => (g z : ℂ)) (X ^ m) (X ^ (j : ℕ)) z 1
  have he (t : ℝ) : conj (exp (t * I)) = exp (-(t * I)) := by rw [← exp_conj]; simp
  have h1 (t : ℝ) := polynomialMode_comp_mul (c := exp (t * I)) (a := conj (exp (t * I)) ^ m)
    (S := (conj (exp (t * I)) ^ m * exp (t * I) ^ (j : ℕ)) • X ^ (j : ℕ)) (u := fun z => g z)
    hκ hP hR hP ((degree_smul_le _ _).trans_lt hR) (by simp [norm_exp_ofReal_mul_I])
    (norm_exp_ofReal_mul_I t) (fun z => ?_) (fun z => ?_)
    (fun z => by rw [hgc (norm_exp_ofReal_mul_I t)]) z
  · simp only [h.polynomialMode_smul hκ hP hu hα hR, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
      he] at h1
    constructor
    · refine fderiv_apply_I_mul ((contDiff_apply hd 0).differentiable (by simp) z) fun t => ?_
      refine (h1 t).1.trans ?_
      rw [← mul_assoc, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
      congr 2
      ring
    · refine fderiv_apply_I_mul ((contDiff_apply hd 1).differentiable (by simp) z) fun t => ?_
      refine mul_left_cancel₀ (pow_ne_zero m (exp_ne_zero (-(t * I)))) ((h1 t).2.trans ?_)
      rw [mul_assoc, ← exp_nat_mul _ j, mul_left_comm (j : ℂ), mul_comm (j : ℂ)]
  · simp only [eval_pow, eval_X, ← mul_pow, ← mul_assoc, conj_mul', norm_exp_ofReal_mul_I]
    simp
  · simp only [eval_smul, eval_pow, eval_X, mul_pow, smul_eq_mul, mul_assoc]

end SeibergWitten.PlaneVortex
