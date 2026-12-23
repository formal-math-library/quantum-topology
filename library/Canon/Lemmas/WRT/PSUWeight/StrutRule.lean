/-
The struts of a series of open diagrams under a radial map of polynomials.
-/
import Canon.Lemmas.Jacobi.TensorColours.Product
import Canon.Lemmas.WRT.GaussianShift.Moments

/-!
# The strut exponential under an orbit map

When a linear map of polynomials takes the squared lengths of the vectors of the colours to a
quadratic form in the weights, it takes the perturbation of a series of open diagrams to the
series times the exponential of that form.

## Main results

* `Jacobi.expQuadratic_mul_mk_orbit`
-/

noncomputable section

open Finset MvPolynomial FormalGauss

namespace Jacobi

variable {m : ℕ} {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  {f : ι → ι → ι → ℂ} (hf : IsStructureTensor f)

/-- The polynomial of the quadratic of a diagonal matrix. -/
theorem tensorPolynomial_quadratic_diagonal (v : Colour m → ℂ) :
    tensorPolynomial ℂ m hf
        ((2 : ℂ)⁻¹ • ∑ x, ∑ y, Matrix.diagonal v x y • colouredStrut ℂ x y) =
      ∑ x, C (v x / 2) * ∑ a, X (x, a) ^ 2 := by
  simp only [map_smul, map_sum, tensorPolynomial_colouredStrut, smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x (fun y _ hy => by simp [Matrix.diagonal_apply_ne' _ hy]) (by simp),
    Matrix.diagonal_apply_eq]
  simp only [smul_eq_C_mul, mul_sum, sq, div_eq_mul_inv, map_mul]
  exact sum_congr rfl fun a _ => by ring

/-- **The strut exponential leaves an orbit average as a Gaussian in the weights.** -/
theorem expQuadratic_mul_mk_orbit {Φ : MvPolynomial (Colour m × ι) ℂ →ₗ[ℂ] MvPolynomial σ ℂ}
    (g : Colour m → ℂ) (c : σ → ℂ)
    (hsq : ∀ h, Φ ((∑ x, C (-g x / 2) * ∑ a, X (x, a) ^ 2) * h) =
      (∑ s, C (1 / (2 * c s)) * X s ^ 2) * Φ h)
    (G : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))) :
    expQuadratic c *
        PowerSeries.mk (fun d => Φ (tensorPolynomial ℂ m hf (GradedCompletion.component _ d G))) =
      PowerSeries.mk fun d => Φ (tensorPolynomial ℂ m hf
        (GradedCompletion.component _ d (gaussianPerturbation (Matrix.diagonal g) G))) := by
  ext1 d
  have hneg : (-Matrix.diagonal g : Matrix (Colour m) (Colour m) ℂ) =
      Matrix.diagonal fun x => -g x := Matrix.diagonal_neg g
  have hpow : ∀ (i : ℕ) h, Φ ((∑ x, C (-g x / 2) * ∑ a, X (x, a) ^ 2) ^ i * h) =
      (∑ s, C (1 / (2 * c s)) * X s ^ 2) ^ i * Φ h := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro h; rw [pow_succ, mul_assoc, ih, hsq, pow_succ, mul_assoc]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, gaussianPerturbation,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [PowerSeries.coeff_mk, quadraticExp, GradedCompletion.component_exp_ofHomogeneous_one,
    tensorPolynomial_mul, map_smul, tensorPolynomial_pow, hneg,
    tensorPolynomial_quadratic_diagonal, smul_mul_assoc, map_smul, hpow, expQuadratic,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_C_mul,
    IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial σ ℂ), MvPolynomial.algebraMap_eq]
  simp only [one_div, map_inv₀, map_natCast]
  ring

end Jacobi

end
