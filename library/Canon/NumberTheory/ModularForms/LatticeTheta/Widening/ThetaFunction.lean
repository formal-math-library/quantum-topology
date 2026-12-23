import Canon.NumberTheory.ModularForms.LatticeTheta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

open Complex
open scoped Real TensorProduct

noncomputable section

namespace LatticeThetaWidening.ThetaFunction

/-- Fact (1): the theta function of `ℤ` with the odd form `⟨x, y⟩ = xy`, at
`w ⊗ 1 ∈ ℂ ⊗ ℤ`, is Jacobi's `θ(w, τ) = Σ_{n ∈ ℤ} e^{πin²τ + 2πinw}`, for every `w` and `τ`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296), pdf p. 14.
Catalogue: ht-def-theta-function-of-a-lattice. -/
theorem thetaFunction_mul (w τ : ℂ) :
    LinearMap.BilinForm.thetaFunction (LinearMap.mul ℤ ℤ) (w ⊗ₜ 1) τ = jacobiTheta₂ w τ := by
  simp only [LinearMap.BilinForm.thetaFunction, jacobiTheta₂, jacobiTheta₂_term,
    LinearMap.BilinForm.baseChange_tmul, LinearMap.mul_apply']
  refine tsum_congr fun n => ?_
  congr 1
  simp [zsmul_eq_mul]
  ring

/-- Fact (2), at the same instance: `ℤ` with `⟨x, y⟩ = xy` is not a positive definite, even
unimodular lattice, since `⟨1, 1⟩ = 1` is odd: the source's standing hypothesis fails.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296), pdf p. 14.
Catalogue: ht-def-theta-function-of-a-lattice. -/
theorem not_isPosDefEvenUnimodular_mul :
    ¬ LinearMap.BilinForm.IsPosDefEvenUnimodular (LinearMap.mul ℤ ℤ) := fun h =>
  absurd (h.even 1) (by simp)

end LatticeThetaWidening.ThetaFunction
