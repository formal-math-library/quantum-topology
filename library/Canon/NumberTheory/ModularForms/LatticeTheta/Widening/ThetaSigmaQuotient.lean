import Canon.NumberTheory.ModularForms.LatticeTheta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

open Complex
open scoped Real TensorProduct

noncomputable section

namespace LatticeThetaWidening.ThetaSigmaQuotient

/-- Fact (1): for `ℤ` with the odd form `⟨x, y⟩ = xy` and `μ = 1`
(`⟨μ, μ⟩ = 1`), `φ_μ(z, τ) = θ(z, τ) / σ(z, τ)` with `θ = jacobiTheta₂`, for every `z`, `τ`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, unnumbered (p. 298).
Catalogue: ht-con-the-function-z-attached-to-a-lattice-vector. -/
theorem thetaSigmaQuotient_mul_one (z τ : ℂ) :
    LinearMap.BilinForm.thetaSigmaQuotient (LinearMap.mul ℤ ℤ) 1 z τ =
      jacobiTheta₂ z τ / weierstrassSigma z τ := by
  have hθ : LinearMap.BilinForm.thetaFunction (LinearMap.mul ℤ ℤ) (z ⊗ₜ 1) τ =
      jacobiTheta₂ z τ := by
    simp only [LinearMap.BilinForm.thetaFunction, jacobiTheta₂, jacobiTheta₂_term,
      LinearMap.BilinForm.baseChange_tmul, LinearMap.mul_apply']
    refine tsum_congr fun n => ?_
    congr 1
    simp [zsmul_eq_mul]
    ring
  rw [LinearMap.BilinForm.thetaSigmaQuotient, hθ, LinearMap.mul_apply', mul_one, zpow_one]

/-- Fact (2), at the same instance: `ℤ` with `⟨x, y⟩ = xy` is not a positive definite, even
unimodular lattice, since `⟨1, 1⟩ = 1` is odd: the source's standing hypothesis fails.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3, unnumbered (p. 296).
Catalogue: ht-con-the-function-z-attached-to-a-lattice-vector. -/
theorem not_isPosDefEvenUnimodular_mul :
    ¬ LinearMap.BilinForm.IsPosDefEvenUnimodular (LinearMap.mul ℤ ℤ) := fun h =>
  absurd (h.even 1) (by simp)

end LatticeThetaWidening.ThetaSigmaQuotient
