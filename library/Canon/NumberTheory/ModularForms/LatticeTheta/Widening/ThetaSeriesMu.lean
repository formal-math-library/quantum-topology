import Canon.NumberTheory.ModularForms.LatticeTheta

open Complex
open scoped Real

noncomputable section

namespace LatticeThetaWidening.ThetaSeriesMu

/-- Fact (1): for `ℤ` with the odd form `⟨x, y⟩ = xy` and `μ = 1`,
`θ_μ(τ) = Σ_{n ∈ ℤ} e^{πin²τ} (n²/2 + Σ_{k ≥ 1} qᵏ/(1 − qᵏ)²)` with `q = e^{2πiτ}`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, (5.16), pdf p. 16.
Catalogue: ht-def-the-series. -/
theorem thetaSeriesMu_mul_one (τ : ℂ) :
    LinearMap.BilinForm.thetaSeriesMu (LinearMap.mul ℤ ℤ) 1 τ =
      ∑' n : ℤ, Complex.exp (π * I * (n : ℂ) ^ 2 * τ) *
        ((n : ℂ) ^ 2 / 2 + ∑' k : ℕ, Complex.exp (2 * π * I * τ) ^ (k + 1) /
          (1 - Complex.exp (2 * π * I * τ) ^ (k + 1)) ^ 2) := by
  simp only [LinearMap.BilinForm.thetaSeriesMu, LinearMap.mul_apply']
  refine tsum_congr fun n => ?_
  push_cast
  ring_nf

/-- Fact (2), at the same instance: `ℤ` with `⟨x, y⟩ = xy` is not a positive definite, even
unimodular lattice, since `⟨1, 1⟩ = 1` is odd: the source's standing hypothesis fails.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296), pdf p. 14.
Catalogue: ht-def-the-series. -/
theorem not_isPosDefEvenUnimodular_mul :
    ¬ LinearMap.BilinForm.IsPosDefEvenUnimodular (LinearMap.mul ℤ ℤ) := fun h =>
  absurd (h.even 1) (by simp)

end LatticeThetaWidening.ThetaSeriesMu
