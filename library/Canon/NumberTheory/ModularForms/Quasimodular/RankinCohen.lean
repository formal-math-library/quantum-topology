import Canon.NumberTheory.ModularForms.LevelOne.Miller
import Canon.NumberTheory.ModularForms.Quasimodular
import Canon.NumberTheory.ModularForms.Hypergeometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Derivation.MapCoeffs

noncomputable section

open UpperHalfPlane hiding I
open Complex Polynomial
open scoped Real MatrixGroups ContDiff Differential

namespace ModularForm

/-- The `n`-th Rankin–Cohen bracket of `f` (weight `k`) and `g` (weight `l`), for complex weights
`k l : ℂ`, `[f, g]_n = Σ_{r+s=n} (−1)ʳ C(k+n−1, s) C(l+n−1, r) Dʳf Dˢg`, with `D = (2πi)⁻¹ d/dz`
and `C` the generalised binomial coefficient over `ℂ`.
See more: zagier-elliptic-modular-forms-123, §5.2, unnumbered (eq. 59), p. 53 prose.
Catalogue: nt-def-rankin-cohen-bracket. -/
def rankinCohenBracket (k l : ℂ) (n : ℕ) (f g : ℍ → ℂ) : ℍ → ℂ := fun z =>
  ∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * Ring.choose (k + n - 1) (n - r) *
    Ring.choose (l + n - 1) r * (Derivative.normalizedDerivOfComplex^[r] f z) *
    (Derivative.normalizedDerivOfComplex^[n - r] g z)

/-- The modified (affine) weight-2 slash operator of `g = (a b; c d) ∈ SL(2, ℂ)`,
`(f ⊚ g)(z) = (cz+d)⁻² f((az+b)/(cz+d)) − (12/2πi) · c/(cz+d)`.
See more: zagier-elliptic-modular-forms-123, §5.1, unnumbered (p. 49, prose).
Catalogue: nt-con-modified-affine-weight-2-slash-operator-f-g. -/
def modifiedSlash (f : ℂ → ℂ) (g : SL(2, ℂ)) : ℂ → ℂ := fun z =>
  ((g 1 0 * z + g 1 1) ^ 2)⁻¹ * f ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) -
    12 / (2 * π * I) * g 1 0 / (g 1 0 * z + g 1 1)

/-- The Chazy operator `Ch[f] = f‴ − f f″ + (3/2) f′²`, where `′` is `D = (2πi)⁻¹ d/dz`.
See more: zagier-elliptic-modular-forms-123, §5.1, unnumbered (p. 49, prose).
Catalogue: nt-not-the-chazy-operator-ch-f. -/
def chazy (f : ℂ → ℂ) : ℂ → ℂ := fun z =>
  (2 * π * I)⁻¹ ^ 3 * iteratedDeriv 3 f z - f z * ((2 * π * I)⁻¹ ^ 2 * iteratedDeriv 2 f z) +
    3 / 2 * ((2 * π * I)⁻¹ * deriv f z) ^ 2

end ModularForm

namespace Differential

variable {R : Type*} [CommRing R] [Differential R]

/-- The operators `L₀ = 1`, `L₁ = ∂`, `L_{i+1} = ∂ ∘ Lᵢ + i a Lᵢ + i (k − i + 1) b L_{i−1}` of the
`k`-th symmetric power of `∂² + a∂ + b`, coefficients on the left (`X` stands for `∂`, and
`∂ ∘ Σ cⱼ ∂ʲ = Σ cⱼ′ ∂ʲ + cⱼ ∂ʲ⁺¹`).
See more: zagier-elliptic-modular-forms-123, p. 63, Proof 3 of Proposition 21.
Catalogue: nt-con-symmetric-power-of-a-linear-differential-operator. -/
def symmetricPowerAux (a b : R) (k : ℕ) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | i + 2 => mapCoeffs (symmetricPowerAux a b k (i + 1)) + X * symmetricPowerAux a b k (i + 1) +
      C ((i + 1) • a) * symmetricPowerAux a b k (i + 1) +
      C (((i + 1) * (k - i)) • b) * symmetricPowerAux a b k i

/-- The symmetric power `Sym^k(L)` of `L = ∂² + a∂ + b`: the monic operator of order `k + 1`
whose solutions are spanned by the `k`-fold products of solutions of `L`, recorded by its left
coefficients (`Σ cᵢ Xⁱ` stands for `Σ cᵢ ∂ⁱ`).
See more: zagier-elliptic-modular-forms-123, p. 63, Proof 3 of Proposition 21.
Catalogue: nt-con-symmetric-power-of-a-linear-differential-operator. -/
def symmetricPower (a b : R) (k : ℕ) : R[X] :=
  symmetricPowerAux a b k (k + 1)

end Differential

namespace Real

/-- The space `P` of smooth `2π`-periodic functions `ℝ → ℝ`.
See more: zagier-elliptic-modular-forms-123, §5.1, unnumbered (p. 50).
Catalogue: nt-def-periodic-functions-and-their-moments. -/
def periodicFunctions : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Function.Periodic f (2 * π) ∧ ContDiff ℝ ∞ f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨fun _ => rfl, contDiff_zero_fun⟩
  smul_mem' c f hf :=
    ⟨fun x => by simp only [Pi.smul_apply, hf.1 x, smul_eq_mul], hf.2.const_smul c⟩

/-- The moment `I_n[f] = ∫₀^{2π} f(x)^{n₀} f′(x)^{n₁} f″(x)^{n₂} ⋯ dx` of `f ∈ P`,
for a finitely supported exponent sequence `n`; `A, B, C, D = I_{e₀}, I_{2e₀}, I_{3e₀}, I_{2e₁}`.
See more: zagier-elliptic-modular-forms-123, §5.1, unnumbered (p. 50).
Catalogue: nt-def-periodic-functions-and-their-moments. -/
def periodicMoment (n : ℕ →₀ ℕ) (f : periodicFunctions) : ℝ :=
  ∫ x in (0 : ℝ)..2 * π, n.prod fun i e => iteratedDeriv i (f : ℝ → ℝ) x ^ e

/-- Membership in `P`: `2π`-periodic and smooth.
See more: zagier-elliptic-modular-forms-123, §5.1, unnumbered (p. 50).
Catalogue: nt-def-periodic-functions-and-their-moments. -/
@[simp]
theorem mem_periodicFunctions (f : ℝ → ℝ) :
    f ∈ periodicFunctions ↔ Function.Periodic f (2 * π) ∧ ContDiff ℝ ∞ f :=
  Iff.rfl

end Real
