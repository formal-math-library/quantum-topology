import Canon.NumberTheory.ModularForms.UpperHalfPlane
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

open Complex Polynomial
open scoped Real UpperHalfPlane TensorProduct Polynomial.Bivariate

noncomputable section

/-- The Weierstrass `σ`-function in Hopkins' multiplicative normalisation: with
`u = e^{2πiz}` and `q = e^{2πiτ}`,
`σ(q, u) = u^{1/2} (1 − u⁻¹) ∏_{n ≥ 1} (1 − qⁿu)(1 − qⁿu⁻¹) / (1 − qⁿ)²`, where `u^{1/2}` is
`e^{πiz}`. It is a function of `z` (not of `u`), odd, and antiperiodic: `σ(z + 1) = −σ(z)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, unnumbered (p. 298).
Catalogue: ht-def-weierstrass-sigma-function. -/
def weierstrassSigma (z τ : ℂ) : ℂ :=
  Complex.exp (π * I * z) * (1 - (Complex.exp (2 * π * I * z))⁻¹) *
    ∏' n : ℕ, (1 - Complex.exp (2 * π * I * τ) ^ (n + 1) * Complex.exp (2 * π * I * z)) *
      (1 - Complex.exp (2 * π * I * τ) ^ (n + 1) * (Complex.exp (2 * π * I * z))⁻¹) /
      (1 - Complex.exp (2 * π * I * τ) ^ (n + 1)) ^ 2

namespace LinearMap.BilinForm

variable {L : Type*} [AddCommGroup L] [Module ℤ L]

/-- `B` makes `L` a positive definite, even unimodular lattice: `L` is a free `ℤ`-module of
finite rank, `B` is symmetric, `⟨ℓ, ℓ⟩ > 0` for `ℓ ≠ 0`, every `⟨ℓ, ℓ⟩` is even, and `L` is
self-dual, i.e. `ℓ ↦ ⟨ℓ, -⟩` is a bijection `L → Hom(L, ℤ)`. The zero lattice qualifies.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3, unnumbered (p. 296).
Catalogue: ht-def-even-unimodular-lattice. -/
structure IsPosDefEvenUnimodular (B : LinearMap.BilinForm ℤ L) : Prop where
  /-- `L` is finitely generated over `ℤ`. -/
  finite : Module.Finite ℤ L
  /-- `L` is free over `ℤ`. -/
  free : Module.Free ℤ L
  /-- The form is symmetric: `⟨ℓ, ℓ'⟩ = ⟨ℓ', ℓ⟩`. -/
  isSymm : B.IsSymm
  /-- The form is positive definite: `⟨ℓ, ℓ⟩ > 0` for `ℓ ≠ 0`. -/
  posDef : ∀ ℓ : L, ℓ ≠ 0 → 0 < B ℓ ℓ
  /-- The form is even: every `⟨ℓ, ℓ⟩` is even. -/
  even : ∀ ℓ : L, Even (B ℓ ℓ)
  /-- `L` is unimodular (self-dual): `ℓ ↦ ⟨ℓ, -⟩` is a bijection `L → Hom(L, ℤ)`. -/
  bijective : Function.Bijective B

/-- The theta series of a lattice, `θ_L(q) = Σ_{ℓ ∈ L} q^{⟨ℓ,ℓ⟩/2} = Σ_{n ≥ 0} L_n qⁿ`
(`L_n = #{ℓ | ⟨ℓ,ℓ⟩ = 2n}`), as the function `τ ↦ Σ_ℓ e^{πi⟨ℓ,ℓ⟩τ}` of `τ`, `q = e^{2πiτ}`.
Defined for every form; the source's standing hypothesis is `IsPosDefEvenUnimodular`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3, unnumbered (p. 296).
Catalogue: ht-def-theta-series-of-a-lattice. -/
def thetaSeries (B : LinearMap.BilinForm ℤ L) (τ : ℂ) : ℂ :=
  ∑' ℓ : L, Complex.exp (π * I * (B ℓ ℓ : ℂ) * τ)

/-- The theta function of a lattice, `θ(z, τ) = Σ_{ℓ ∈ L} e^{πi⟨ℓ,ℓ⟩τ + 2πi⟨ℓ,z⟩}` for
`z ∈ ℂ ⊗ L`, where `⟨ℓ, z⟩` is the `ℂ`-bilinear extension of `B`. Its value at `z = 0` is `θ_L`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3, unnumbered (p. 296).
Catalogue: ht-def-theta-function-of-a-lattice. -/
def thetaFunction (B : LinearMap.BilinForm ℤ L) (z : ℂ ⊗[ℤ] L) (τ : ℂ) : ℂ :=
  ∑' ℓ : L, Complex.exp (π * I * (B ℓ ℓ : ℂ) * τ + 2 * π * I * B.baseChange ℂ (1 ⊗ₜ ℓ) z)

/-- The function `φ_μ(z, τ) = [Σ_{ℓ ∈ L} q^{⟨ℓ,ℓ⟩/2} u^{⟨μ,ℓ⟩}] / σ(q, u)^{⟨μ,μ⟩}` attached to
`μ ∈ L`, with `u = e^{2πiz}`: the numerator is the theta function at `z ⊗ μ ∈ ℂ ⊗ L` (for a
symmetric form `⟨ℓ, z ⊗ μ⟩ = z⟨μ, ℓ⟩`), and the power is an integer power.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, unnumbered (p. 298).
Catalogue: ht-con-the-function-z-attached-to-a-lattice-vector. -/
def thetaSigmaQuotient (B : LinearMap.BilinForm ℤ L) (μ : L) (z τ : ℂ) : ℂ :=
  B.thetaFunction (z ⊗ₜ μ) τ / weierstrassSigma z τ ^ B μ μ

/-- The series `θ_μ = Σ_{ℓ ∈ L} q^{⟨ℓ,ℓ⟩/2} [⟨ℓ,μ⟩²/2 + ⟨μ,μ⟩ Σ_{n ≥ 1} qⁿ/(1 − qⁿ)²]`
attached to `μ ∈ L`, as a function of `τ`, `q = e^{2πiτ}`.
Transcription: Hopkins (5.16) prints `− ⟨μ,μ⟩ Σ qⁿ/(1 − qⁿ)²`; the sign is `+` for the identity
`φ_μ^(2) = θ_μ − (⟨μ,μ⟩/24) θ_L` of (5.16) and the stated modularity to hold (expansion of `σ`;
check against Serre's derivative with `E₂ = 1 − 24 Σ σ₁(n)qⁿ`).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, equation (5.16).
Catalogue: ht-def-the-series. -/
def thetaSeriesMu (B : LinearMap.BilinForm ℤ L) (μ : L) (τ : ℂ) : ℂ :=
  ∑' ℓ : L, Complex.exp (π * I * (B ℓ ℓ : ℂ) * τ) *
    ((B ℓ μ : ℂ) ^ 2 / 2 + (B μ μ : ℂ) * ∑' n : ℕ, Complex.exp (2 * π * I * τ) ^ (n + 1) /
      (1 - Complex.exp (2 * π * I * τ) ^ (n + 1)) ^ 2)

end LinearMap.BilinForm

namespace UpperHalfPlane

/-- The Weierstrass `℘`-function of `ℤτ + ℤ`,
`℘(z, τ) = 1/z² + Σ_{0 ≠ (m,n) ∈ ℤ²} [1/(z − mτ − n)² − 1/(mτ + n)²]`: Mathlib's
`PeriodPair.weierstrassP` for the period pair `(τ, 1)`, which is `UpperHalfPlane.periodPair`
(declared in `Canon.NumberTheory.ModularForms.UpperHalfPlane`).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.2, unnumbered (p. 295).
Catalogue: ht-def-weierstrass-function. -/
def weierstrassP (τ : ℍ) (z : ℂ) : ℂ :=
  τ.periodPair.weierstrassP z

end UpperHalfPlane

namespace WeierstrassCurve.Affine.CoordinateRing

variable {R : Type*} [CommRing R]

/-- The inversion involution `τ` of a Weierstrass curve `W` in affine coordinates, as an
`R[X]`-algebra endomorphism of the coordinate ring `R[W] = R[X, Y]/(W(X, Y))`:
`τ(X) = X`, `τ(Y) = −Y − a₁X − a₃`, the pull-back along the negation `(x, y) ↦ (x, negY x y)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), equation (5.7) (p. 293).
Catalogue: ht-def-inversion-involution-of-the-group-law-on-a-weierstrass-curve. -/
def negMap (W : WeierstrassCurve.Affine R) : W.CoordinateRing →ₐ[R[X]] W.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.polynomial (Algebra.ofId R[X] W.CoordinateRing)
    (AdjoinRoot.mk W.polynomial W.negPolynomial) (by
      have key : W.polynomial.comp W.negPolynomial = W.polynomial := by
        simp only [WeierstrassCurve.Affine.polynomial, WeierstrassCurve.Affine.negPolynomial,
          sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp]
        ring
      have h := Polynomial.hom_eval₂ W.polynomial C (AdjoinRoot.mk W.polynomial) W.negPolynomial
      change AdjoinRoot.mk W.polynomial (W.polynomial.comp W.negPolynomial) = _ at h
      rw [key, AdjoinRoot.mk_self] at h
      exact h.symm)

end WeierstrassCurve.Affine.CoordinateRing
