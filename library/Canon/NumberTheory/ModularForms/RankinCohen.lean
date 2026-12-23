import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

universe u v

open Finset

/-- A star product (formal deformation of the multiplication) on a commutative `k`-algebra `A`:
a sequence of `k`-bilinear maps `μₙ : A × A → A` with `μ₀ = μ` the multiplication of `A`, such that
the formal power series `μ_ε(a, b) = Σₙ μₙ(a, b) εⁿ` is associative, i.e. for every `n` and
`a, b, c : A`, `Σ_{i+j=n} μᵢ(μⱼ(a, b), c) = Σ_{i+j=n} μᵢ(a, μⱼ(b, c))` (the coefficient of `εⁿ`
in `μ_ε(μ_ε(a, b), c) = μ_ε(a, μ_ε(b, c))`). The deformed multiplication need not be commutative.
Not claimed: only the formal reading is rendered (a multiplication on `A⟦ε⟧`, see
`StarProduct.mulPowerSeries`); Zagier's alternative, a multiplication on `A` itself when a topology
makes the series converge, is not formalised. `1` is not required to be a unit of `μ_ε`, the `μₙ`
are not required to be bidifferential, and `μ₁` is not required to be antisymmetric
(`μ_ε = (1 + ε) μ` is a star product). `k` is any commutative ring (Zagier: a field).
See more: zagier-elliptic-modular-forms-123, §5.2 'Exotic Multiplications of Modular Forms',
  p. 56, prose.
See more: baez-dolan-higher-dimensional-algebra-tqft, p. 31, prose.
Catalogue: nt-con-deformation-quantization. -/
structure StarProduct (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A] where
  /-- The coefficient `μₙ` of `εⁿ` in the deformed multiplication `μ_ε`. -/
  coeff : ℕ → A →ₗ[k] A →ₗ[k] A
  /-- The deformation reduces to the given multiplication: `μ₀(a, b) = a b`. -/
  coeff_zero : coeff 0 = LinearMap.mul k A
  /-- Associativity of `μ_ε`, coefficient of `εⁿ`. -/
  assoc (n : ℕ) (a b c : A) :
    ∑ p ∈ antidiagonal n, coeff p.1 (coeff p.2 a b) c =
      ∑ p ∈ antidiagonal n, coeff p.1 a (coeff p.2 b c)

namespace StarProduct

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]

/-- The deformed multiplication on `A⟦ε⟧`: the `k⟦ε⟧`-bilinear extension of `μ_ε`,
`(f ⋆ g)ₙ = Σ_{i+p+q=n} μᵢ(f_p, g_q)`. On constants it is `a ⋆ b = μ_ε(a, b)`.
Not claimed: this is a bare function; no `Mul` or `Ring` instance on `A⟦ε⟧` is declared, and its
associativity (the content of `StarProduct.assoc`) and `k⟦ε⟧`-bilinearity are not stated here.
See more: zagier-elliptic-modular-forms-123, §5.2 'Exotic Multiplications of Modular Forms',
  p. 56, prose.
See more: baez-dolan-higher-dimensional-algebra-tqft, p. 31, prose.
Catalogue: nt-con-deformation-quantization. -/
def mulPowerSeries (D : StarProduct k A) (f g : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2,
    D.coeff x.1 (PowerSeries.coeff y.1 f) (PowerSeries.coeff y.2 g)

/-- The Poisson bracket of a star product, `{a, b} = μ₁(a, b) − μ₁(b, a)`: the coefficient of `ε`
in the commutator `μ_ε(a, b) − μ_ε(b, a)` (whose constant term vanishes since `A` is commutative).
Not claimed: that `μ₁` itself is antisymmetric, as Zagier's prose has it (false for
`μ_ε = (1 + ε) μ`); the formula is Baez–Dolan's. That this bracket is alternating, satisfies the
Jacobi identity and is a derivation of the multiplication of `A` in each argument (so is a
Poisson bracket) follows from `StarProduct.assoc` and is not stated in this module.
See more: zagier-elliptic-modular-forms-123, §5.2 'Exotic Multiplications of Modular Forms',
  p. 56, prose.
See more: baez-dolan-higher-dimensional-algebra-tqft, p. 31, prose.
Catalogue: nt-con-deformation-quantization. -/
def bracket (D : StarProduct k A) : A →ₗ[k] A →ₗ[k] A :=
  D.coeff 1 - (D.coeff 1).flip

/-- The bracket on elements: `{a, b} = μ₁(a, b) − μ₁(b, a)`.
See more: zagier-elliptic-modular-forms-123, §5.2 'Exotic Multiplications of Modular Forms',
  p. 56, prose.
See more: baez-dolan-higher-dimensional-algebra-tqft, p. 31, prose.
Catalogue: nt-con-deformation-quantization. -/
@[simp]
theorem bracket_apply (D : StarProduct k A) (a b : A) :
    D.bracket a b = D.coeff 1 a b - D.coeff 1 b a :=
  rfl

/-- The coefficients of the deformed multiplication on `A⟦ε⟧`.
See more: zagier-elliptic-modular-forms-123, §5.2 'Exotic Multiplications of Modular Forms',
  p. 56, prose.
See more: baez-dolan-higher-dimensional-algebra-tqft, p. 31, prose.
Catalogue: nt-con-deformation-quantization. -/
@[simp]
theorem coeff_mulPowerSeries (D : StarProduct k A) (f g : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (D.mulPowerSeries f g) = ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2,
      D.coeff x.1 (PowerSeries.coeff y.1 f) (PowerSeries.coeff y.2 g) :=
  PowerSeries.coeff_mk _ _

end StarProduct
