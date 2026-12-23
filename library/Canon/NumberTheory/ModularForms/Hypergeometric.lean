import Canon.NumberTheory.ModularForms.CohenKuznetsov
import Canon.NumberTheory.ModularForms.JacobiTheta.ThetaConstants
import Canon.NumberTheory.EllipticCurve.SumOfTwoCubes
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion

open Complex Polynomial
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

noncomputable section

namespace Matrix

/-- The `k`-th symmetric power `S^k(γ)` of a `2 × 2` matrix `γ = (a b; c d)` over a commutative
ring, the `(k + 1) × (k + 1)` matrix `M` with `(aX + b)^{k-m} (cX + d)^m = Σₙ M_{mn} X^{k-n}`
(`0 ≤ m, n ≤ k`): the matrix of `γ` on homogeneous polynomials of degree `k` in two variables,
in the basis `X^{k-n} Y^n`, normalised so that `F(γz) = S^k(γ) F(z)` for `F_m(z) = z^{k-m} f(z)`
when `f` has weight `k` (eq. (71)). `S^1(γ) = γ` and `S^0(γ) = 1`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 62,
prose.
Catalogue: nt-def-symmetric-power-representation-of-sl-2. -/
def symmetricPower {R : Type*} [CommRing R] (k : ℕ) (γ : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun m n ↦
    ((C (γ 0 0) * X + C (γ 0 1)) ^ (k - m) * (C (γ 1 0) * X + C (γ 1 1)) ^ (m : ℕ)).coeff (k - n)

end Matrix

namespace ModularForm

/-- The vector-valued lift `F : ℍ → ℂ^{k+1}` of a function `f` of weight `k`, with `m`-th
component `F_m(z) = z^{k-m} f(z)` (`0 ≤ m ≤ k`). For `f` of weight `k` on `Γ` and `γ ∈ Γ` it
satisfies `F(γz) = S^k(γ) F(z)` (`Matrix.symmetricPower`), an automorphy factor independent of `z`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 61,
Proof 1 of Proposition 21.
Catalogue: nt-con-vector-valued-lift-f-of-a-modular-form-via-the-symmetric-pow. -/
def symmetricPowerLift (k : ℕ) (f : ℍ → ℂ) (z : ℍ) : Fin (k + 1) → ℂ :=
  fun m ↦ (z : ℂ) ^ (k - m) * f z

/-- The Hauptmodul `t(z) = (η(z) η(6z) / (η(2z) η(3z)))^{12} = q - 12q² + 66q³ - 220q⁴ + ⋯` of the
genus-zero group `Γ₀⁺(6) = Γ₀(6) ∪ Γ₀(6) W₆` (`ModularForm.Gamma0Plus 6`), normalised with a
simple zero at the cusp `∞` and leading coefficient `1`; it has no zero on `ℍ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 64,
prose.
Catalogue: nt-con-hauptmodul-t-z-for-0-6. -/
def hauptmodulGamma0PlusSix (z : ℍ) : ℂ :=
  (eta z * eta (6 * z) / (eta (2 * z) * eta (3 * z))) ^ 12

/-- The form `f(z) = η(2z)⁷ η(3z)⁷ / (η(z)⁵ η(6z)⁵) = 1 + 5q + 13q² + 23q³ + 29q⁴ + ⋯` of
Beukers' proof of Apéry's theorem: a weight-2 modular form on `Γ₀(6)`; see the source for its
behaviour under the involution `W₆` and its relation to `Γ₀⁺(6)` and `M₂(Γ₀⁺(6))` with trivial
character. It is the Eisenstein series `5G₂(z) - 2G₂(2z) + 3G₂(3z) - 30G₂(6z)`, and
`f = Σ aₙ tⁿ` with `aₙ` Apéry's numbers. Here it is defined directly as the eta quotient.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 65,
prose.
Catalogue: nt-con-eta-quotient-eisenstein-series-f-z-for-the-ap-ry-recursion. -/
def aperyWeightTwoForm (z : ℍ) : ℂ :=
  eta (2 * z) ^ 7 * eta (3 * z) ^ 7 / (eta z ^ 5 * eta (6 * z) ^ 5)

/-- The function `g(z) = G₄(z) - 28G₄(2z) + 63G₄(3z) - 36G₄(6z) = Σ cₙ qⁿ` of Beukers' proof of
Apéry's theorem: a weight-4 Eisenstein series on `Γ₀(6)` (see the source for its behaviour
under `W₆` and its relation to `Γ₀⁺(6)`), with Zagier's `G₄ = E₄/240 = 1/240 + Σ σ₃(n) qⁿ`;
the constant terms cancel and `cₙ` is its `n`-th Fourier coefficient (`c₁ = 1`, `c₂ = -19`,
`c₃ = 91`, `c₄ = -179`).
Points `nz` are taken in `ℍ` through `UpperHalfPlane.ofComplex`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 65,
prose.
Catalogue: nt-con-weight-4-eisenstein-series-g-z-for-the-ap-ry-recursion. -/
def aperyWeightFourForm (z : ℍ) : ℂ :=
  (E₄ z - 28 * E₄ (ofComplex (2 * z)) + 63 * E₄ (ofComplex (3 * z)) -
    36 * E₄ (ofComplex (6 * z))) / 240

/-- The Eichler integral of a function `g` of weight `k : ℤ` with period `h` at `∞`: if
`g = Σ aₙ q_hⁿ` (`q_h = e^{2πiz/h}`, Mathlib's `qExpansion h g`), then
`g̃(z) = Σ_{n ≥ 1} (n/h)^{1-k} aₙ q_hⁿ` (an integer power, `zpow`), a formal `(k-1)`-fold
antiderivative of `g - a₀` for `D = (2πi)⁻¹ d/dz`. The constant term `a₀` is dropped, as in the
source (whose `g` is a cusp form or has `a₀ = 0`); for `h = 1` this is `Σ n^{-(k-1)} aₙ qⁿ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 65,
prose.
Catalogue: nt-def-eichler-integral. -/
def eichlerIntegral (h : ℝ) (k : ℤ) (g : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℂ) / h) ^ (1 - k) * (qExpansion h g).coeff (n + 1) *
    Function.Periodic.qParam h z ^ (n + 1)

end ModularForm
