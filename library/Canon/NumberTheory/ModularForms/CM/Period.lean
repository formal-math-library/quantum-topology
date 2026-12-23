import Canon.NumberTheory.ModularForms.Quasimodular
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

open Complex Polynomial
open scoped Real UpperHalfPlane MatrixGroups

noncomputable section

local notation "ℤ[i]" => GaussianInt
local notation "𝓞₇" => QuadraticAlgebra ℤ (-2) 1

namespace Ideal

variable {R : Type*} [CommRing R]

open Classical in
/-- The Hecke Grössencharacter `ψ_m(𝔞) = λ^m`, `λ` a generator of `𝔞`, on the ideals of the ring
of integers `R = 𝒪_K` of an imaginary quadratic field of class number one (so every ideal is
principal); `λ^m` does not depend on `λ` when the number `w` of roots of unity in `K` divides
`m` (for `K = ℚ(i)`, `4 ∣ m`; the source's `m = k + 2n`). `ψ_m(0) = 0`, and `0` on
non-principal ideals.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 89-90, prose ('Generalized Hurwitz Numbers').
Catalogue: nt-def-hecke-grossencharacter. -/
def heckeGrossencharacter (m : ℕ) (a : Ideal R) : R :=
  if h : ∃ l : R, l ≠ 0 ∧ a = span {l} then h.choose ^ m else 0

/-- The Dirichlet coefficients `Σ_{N(𝔞) = n} φ(ψ_m(𝔞))` of `L_K(s, ψ_m) = Σ_𝔞 ψ_m(𝔞) N(𝔞)^{-s}`,
for an embedding `φ : 𝒪_K → ℂ` and `N(𝔞) = |𝒪_K/𝔞|`; the `L`-series is `LSeries` of this.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 89-90, prose ('Generalized Hurwitz Numbers').
Catalogue: nt-def-hecke-grossencharacter. -/
def heckeGrossencharacterLCoeff (φ : R →+* ℂ) (m n : ℕ) : ℂ :=
  ∑ᶠ (a : Ideal R) (_ : Submodule.cardQuot a = n), φ (heckeGrossencharacter m a)

end Ideal

namespace GaussianInt

open Classical in
/-- The Grössencharacter `ψ₁` of `ℚ(i)` (Zagier's (105)): `ψ₁(𝔞) = λ` for the generator
`λ ∈ 1 + 4ℤ + 2ℤi` of `𝔞`, and `0` when there is none (exactly when `2 ∣ N(𝔞)`, or `𝔞 = 0`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (105).
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-2. -/
def grossencharacter (a : Ideal ℤ[i]) : ℤ[i] :=
  if h : ∃ l : ℤ[i], a = Ideal.span {l} ∧ l.re % 4 = 1 ∧ l.im % 2 = 0 then h.choose else 0

/-- The `qⁿ`-coefficient `Σ_{N(𝔞) = n} ψ₁(𝔞)^d` of `θ_{ψ_d}`, `ψ_d = ψ₁^d`, each ideal prime to `2`
indexed by its generator `λ = a + bi`, `a ≡ 1 (4)`, `b ≡ 0 (2)`: so it is `Σ_{a²+b²=n} (a + ib)^d`.
Ideals with `2 ∣ N(𝔞)` have `ψ₁ = 0` and are omitted (also for `d = 0`). `d = 1` is (106).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (107).
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter. -/
def cmThetaCoeff (d n : ℕ) : ℂ :=
  ∑ᶠ (l : ℤ[i]) (_ : l.norm = n ∧ l.re % 4 = 1 ∧ l.im % 2 = 0),
    toComplex (grossencharacter (Ideal.span {l})) ^ d

/-- The CM theta series
`θ_{ψ_d}(z) = Σ_{𝔞 ≠ 0} ψ_d(𝔞) q^{N(𝔞)} = Σ_{a≡1(4), b≡0(2)} (a+ib)^d q^{a²+b²}`
of weight `d + 1`; `d = 1` is `f_E` for `E : y² = x³ + x` (Zagier's (106)).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (107).
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter. -/
def cmThetaSeries (d : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, cmThetaCoeff d n * cexp (2 * π * I * n * z)

end GaussianInt

namespace QuadraticAlgebra

open Classical in
/-- The Grössencharacter `ψ_d = ψ₁^d` of `ℚ(√-7)`: `ψ_d(𝔞) = λ^d` for the generator `λ` of `𝔞`
congruent to a non-zero square modulo `𝔭₇ = (√-7)`, and `0` if `𝔞` is not prime to `𝔭₇` (so
`ψ_0` is the trivial character of modulus `𝔭₇`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 95, prose.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-3. -/
def sqrtNegSevenGrossencharacter (d : ℕ) (a : Ideal 𝓞₇) : 𝓞₇ :=
  if h : ∃ l : 𝓞₇, a = Ideal.span {l} ∧ ¬ (⟨-1, 2⟩ : 𝓞₇) ∣ l ∧
      ∃ s : 𝓞₇, (⟨-1, 2⟩ : 𝓞₇) ∣ l - s ^ 2 then h.choose ^ d else 0

end QuadraticAlgebra

namespace ModularForm

/-- The function `Φ(z) = Im(z) |η(z)|⁴` on `ℍ`: `Γ₁`-invariant, and an algebraic multiple of `Ω_K²`
at the CM points of `K`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 84, prose.
Catalogue: nt-con-the-gamma-1-invariant-function-phi-z. -/
def cmPeriodFunction (z : ℍ) : ℝ :=
  z.im * ‖eta z‖ ^ 4

/-- `P_m(z, X) = ∏_{M ∈ Γ₁\M_m} (X + E₂*(z) - (E₂*|₂M)(z))`, over the representatives
`M = (a b; 0 d)`, `ad = m`, `0 ≤ b < d`, of `Γ₁\M_m`, with the weight-2 slash
`(f|₂M)(z) = det(M) (cz + d)⁻² f(Mz)` (Mathlib's `∣[2]` on `GL(2, ℝ)`); degree `σ₁(m)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 87, prose (proof of Proposition 27).
Catalogue: nt-con-the-polynomial-p-m-z-x-built-from-e2-and-its-slash-transform. -/
def e2StarPolynomial (m : ℕ+) (z : ℍ) : ℂ[X] :=
  ∏ p ∈ (m : ℕ).divisors.sigma fun d ↦ Finset.range d,
    (X - C ((if h : (!![(((m : ℕ) / p.1 : ℕ) : ℝ), (p.2 : ℝ); 0, (p.1 : ℝ)] :
        Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 then
      (EisensteinSeries.E2Star ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.mkOfDetNeZero _ h) z
      else 0) - EisensteinSeries.E2Star z))

/-- The normalised Taylor coefficients `c_n(f, z, Ω) = ∂ⁿf(z) / Ω^{k+2n}` of `f` of weight `k`,
`∂ⁿ` the iterated Maass–Shimura operator (`0` if `Ω = 0`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
eq. (100), p. 87-88.
Catalogue: nt-not-normalized-taylor-coefficients-c-n-f-z-omega. -/
def normalizedTaylorCoeff (k : ℤ) (f : ℍ → ℂ) (z : ℍ) (Ω : ℂ) (n : ℕ) : ℂ :=
  Derivative.maassShimuraIter k n f z / Ω ^ (k + 2 * n)

end ModularForm
