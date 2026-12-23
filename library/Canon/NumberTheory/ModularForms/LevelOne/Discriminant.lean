import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

open scoped Real UpperHalfPlane MatrixGroups

noncomputable section

namespace EisensteinSeries

/-- Zagier's lattice normalisation of the weight-2 Eisenstein series,
`G₂(z) = ½ Σ_{m} Σ_{n} (mz + n)^{-2}`, the `(m, n) = (0, 0)` term omitted, the inner sum over `n`
taken before the outer sum over `m` (the double series is not absolutely convergent). It is
`½ EisensteinSeries.G2`, and `π²/6 · E2`; its Fourier expansion is `-4π² (-1/24 + Σ σ₁(n) qⁿ)`.
Zagier writes `G₂` for this series and a blackboard `𝔾₂` for `EisensteinSeries.rationalG2`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
eq. (17), pp. 18-19.
Catalogue: nt-def-weight-2-eisenstein-series. -/
def latticeG2 (z : ℍ) : ℂ :=
  G2 z / 2

/-- The weight-2 Eisenstein series with rational Fourier coefficients,
`𝔾₂(z) = -1/24 + Σ_{n ≥ 1} σ₁(n) qⁿ = -E₂(z)/24`, so that `latticeG2 = -4π² 𝔾₂` and
`E₂ = -24 𝔾₂`. Its `q`-expansion is `EisensteinSeries.qExpansionG 2` of
`ModularForms.PAdicEisenstein` (`-B₂/4 = -1/24`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
eq. (17), pp. 18-19.
Catalogue: nt-def-weight-2-eisenstein-series. -/
def rationalG2 (z : ℍ) : ℂ :=
  -E2 z / 24

/-- The almost holomorphic completion `E₂*(z) = E₂(z) - 3/(π y)` of `E₂`, where `y = Im z`. It
transforms like a modular form of weight 2 under `SL(2, ℤ)`, but is not holomorphic.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
eq. (21), p. 19.
Catalogue: nt-def-almost-holomorphic-eisenstein-series-of-weight-2. -/
def E2Star (z : ℍ) : ℂ :=
  E2 z - 3 / (π * z.im : ℂ)

/-- The almost holomorphic completion `G₂*(z) = G₂(z) - π/(2y)` of Zagier's lattice-normalised
`G₂` (`EisensteinSeries.latticeG2`), where `y = Im z`; it is `π²/6 · E₂*`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
eq. (21), p. 19.
Catalogue: nt-def-almost-holomorphic-eisenstein-series-of-weight-2. -/
def latticeG2Star (z : ℍ) : ℂ :=
  latticeG2 z - π / (2 * z.im : ℂ)

/-- The almost holomorphic completion `𝔾₂*(z) = 𝔾₂(z) + 1/(8π y)` of the rationally normalised
`𝔾₂ = -1/24 + Σ σ₁(n) qⁿ` (`EisensteinSeries.rationalG2`), where `y = Im z`; it is `-E₂*/24`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
eq. (21), p. 19.
Catalogue: nt-def-almost-holomorphic-eisenstein-series-of-weight-2. -/
def rationalG2Star (z : ℍ) : ℂ :=
  rationalG2 z + 1 / (8 * π * z.im : ℂ)

end EisensteinSeries

namespace ModularForm

/-- The eta-quotient `∏ᵢ η(nᵢ z)^{aᵢ}` of the data `r : ℕ+ →₀ ℤ`, `n ↦ aₙ`: the product over the
finitely many positive integers `n` with `aₙ ≠ 0` of `η(n z)^{aₙ}` (integer powers; `η` does not
vanish on `ℍ`). The empty data `r = 0` gives the constant `1`. The source's eta-products are
these, with distinct levels `nᵢ ≥ 1` and exponents `aᵢ ∈ ℤ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 30, unnumbered.
Catalogue: nt-def-primitive-eta-quotient. -/
def etaQuotient (r : ℕ+ →₀ ℤ) (z : ℍ) : ℂ :=
  r.prod fun n a ↦ eta ((n : ℕ) * (z : ℂ)) ^ a

/-- An eta-quotient `∏ᵢ η(nᵢ z)^{aᵢ}` (data `r : ℕ+ →₀ ℤ`, `n ↦ aₙ`, see
`ModularForm.etaQuotient`) is primitive if its levels `nᵢ` (the `n` with `aₙ ≠ 0`) have no common
factor: every `d` dividing all of them is `1`. This excludes the rescalings `f(z) ↦ f(mz)`,
`m > 1`. The empty eta-quotient (`r = 0`, the constant `1`) is not primitive, as the gcd of the
empty family of levels is `0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 30, unnumbered.
Catalogue: nt-def-primitive-eta-quotient. -/
def IsPrimitiveEtaQuotient (r : ℕ+ →₀ ℤ) : Prop :=
  ∀ d : ℕ, (∀ n ∈ r.support, d ∣ (n : ℕ)) → d = 1

/-- The modular invariant `j(z) = E₄(z)³ / Δ(z)` on `ℍ`, with `E₄ = 1 + 240 Σ σ₃(n) qⁿ` and
`Δ = η²⁴ = q ∏ (1 - qⁿ)²⁴`; `Δ` has no zero on `ℍ`, so `j` is holomorphic on `ℍ`, with
`q`-expansion `q⁻¹ + 744 + 196884 q + ⋯`, `j(i) = 1728` and `j(ρ) = 0`. This is the modular
function of level one, distinct from `WeierstrassCurve.j` of an elliptic curve; the two agree
on the curve `ℂ/(ℤ z + ℤ)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 22, unnumbered.
See more: Darmon, Diamond, Taylor, *Fermat's Last Theorem*, p. 24, Examples and exercises, item 1.
See more: Stein, *Modular Forms: A Computational Approach*, §9.4.1.1, p. 170, unnumbered.
Catalogue: nt-def-j-invariant-modular-j-function. -/
def jInvariant (z : ℍ) : ℂ :=
  E₄ z ^ 3 / discriminant z

/-- The normalised Hauptmodul `j(z) - 744 = q⁻¹ + 196884 q + ⋯` of `Γ₁ = SL(2, ℤ)`: the
modular invariant `ModularForm.jInvariant` with the constant term of its `q`-expansion removed.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
p. 77, prose.
Catalogue: nt-def-normalized-hauptmodul-of-gamma-1. -/
def normalizedHauptmodul (z : ℍ) : ℂ :=
  jInvariant z - 744

end ModularForm
