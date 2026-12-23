import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.ModularForms.QExpansion

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

namespace ModularForm

/-- The Shimura coefficients `A_t(n)` attached to a weight `k + 1/2`, a character `χ` mod `4N`, an
integer `t` and a coefficient sequence `a = (a(n))`: the `n`-th Dirichlet coefficient of
`L(s - k + 1, χ χ_t) · Σ_{m ≥ 1} a(t m²) m^{-s}`, where `χ_t(d) = ((-1)ᵏ t / d)`, that is
`A_t(n) = Σ_{d ∣ n} χ(d) ((-1)ᵏ t / d) d^{k-1} a(t (n/d)²)`. Since `4 ∣ 4N`, `χ(d) = 0` for even
`d`, so the Jacobi symbol is only read at odd `d`, where it is the usual Kronecker symbol.
`A_t(0) = 0` (the empty sum over the divisors of `0`). For `k = 0` the power is `d⁻¹`.
`χ` is Shimura's character of `g` (theta multiplier: `g(γz) = χ(d) j(γ, z)^{2k+1} g(z)`, `θ` has
trivial character), not the `χ'` of `IsHalfIntegralWeightFormChar (4 * N) χ' k g`, which is the
character of `g²`, equals `conj(χ)²·χ₋₄` and does not determine `χ`.
Original citation: Shimura, On modular forms of half integral weight.
See more: Wang, Shimura lift of Rankin-Cohen brackets of eigenforms and theta series,
arXiv:2406.14254, §1 (after Shimura, 1973); a further reference, vol. 271 (1985), §1.
Catalogue: nt-def-shimura-lift. -/
def shimuraCoeff (k : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ (4 * N)) (t : ℕ) (a : ℕ → ℂ)
    (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, χ (d : ZMod (4 * N)) * (jacobiSym ((-1) ^ k * (t : ℤ)) d : ℂ) *
    (d : ℂ) ^ ((k : ℤ) - 1) * a (t * (n / d) ^ 2)

/-- The Shimura lift `Sh_t(g)(z) = Σ_{n ≥ 1} A_t(n) e^{2πinz}` of a function `g` on `ℍ` of weight
`k + 1/2` and character `χ` mod `4N`, where `A_t(n)` are the Shimura coefficients of the
`q`-expansion coefficients `a(m)` of `g` (`q = e^{2πiz}`, width `1`: Mathlib's `qExpansion 1 g`).
`χ` is Shimura's character of `g` (theta multiplier: `g(γz) = χ(d) j(γ, z)^{2k+1} g(z)`, `θ` has
trivial character), not the `χ'` of `IsHalfIntegralWeightFormChar (4 * N) χ' k g`: that is the
character of `g²`, equals `conj(χ)²·χ₋₄` and does not determine `χ`; passing it gives the wrong
lift (for `θ³`, `χ = 1` but `χ' = χ₋₄`).
Its `L`-series is `L(s - k + 1, χ χ_t) · Σ a(t n²) n^{-s}`; it has no constant term. The value is
the `tsum`, which converges when the `A_t(n)` grow polynomially (as they do for a modular form `g`;
otherwise Mathlib's `tsum` is `0`). For `g` not `1`-periodic, holomorphic and bounded at `i∞`,
`qExpansion 1 g` is not the Fourier expansion of `g` and the value carries no meaning.
Original citation: Shimura, On modular forms of half integral weight.
See more: Wang, Shimura lift of Rankin-Cohen brackets of eigenforms and theta series,
arXiv:2406.14254, §1 (after Shimura, 1973); a further reference, vol. 271 (1985), §1.
Catalogue: nt-def-shimura-lift. -/
def shimuraLift (k : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ (4 * N)) (t : ℕ) (g : ℍ → ℂ) :
    ℍ → ℂ :=
  fun z ↦ ∑' n : ℕ, shimuraCoeff k χ t (fun m ↦ (qExpansion 1 g).coeff m) n *
    cexp (2 * π * I * n * z)

/-- `g` (of weight `k + 1/2`, character `χ` mod `4N`) corresponds under Shimura to `f`: for every
squarefree `t ≥ 1` the lift `Sh_t(g)` is a multiple `c_t f` of `f` (`c_t = 0` allowed, as in
the source's wording; so `g = 0` corresponds to every `f`). `f` is any function on `ℍ`; it is
intended to be a newform of weight `2k`. `χ` is Shimura's character of `g` (theta
multiplier: `g(γz) = χ(d) j(γ, z)^{2k+1} g(z)`, `θ` has trivial character), not the `χ'` of
`IsHalfIntegralWeightFormChar (4 * N) χ' k g`, which is the character of `g²`, equals
`conj(χ)²·χ₋₄` and does not determine `χ`.
Catalogue: nt-def-shimura-lift. -/
def ShimuraCorresponds (k : ℕ) {N : ℕ} (χ : DirichletCharacter ℂ (4 * N)) (g f : ℍ → ℂ) :
    Prop :=
  ∀ t : ℕ, Squarefree t → ∃ c : ℂ, shimuraLift k χ t g = c • f

end ModularForm
