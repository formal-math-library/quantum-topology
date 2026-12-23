import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.RingTheory.PowerSeries.Expand

open PowerSeries
open scoped ArithmeticFunction.sigma

noncomputable section

namespace ArithmeticFunction

/-- The restricted divisor sum `σ*ₖ(n) = Σ_{d ∣ n, (p, d) = 1} dᵏ`: the sum of the `k`-th powers
of the divisors of `n` prime to `p` (and `0` at `n = 0`, as for `σ`). The source writes
`σ*_{k-1}`, the exponent `k - 1` being passed here as `k`.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §10.5,
unnumbered (before Proposition 10.10).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-p-stabilized-eisenstein-series. -/
def sigmaPrimeTo (p k : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => ∑ d ∈ n.divisors with p.Coprime d, d ^ k, by simp⟩

end ArithmeticFunction

namespace EisensteinSeries

/-- The Eisenstein series `G_k` as a `q`-expansion over `ℚ`: for even `k ≥ 2`,
`G_k = -B_k/(2k) + Σ_{n ≥ 1} σ_{k-1}(n) qⁿ`; for odd `k` it is `0`, as the source decrees.
The case `k = 0` (outside the source, where `-B₀/0` is meaningless) is decided to be `0`.
For even `k ≥ 4`, Mathlib's normalised series `EisensteinSeries.E` has `q`-expansion
`(-2k/B_k) • G_k`; `G_2` is the quasi-modular weight-2 series.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §10.4,
equation (10.8).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-eisenstein-series. -/
def qExpansionG (k : ℕ) : PowerSeries ℚ :=
  if Even k ∧ k ≠ 0 then
    mk fun n => if n = 0 then -bernoulli k / (2 * k) else (σ (k - 1) n : ℚ)
  else 0

/-- The `p`-stabilized (`p`-adic) Eisenstein series `G*_k(q) = G_k(q) - p^{k-1} G_k(q^p)`, for a
prime `p`, with `G_k(q^p)` the substitution of `q^p` for `q` in `G_k`. Its `q`-expansion is
`-(1 - p^{k-1}) B_k/(2k) + Σ_{n ≥ 1} σ*_{k-1}(n) qⁿ` (`ArithmeticFunction.sigmaPrimeTo`).
The power `p^{k-1}` is taken in `ℤ`, so `k = 0` gives `p⁻¹` (there `G_0 = 0` anyway).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §10.5,
unnumbered (before Proposition 10.10).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-p-stabilized-eisenstein-series. -/
def pStabilizedG (p : ℕ) [Fact p.Prime] (k : ℕ) : PowerSeries ℚ :=
  qExpansionG k - ((p : ℚ) ^ ((k : ℤ) - 1)) • subst ((X : PowerSeries ℚ) ^ p) (qExpansionG k)

end EisensteinSeries

namespace PowerSeries

variable {R : Type*}

/-- The Atkin operator `U = U_p` on `q`-expansions: `(Σ aₙ qⁿ) | U = Σ a_{pn} qⁿ`, for a prime
`p`, as an `R`-linear endomorphism of `R⟦X⟧`. `U ∘ V = id`.
The source lets `U`, `V` act on p-adic modular forms of weight `k`; here they act on every
`q`-expansion over a commutative ring `R`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §11,
unnumbered (before Proposition 11.4).
Catalogue: ht-def-atkin-u-operator-and-verschiebung-v-operator. -/
def atkinU [CommRing R] (p : ℕ) [Fact p.Prime] : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := mk fun n => coeff (p * n) f
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

/-- The `p`-stabilization `f ↦ f* = f - p^{k-1} f|V` of a `q`-expansion `f` of weight `k`, for a
prime `p`, with `V = PowerSeries.expand p`. The weight `k ∈ ℤ` enters only through `p^{k-1}`,
computed in the field `R` (so weight `0` gives `f - p⁻¹ f|V`); `R = ℚ_p` is the source's case.
`G*_k` is the `p`-stabilization of `G_k` (`EisensteinSeries.pStabilizedG`).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.2, prose (p. 302).
Catalogue: ht-def-p-stabilization-of-a-modular-form. -/
def pStabilization [Field R] (p : ℕ) [Fact p.Prime] (k : ℤ) :
    PowerSeries R →ₗ[R] PowerSeries R :=
  LinearMap.id - ((p : R) ^ (k - 1)) • (expand p (Fact.out : p.Prime).ne_zero).toLinearMap

end PowerSeries

namespace ModularForm

/-- The Ramanujan tau function: `τ(n)` is the `n`-th coefficient of the `q`-expansion
(`q = e^{2πiz}`) of the modular discriminant `Δ(z) = η(z)²⁴ = q ∏_{n ≥ 1} (1 - qⁿ)²⁴`, so
`Δ = Σ_{n ≥ 1} τ(n) qⁿ`. It is complex-valued here; that its values are integers is a theorem.
`τ(0) = 0` since `Δ` is a cusp form.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (24).
Original citation: Milne, Modular Functions and Modular Forms, §4.
See more: Cohen, An Introduction to Modular Forms, arXiv:1809.10907, §3.6, Theorem 3.21; Brent,
Polynomial interpolation of modular forms for Hecke groups, arXiv:2007.13844, §8.2.
Original citation: Milne, Modular Functions and Modular Forms, p. 67.
See more: Cohen, An Introduction to Modular Forms, arXiv:1809.10907, §3.6, Theorem 3.21; Brent,
Polynomial interpolation of modular forms for Hecke groups, arXiv:2007.13844, §8.2.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.5, unnumbered.
Catalogue: ht-def-ramanujan-tau-function. -/
def ramanujanTau (n : ℕ) : ℂ :=
  coeff n (UpperHalfPlane.qExpansion 1 discriminant)

end ModularForm
