import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

namespace Nat.Primes

/-- Every `p : Nat.Primes` is prime, recorded as a `Fact` so that the `p`-adic integers `ℤ_[p]`
(which require `[Fact p.Prime]`) can be indexed by `Nat.Primes`, as in `Ẑ^× ≅ ∏_p ℤ_p^×`.
See more: Clay volume, On the stabilization of the trace formula, p. 341, prose (just after
equation (51)).
Catalogue: nt-def-cyclotomic-character. -/
instance fact_prime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

end Nat.Primes

namespace Field

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The *cyclotomic character* `χ : Gal(L/K) → Ẑ^×`. Here `Ẑ^×` is `∏_p ℤ_p^×`, and the
`p`-component of `χ(σ)` is the `p`-adic cyclotomic character `cyclotomicCharacter L p` of `σ`.
The character is continuous for the Krull topology.

When `L` contains a primitive `p^i`-th root of unity for every `i`, the `p`-component is
characterised by `σ ζ = ζ^{χ(σ)_p mod p^n}` for every `σ ∈ Gal(L/K)`, every `n` and every `ζ ∈ L`
with `ζ^{p^n} = 1`; in the arithmetic normalisation a Frobenius at `q ≠ p` then has `p`-component
`q`. So when `L` contains all roots of unity, `σ ζ = ζ^{χ(σ)}` for every root of unity `ζ ∈ L`.
The source's `χ` is the case `L/K = ℚ^ab/ℚ`, where `L` contains all roots of unity.

Otherwise the `p`-component is Mathlib's fallback `1`. For `p = char L` that is harmless (`1` is
the only `p`-power root of unity in `L`). In general the fallback is NOT congruent to the true
exponent, even on the `p`-power roots of unity that `L` does contain. Example: for
`L/K = 𝔽_4/𝔽_2` and `p = 3`, every `σ` has `3`-component `1`, because `𝔽_4` has no primitive
`9`-th root of unity, but the Frobenius squares a primitive cube root of unity. Since a number
field has only finitely many roots of unity, `χ` is trivial on `Gal(L/K)` for every number
field `L`, in particular on `Gal(ℚ(ζ_N)/ℚ)`. Statements about the cyclotomic character should
use an `L` containing all roots of unity, such as `ℚ^ab`.
See more: Clay volume, On the stabilization of the trace formula, p. 341, prose (just after
equation (51)).
Catalogue: nt-def-cyclotomic-character. -/
noncomputable def adelicCyclotomicCharacter :
    Gal(L/K) →ₜ* ((p : Nat.Primes) → ℤ_[p]ˣ) where
  toMonoidHom := MonoidHom.pi fun p =>
    (cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/K) L)
  continuous_toFun := continuous_pi fun p => cyclotomicCharacter.continuous p K L

end Field

namespace Padic

/-- The type of *field isomorphisms `ι_ℓ : ℚ̄_ℓ ≅ ℂ`*, with `ℚ̄_ℓ = AlgebraicClosure ℚ_[ℓ]`
an algebraic closure of the `ℓ`-adic numbers. The source fixes one such `ι_ℓ`, in order to
compare `ℚ̄_ℓ`-valued traces of Frobenius or Hecke operators with complex-valued quantities. In
this library that choice is a variable `(ι : AlgebraicClosureEquivComplex ℓ)` of the statements
that use it, so no particular isomorphism is singled out. The type is nonempty, because both
fields are algebraically closed of characteristic `0` and cardinality `𝔠`. Its elements are
neither canonical nor continuous, and need not be compatible with any embedding of `ℚ̄` in either
field.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, p. 71, prose.
Catalogue: nt-not-fixed-field-isomorphism. -/
abbrev AlgebraicClosureEquivComplex (ℓ : ℕ) [Fact ℓ.Prime] : Type :=
  AlgebraicClosure ℚ_[ℓ] ≃+* ℂ

end Padic
