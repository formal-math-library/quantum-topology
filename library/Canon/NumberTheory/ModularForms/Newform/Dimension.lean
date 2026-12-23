import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace ArithmeticFunction

/-- Stein's function `µ` of the new/old subspace dimension formula, as an arithmetic function
`ℕ → ℤ`: `µ(R) = 0` if `p³ ∣ R` for some prime `p` (in particular `µ(0) = 0`), and otherwise
`µ(R) = ∏_{p ‖ R} (-2)`, the product over the primes `p` with `p ∣ R` and `p² ∤ R`. It is not the
Möbius function: `µ(p) = -2` and `µ(p²) = 1` for a prime `p`.
See more: Stein, *Modular Forms: A Computational Approach*, §6.1.1, p. 95, unnumbered.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
def newSubspaceMu : ArithmeticFunction ℤ :=
  ⟨fun R =>
    if R = 0 then 0
    else if ∃ p ∈ R.primeFactors, p ^ 3 ∣ R then 0
    else ∏ p ∈ R.primeFactors with ¬ p ^ 2 ∣ R, (-2 : ℤ),
   if_pos rfl⟩

/-- Stein's function `µ(R)` for an integer `R`, as in the source: since `p³ ∣ R` and `p ‖ R`
depend only on `|R|`, it is `µ(|R|)`; in particular `µ(0) = 0` and `µ(-R) = µ(R)`.
See more: Stein, *Modular Forms: A Computational Approach*, §6.1.1, p. 95, unnumbered.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
def newSubspaceMuInt (R : ℤ) : ℤ :=
  newSubspaceMu R.natAbs

/-- On a natural number `R`, the integer version of `µ` is the arithmetic function `µ`
(`|R| = R`).
See more: Stein, *Modular Forms: A Computational Approach*, §6.1.1, p. 95, unnumbered.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
@[simp]
theorem newSubspaceMuInt_natCast (R : ℕ) : newSubspaceMuInt (R : ℤ) = newSubspaceMu R :=
  rfl

end ArithmeticFunction
