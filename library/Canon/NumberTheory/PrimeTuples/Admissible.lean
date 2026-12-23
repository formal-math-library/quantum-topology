import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs

namespace Int

/-- A finite set `H` of integers is *admissible* if for every prime `p` there is an integer
`a` with `a ≢ h (mod p)` for all `h ∈ H`. Equivalently, the elements of `H` do not cover every
residue class modulo any prime. Maynard states this for distinct non-negative integers. Here
`H` is any finite set of integers (see the module docstring), and the empty set is admissible.
See more: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413, §1,
unnumbered definition, prose (p. 1).
Catalogue: nt-def-admissible-set-of-integers. -/
def IsAdmissibleTuple (H : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ a ≡ h [ZMOD p]

/-- A finite set `H` of integers has the *prime tuples property* if there are infinitely many
integers `n` such that all of the `n + h`, `h ∈ H`, are prime. Here "prime" means the cast of a
natural prime, and is never a negative associate. The prime k-tuples conjecture asserts this
for every admissible `H`. Theorem 1.2 counts the `m`-subsets of a set of integers with the
property. The empty set has the property vacuously.
See more: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413, §1, the
prime k-tuples conjecture (unnumbered, p. 1) and Theorem 1.2 (p. 2).
Catalogue: nt-def-prime-k-tuples-property. -/
def HasPrimeTuplesProperty (H : Finset ℤ) : Prop :=
  Set.Infinite {n : ℤ | ∀ h ∈ H, ∃ p : ℕ, p.Prime ∧ n + h = p}

open scoped Classical in
/-- The proportion of the `m`-element subsets `{h₁, …, h_m} ⊆ A` that have the prime tuples
property, namely
`#{{h₁, …, h_m} ⊆ A : for infinitely many n all of n + h₁, …, n + h_m are prime} /
#{{h₁, …, h_m} ⊆ A}`.
This is the left-hand side of Theorem 1.2. Its denominator is `(#A).choose m`. For `m > #A`
both counts are `0` and the value is `0`.
See more: 181 (2015) 383–413, §1, Theorem 1.2 (p. 2).
Catalogue: nt-def-prime-k-tuples-property. -/
noncomputable def primeTuplesProportion (A : Finset ℤ) (m : ℕ) : ℚ :=
  ((Finset.powersetCard m A).filter HasPrimeTuplesProperty).card /
    (Finset.powersetCard m A).card

end Int
