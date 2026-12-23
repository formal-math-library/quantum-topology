import Canon.Data.Int.Divisibility.Elementary
import Mathlib.RingTheory.Multiplicity

/-- The `p`-adic valuation `ν_p(n)` of an integer `n`, valued in `ℕ∞ = ℕ ∪ {∞}`: for `n ≠ 0`
written `n = p^e m` with `p ∤ m` it is `e`, and `ν_p(0) = ∞` (`⊤`), as the source decides. It is
the supremum of the exponents `e` with `p^e ∣ n`, i.e. Mathlib's `emultiplicity (p : ℤ) n`; unlike
Mathlib's `padicValInt` it does not send `0` to `0`. Intended for prime `p`; no primality is
imposed, as in Mathlib's `padicValInt`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.3, unnumbered
(definition of ν_p).
See more: Stein, Modular Forms: A Computational Approach, p. 92, unnumbered (notation v_p(N)).
Catalogue: nt-def-p-adic-valuation. -/
noncomputable def epadicValInt (p : ℕ) (n : ℤ) : ℕ∞ :=
  emultiplicity (p : ℤ) n

namespace Int

/-- An integer `m` is a common multiple of the integers `a` and `b` when `a ∣ m` and `b ∣ m`.
No sign is imposed on `m`, and `0` is a common multiple of any two integers. The
declaration is `protected`, so `open Int` does not make the bare name ambiguous.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §1.3, unnumbered
(definition of common multiple).
Catalogue: nt-def-common-multiple. -/
protected def IsCommonMultiple (m a b : ℤ) : Prop :=
  a ∣ m ∧ b ∣ m

end Int
