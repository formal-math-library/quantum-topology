import Mathlib.NumberTheory.FermatPsp

namespace Nat

/-- `n` is a *(Fermat) pseudoprime* for the set `S` of bases that have been tested: `n` is
composite, yet `a ^ (n - 1) ≡ 1 (mod n)` for every `a ∈ S`. So Fermat's primality test
(Theorem 2.4.1) run with these bases does not show that `n` is composite. Bases are integers, and
the congruence is honest, so no base `a ≡ 0 (mod n)` passes. For a single base `b ≥ 1` this is
Mathlib's `Nat.FermatPsp n b`.
See more: stein-ent, p. 36, prose.
Catalogue: nt-def-fermat-pseudoprime. -/
def FermatPseudoprime (n : ℕ) (S : Set ℤ) : Prop :=
  1 < n ∧ ¬n.Prime ∧ ∀ a ∈ S, a ^ (n - 1) ≡ 1 [ZMOD n]

/-- *Fermat's factorization method* applied to `n`. Try `t = ⌈√n⌉, ⌈√n⌉ + 1, ⌈√n⌉ + 2, …` in
turn, that is, the values of `t` with `t ^ 2 ≥ n` in increasing order. Stop at the first `t` for
which `t ^ 2 - n` is a perfect square `s ^ 2`, and output `(p, q) = (t + s, t - s)`, so that
`n = t ^ 2 - s ^ 2 = p * q`. The value `none` means that no `t` works and the method runs
forever, which happens exactly when `n ≡ 2 (mod 4)`.
See more: stein-ent, §3.4.2, unnumbered (Fermat Factorization Method).
Catalogue: nt-con-fermat-s-factorization-method. -/
noncomputable def fermatFactorization (n : ℕ) : Option (ℕ × ℕ) :=
  haveI := Classical.dec (∃ t : ℕ, n ≤ t ^ 2 ∧ IsSquare (t ^ 2 - n))
  if h : ∃ t : ℕ, n ≤ t ^ 2 ∧ IsSquare (t ^ 2 - n) then
    let t := Nat.find h
    let s := Nat.sqrt (t ^ 2 - n)
    some (t + s, t - s)
  else none

end Nat
