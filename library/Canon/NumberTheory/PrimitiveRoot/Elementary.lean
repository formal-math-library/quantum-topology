import Canon.Data.ZMod.Units.Elementary
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace ZMod

/-- An integer `a` is a *primitive root modulo `n`* (for a positive integer `n`) if its
multiplicative order modulo `n` equals `φ(n)`: `(a : ZMod n) ^ φ(n) = 1` and no smaller positive
power is `1`. Then `gcd(a, n) = 1`, and the powers `[a]^i`, `0 ≤ i < φ(n)`, are pairwise distinct
and exhaust `ℤ_n^*`. For `n = 0`, outside the sources, no integer is a primitive root.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §2.7, unnumbered
(prose, after Theorem 2.14).
See more: Stein, Elementary Number Theory, Definition 2.5.1.
Catalogue: nt-def-primitive-root-modulo-n. -/
def IsPrimitiveRootMod (n : ℕ) (a : ℤ) : Prop :=
  0 < n ∧ IsPrimitiveRoot (a : ZMod n) n.totient

/-- Shoup's test of quadratic residuosity in `ℤ_p` via Euler's criterion: given `α ∈ ℤ_p^*`,
compute `α ^ ((p − 1)/2)` by repeated squaring (`npowBinRec`) and answer `true` (meaning that
`α` is a square) iff the result is `1`. For an odd prime `p` this decides `α ∈ (ℤ_p^*)^2`; the
function is total in `p`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.4, unnumbered
(Testing quadratic residuosity).
Catalogue: nt-con-euler-s-criterion-test-for-quadratic-residues. -/
def eulerCriterionTest (p : ℕ) (α : (ZMod p)ˣ) : Bool :=
  decide (npowBinRec ((p - 1) / 2) (α : ZMod p) = 1)

end ZMod

namespace Nat

/-- Shoup's trial-and-error Fermat primality test on `n > 1`, run with the bases `αs`: for each
chosen `α ∈ ℤ_n ∖ {[0]}` in turn, compute `β = α ^ (n − 1)` by repeated squaring (`npowBinRec`);
if `β ≠ 1`, output ⸢composite⸣ (`false`) and halt; if every base passes, output ⸢maybe prime⸣
(`true`). The number of rounds `k` is the length of `αs`, and the method of choosing the bases
(sequentially, or at random as a probabilistic algorithm), which the source leaves open, is the
choice of the list. The output ⸢composite⸣ is always correct; ⸢maybe prime⸣ is only evidence.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §3.4, unnumbered
(⸢Testing for primality⸣).
Catalogue: nt-con-fermat-primality-test. -/
def fermatTest (n : ℕ) (αs : List {α : ZMod n // α ≠ 0}) : Bool :=
  αs.all fun α => decide (npowBinRec (n - 1) α.1 = 1)

end Nat
