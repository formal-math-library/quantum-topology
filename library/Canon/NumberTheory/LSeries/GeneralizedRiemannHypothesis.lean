import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.PrimeCounting

noncomputable section

namespace Real

/-- The **Mertens product** `g(x) = Π_{p ≤ x} (1 - 1/p)`, the product over the primes `p ≤ x`
(Shoup's `g(m)` for integers `m ≥ 2`). It is `1` (the empty product) for `x < 2`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.6, unnumbered.
Catalogue: nt-not-g-m-product-of-1-1-p-over-primes-p-m. -/
def mertensProduct (x : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)

end Real

namespace Complex

/-- `f` (given on the half-plane `Re s > 1`) has **zero-free continuation to `Re s > σ`**: every
function `F` holomorphic on `{s : Re s > σ, s ≠ 1}` that agrees with `f` on `Re s > 1` has no
zero there. The point `s = 1` (the pole of a zeta function) is removed; the values of `f` off
`Re s > 1` are ignored.
See more: Lenstra, *Algorithms in algebraic number theory*, Bull. AMS 26 (1992), §1, unnumbered.
See more: Buhler–Stevenhagen (eds.), *Algorithmic Number Theory*, MSRI Publ. 44, §8, pp. 18–19, prose.
Catalogue: nt-def-generalized-riemann-hypothesis. -/
def HasZeroFreeContinuation (f : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {s | σ < s.re ∧ s ≠ 1} →
    Set.EqOn F f {s | 1 < s.re} → ∀ s : ℂ, σ < s.re → s ≠ 1 → F s ≠ 0

end Complex

namespace NumberField

/-- The **generalized Riemann hypothesis**: for every number field `K`, the Dedekind zeta
function `ζ_K(s) = Σ_a N(a)^{-s}`, continued analytically from `Re s > 1`, has no zero with
real part greater than `1/2`.
See more: Lenstra, *Algorithms in algebraic number theory*, Bull. AMS 26 (1992), §1, unnumbered.
See more: Buhler–Stevenhagen (eds.), *Algorithmic Number Theory*, MSRI Publ. 44, §8, pp. 18–19,
prose.
Catalogue: nt-def-generalized-riemann-hypothesis. -/
def GeneralizedRiemannHypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Complex.HasZeroFreeContinuation (dedekindZeta K) (1 / 2)

end NumberField

end
