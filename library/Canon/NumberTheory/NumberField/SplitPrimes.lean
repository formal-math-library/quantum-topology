import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification

namespace NumberField

open IsDedekindDomain

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- `Spl(L/K)`: the set of primes `𝔭` of the number field `K` (nonzero prime ideals of `𝒪_K`)
that split completely in the extension `L/K`: every prime `𝔓` of `𝒪_L` lying over `𝔭` has
ramification index `e(𝔓/𝔭) = 1` and residue degree `f(𝔓/𝔭) = 1`, equivalently (fundamental
identity) `𝔭𝒪_L` is a product of `[L : K]` distinct primes of `𝒪_L`.
See more: Sharifi, Algebraic Number Theory, Theorem 7.1.14; Sutherland, 18.785 Number Theory I,
Lecture 7 (Fall 2019), Proposition 7.19; Conrad, History of class field theory.
Catalogue: nt-def-the-sets-spl-l-k-and-spl-l-k-of-split-primes. -/
def completelySplitPrimes : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ P ∈ v.asIdeal.primesOver (𝓞 L),
    P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1}

/-- `Spl°(L/K)`: the set of primes `𝔭` of the number field `K` (nonzero prime ideals of `𝒪_K`)
having at least one split factor in `L`, i.e. some prime `𝔓` of `𝒪_L` lying over `𝔭` with
ramification index `e(𝔓/𝔭) = 1` and residue degree `f(𝔓/𝔭) = 1` (a degree-one unramified prime
of `L` above `𝔭`). It contains `Spl(L/K)`, with equality when `L/K` is Galois.
See more: Sharifi, Algebraic Number Theory, Theorem 7.1.14; Sutherland, 18.785 Number Theory I,
Lecture 7 (Fall 2019), Proposition 7.19; Conrad, History of class field theory.
Catalogue: nt-def-the-sets-spl-l-k-and-spl-l-k-of-split-primes. -/
def primesWithSplitFactor : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ P ∈ v.asIdeal.primesOver (𝓞 L),
    P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1}

variable {K L}

/-- Membership in `Spl(L/K)`: every prime of `𝒪_L` above `v` has `e = f = 1`.
See more: Sharifi, Algebraic Number Theory, Theorem 7.1.14; Sutherland, 18.785 Number Theory I,
Lecture 7 (Fall 2019), Proposition 7.19; Conrad, History of class field theory.
Catalogue: nt-def-the-sets-spl-l-k-and-spl-l-k-of-split-primes. -/
@[simp]
theorem mem_completelySplitPrimes (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ completelySplitPrimes K L ↔ ∀ P ∈ v.asIdeal.primesOver (𝓞 L),
      P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1 :=
  Iff.rfl

/-- Membership in `Spl°(L/K)`: some prime of `𝒪_L` above `v` has `e = f = 1`.
See more: Sharifi, Algebraic Number Theory, Theorem 7.1.14; Sutherland, 18.785 Number Theory I,
Lecture 7 (Fall 2019), Proposition 7.19; Conrad, History of class field theory.
Catalogue: nt-def-the-sets-spl-l-k-and-spl-l-k-of-split-primes. -/
@[simp]
theorem mem_primesWithSplitFactor (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ primesWithSplitFactor K L ↔ ∃ P ∈ v.asIdeal.primesOver (𝓞 L),
      P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1 :=
  Iff.rfl

end NumberField
