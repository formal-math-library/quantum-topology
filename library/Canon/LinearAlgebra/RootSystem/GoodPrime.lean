import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# The highest short root, good primes and very good primes

For a crystallographic root pairing `P` with a base `b`:

* `RootPairing.Base.IsHighestShortRoot`: the root `αᵢ` is the highest short root `α₀`;
* `RootPairing.Base.IsGoodPrime`: the prime `p` is good;
* `RootPairing.Base.IsVeryGoodPrime`: the prime `p` is very good.

The dominance order is `λ ≥ μ` when `λ - μ` is a sum of simple roots of `b`.
-/

noncomputable section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base)

variable [CharZero R]

/-- The root `αᵢ = P.root i` is the highest short root for the base `b`: it is short, which is
stated as `|⟨αᵢ, αⱼ^∨⟩| ≤ |⟨αⱼ, αᵢ^∨⟩|` for every root `αⱼ`, and for every short root `αⱼ` the
difference `αᵢ - αⱼ` is a sum of simple roots of `b`.

See more: andersen-jantzen-soergel p.14
Convention: a short root is given by the pairing inequality above and not by a length; in an irreducible root pairing with an invariant positive form the two agree (`RootPairing.Base.isHighestShortRoot_iff_rootLength`). -/
def IsHighestShortRoot [CharZero R] (i : ι) : Prop :=
  (∀ j, |P.pairingIn ℤ i j| ≤ |P.pairingIn ℤ j i|) ∧
    ∀ j, (∀ k, |P.pairingIn ℤ j k| ≤ |P.pairingIn ℤ k j|) →
      P.root i - P.root j ∈ AddSubmonoid.closure (P.root '' b.support)

/-- The natural number `p` is a good prime for the base `b`: it is prime and divides no nonzero
coefficient, in the simple roots of `b`, of a root that is maximal for the dominance order. -/
def IsGoodPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∀ i, (∀ j, P.root j - P.root i ∈ AddSubmonoid.closure (P.root '' b.support) → j = i) →
    ∀ k : b.support, (p : ℤ) ∣ b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) k →
      b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) k = 0

/-- The natural number `p` is a very good prime for the base `b`: it is a good prime that does
not divide the determinant of the Cartan matrix of `b`. -/
def IsVeryGoodPrime [DecidableEq ι] (p : ℕ) : Prop :=
  b.IsGoodPrime p ∧ ¬ (p : ℤ) ∣ b.cartanMatrix.det

end RootPairing.Base
