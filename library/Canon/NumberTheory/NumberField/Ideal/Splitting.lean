import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia

namespace Ideal

variable {A : Type*} [CommRing A] (p : Ideal A) (B : Type*) [CommRing B] [Algebra A B]

/-- A prime ideal `p` of `A` *ramifies* (is *ramified*) in `B` if in the factorisation
`pB = P₁^{e₁} ⋯ P_g^{e_g}` some ramification index `eᵢ = e(Pᵢ/p)` exceeds `1`; here: some prime
`P` of `B` lying over `p` has `Ideal.ramificationIdx P A > 1`. Otherwise `p` is unramified in `B`
(equivalently in `L`).
See more: Sharifi, Algebraic Number Theory, Definition 2.5.2(a); Definition 2.5.6 (ramification index,
ramified prime).
See more: Sharifi, Algebraic Number Theory, Definition 2.5.2; Sharifi, Abstract Algebra, 11.11
(residue class degree).
See more: Sharifi, Algebraic Number Theory, Definition 2.5.6 (ramification index and residue degree).
Original citation: Milne, Class Field Theory, p. 1.
See more: Sharifi, Algebraic Number Theory, Definition 2.5.2(a) and following remark (ramified prime);
Sutherland, 18.785 Number theory I, Lecture 5 (Fall 2021), Definition 5.37.
Catalogue: nt-def-ramification-index-2. -/
def IsRamifiedIn : Prop :=
  ∃ P ∈ p.primesOver B, 1 < P.ramificationIdx A

/-- A prime ideal `p` of `A` *splits completely* (*splits*) in `B` if in the factorisation
`pB = P₁^{e₁} ⋯ P_g^{e_g}` every ramification index and every residue degree is `1`:
`e(Pᵢ/p) = f(Pᵢ/p) = 1` for all `i`; here: for every prime `P` of `B` lying over `p`. In the
sources' setting this means `pB` is a product of `[L : K]` distinct primes.
Original citation: Milne, Algebraic Number Theory, p. 59.
See more: Sutherland, 18.785 Number Theory I, Lecture 5 (Fall 2021), Definition 5.37 (split and inert
primes).
Original citation: Milne, Class Field Theory, p. 2.
See more: Sutherland, 18.785 Number theory I, Lecture 5 (Fall 2021), Definition 5.37 (splits
completely); Sharifi, Algebraic Number Theory, Corollary 3.1.22.
Catalogue: nt-def-split-and-inert-primes. -/
def SplitsCompletelyIn : Prop :=
  ∀ P ∈ p.primesOver B, P.ramificationIdx A = 1 ∧ P.inertiaDeg A = 1

/-- A prime ideal `p` of `A` is *inert* (*remains prime*) in `B` if the extended ideal `pB` is
itself a prime ideal of `B`; then `g = 1 = e` and `f = [L : K]`.
Original citation: Milne, Algebraic Number Theory, p. 59.
See more: Sutherland, 18.785 Number Theory I, Lecture 5 (Fall 2021), Definition 5.37 (split and inert
primes).
Catalogue: nt-def-split-and-inert-primes. -/
def IsInertIn : Prop :=
  (p.map (algebraMap A B)).IsPrime

end Ideal
