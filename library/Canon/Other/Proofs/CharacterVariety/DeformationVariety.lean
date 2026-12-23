import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# The deformation variety of a knot and essential equality of plane varieties

The deformation variety of a knot consists of the eigenvalues of longitude and meridian in its
representations into `SL(2, ℂ)`. Two plane varieties are compared through their one-dimensional
irreducible components, lines on which `M` is constant being disregarded on one side.

Points of the plane are pairs `(l, m)`, and in `ℂ[X][X]` the outer variable is `L`, the inner
one `M`, as for the A-polynomial.
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

/-- The ideal of the polynomials in `L` and `M` that vanish on a set of pairs `(l, m)`. -/
def planeVanishingIdeal (S : Set (ℂ × ℂ)) : Ideal ℂ[X][X] where
  carrier := {p | ∀ x ∈ S, p.evalEval x.2 x.1 = 0}
  add_mem' hp hq x hx := by simp [hp x hx, hq x hx]
  zero_mem' x _ := by simp
  smul_mem' r p hp x hx := by simp [hp x hx]

/-- The union of the one-dimensional irreducible components of the Zariski closure of a set of
pairs of complex numbers: the zeros of those minimal primes over its vanishing ideal whose
quotient ring has Krull dimension one.


-/
def curvePart (S : Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  {x | ∃ P ∈ (planeVanishingIdeal S).minimalPrimes, ringKrullDim (ℂ[X][X] ⧸ P) = 1 ∧
    ∀ p ∈ P, p.evalEval x.2 x.1 = 0}

/-- `V` is essentially equal to `W`: the one-dimensional part of the closure of `V` is that of `W`
together with finitely many lines on which the coordinate `m` of `(l, m)` is constant.


-/
def EssentiallyEqual (V W : Set (ℂ × ℂ)) : Prop :=
  ∃ F : Finset ℂ, curvePart V = curvePart W ∪ {x | x.2 ∈ F}

/-- `V` is the deformation variety of the knot `K`: the Zariski closure in `ℂ²` of the pairs
`(l, m)` of upper left entries of longitude and meridian in the representations of the knot group
that are upper triangular on the boundary torus, read in a Seifert-framed tube about the knot.


-/
def IsDeformationVariety (K : Set SphereThree) (V : Set (ℂ × ℂ)) : Prop :=
  ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
    IsSeifertFramed τ ∧ tubeCore τ = K ∧
      V = planeZariskiClosure (eigenvalueSet hτ.meridianClass hτ.longitudeClass)

end Canon.CharacterVariety
