import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Curves in affine varieties and their ideal points

An irreducible curve in the affine variety with coordinate `ℂ`-algebra `R` is given by a prime
ideal `P` whose quotient is a one-dimensional `ℂ`-algebra of finite type. The points of its smooth
projective model are the valuation rings of its function field, the residue field `P.ResidueField`
of the prime, that contain the constants, and the ideal points are those at which some regular
function of the curve has a pole.
-/

namespace Canon.CharacterVariety

variable {R : Type*} [CommRing R]

/-- `P` is the ideal of an irreducible affine curve in the variety with coordinate algebra `R`:
a prime ideal whose quotient is a finitely generated `ℂ`-algebra of Krull dimension one.


-/
structure IsCurve [Algebra ℂ R] (P : Ideal R) : Prop where
  isPrime : P.IsPrime
  finiteType : Algebra.FiniteType ℂ (R ⧸ P)
  dim_eq_one : ringKrullDim (R ⧸ P) = 1

/-- A closed point of the smooth projective model of the curve of `P`, given by its local ring:
`P` is a curve and `O` is a valuation subring of the function field `P.ResidueField` which contains
the constants and is not the whole field.



-/
structure IsSmoothModelPoint [Algebra ℂ R] (P : Ideal R) [P.IsPrime]
    (O : ValuationSubring P.ResidueField) : Prop where
  isCurve : IsCurve P
  algebraMap_mem : ∀ c : ℂ, algebraMap ℂ P.ResidueField c ∈ O
  ne_top : O ≠ ⊤

/-- A regular function `f` is regular (has no pole) at a point of the smooth projective model
when its restriction to the curve lies in the local ring of that point.

-/
def IsRegularAt (P : Ideal R) [P.IsPrime] (O : ValuationSubring P.ResidueField) (f : R) : Prop :=
  algebraMap R P.ResidueField f ∈ O

/-- An ideal point of the curve of `P`: a point of the smooth projective model at which the
birational map to the affine curve is undefined, that is, at which some regular function of the
curve is not regular.


-/
structure IsIdealPoint [Algebra ℂ R] (P : Ideal R) [P.IsPrime]
    (O : ValuationSubring P.ResidueField) : Prop extends IsSmoothModelPoint P O where
  exists_pole : ∃ f : R, ¬ IsRegularAt P O f

end Canon.CharacterVariety
