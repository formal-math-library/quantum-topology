import Canon.Other.Proofs.DiagramAlgebra.QuiverHeckeCategory
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandBlocks

/-!
# Classes of the divided powers in the ungraded quiver Hecke category

In the ring of split Grothendieck classes of the monoidal category of quiver Hecke algebras, over
any commutative ring and for any parameters, the classes `x i r` of the divided powers satisfy
`x i 0 = 1` and `x i a * x i b = (a + b).choose a • x i (a + b)`.

## Main definitions

* `Canon.quiverHeckeDividedClass P i r`

## Main statements

* `Canon.quiverHeckeDividedClass_zero`, `Canon.quiverHeckeDividedClass_mul`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe u

variable {I : Type u} {k : Type*} [CommRing k] {C : GeneralizedCartanMatrix I}
  (P : TwoKacMoodyParameters C k)

open TwoPresentation

/-- The class of the divided power `E i ^ (r)` in the ring of classes. -/
def quiverHeckeDividedClass (i : I) (r : ℕ) : (quiverHeckeCategory P).MonoidalK0Ring :=
  K0.of (quiverHeckeDividedPower P i r)

variable (i : I)

/-- The dot and crossing of one colour in the quiver Hecke category. -/
lemma isNilHeckeStrand_quiverHeckeCategory :
    (quiverHeckeCategory P).IsNilHeckeStrand i (QuiverHecke.Generator.dot i)
      (QuiverHecke.Generator.cross i i) :=
  QuiverHecke.isNilHeckeStrand P.Q_self i

lemma quiverHeckeDividedPower_eq_strandSummand (r : ℕ) :
    quiverHeckeDividedPower P i r =
      (isNilHeckeStrand_quiverHeckeCategory P i).strandSummand r (Subsingleton.elim _ _) :=
  rfl

/-- The product of the classes of divided powers of one colour. -/
theorem quiverHeckeDividedClass_mul (a b : ℕ) :
    quiverHeckeDividedClass P i a * quiverHeckeDividedClass P i b =
      (a + b).choose a • quiverHeckeDividedClass P i (a + b) :=
  (K0.mul_of_of _ _).trans
    ((isNilHeckeStrand_quiverHeckeCategory P i).of_hcomp_strandSummand a b _ _ _)

/-- The class of the zeroth divided power is `1`. -/
theorem quiverHeckeDividedClass_zero : quiverHeckeDividedClass P i 0 = 1 := by
  refine Eq.trans ?_
    (ofPath_eq_pathSummand (S := quiverHeckeCategory P) (lam := PUnit.unit) (mu := PUnit.unit) []
      (Subsingleton.elim _ _)).symm
  refine congrArg K0.of ?_
  simp only [quiverHeckeDividedPower, QuiverHecke.dividedSummand, pathSummand, List.replicate_zero]
  congr 1
  refine congrArg (Mat_.embedding _).map (ShiftedPath.homMk_eq _ _ ?_)
  simp only [QuiverHecke.dividedIdempotent, GradedTwoQuiver.staircaseLongest, staircase,
    longestWord, mul_one]
  exact Congr.refl _

end Canon

end
