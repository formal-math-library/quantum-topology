import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Complexes of finite length of formal direct sums

For a preadditive category `C`, the complexes of finite length over its additive closure, and
their homotopy equivalence.
-/

namespace CategoryTheory

universe v u

/-- The complexes of finite length over the additive closure of `C`: those with finitely many
summands over all degrees.



-/
abbrev finiteLengthComplexes (C : Type u) [Category.{v} C] [Preadditive C] :
    ObjectProperty (CochainComplex (Mat_ C) ℤ) :=
  fun K => Finite (Σ r, (K.X r).ι)

/-- The category `Kom(Mat(C))` of complexes of finite length of formal direct sums of objects of
`C`, with all maps of complexes between them.



-/
abbrev FiniteLengthComplex (C : Type u) [Category.{v} C] [Preadditive C] : Type _ :=
  (finiteLengthComplexes C).FullSubcategory

namespace FiniteLengthComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The underlying complex of a complex of finite length. -/
abbrev toComplex (K : FiniteLengthComplex C) : CochainComplex (Mat_ C) ℤ :=
  K.obj

/-- Homotopy equivalence of complexes of finite length, isomorphism in `Kom/h`.

-/
def IsHomotopyEquivalent (K L : FiniteLengthComplex C) : Prop :=
  Nonempty (HomotopyEquiv K.toComplex L.toComplex)

end FiniteLengthComplex

end CategoryTheory
