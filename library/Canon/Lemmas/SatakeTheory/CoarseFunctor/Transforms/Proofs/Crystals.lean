import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# The monoidal triangulated category of crystals on a prestack

The homotopy category of crystals on a prestack in groupoids over a field of characteristic zero is
linear, triangulated and symmetric monoidal, with exact tensor products that preserve coproducts.
Pullback is monoidal, exact and linear.

## Main definitions

* `SatakeTheory.Transforms.Crystals`: the category, with `SatakeTheory.Transforms.Crystals.pull`.
* `SatakeTheory.Transforms.Crystals.toStable`: the comparison with `StableHomotopy`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- The monoidal homotopy category of crystals on a prestack in groupoids. -/
def Crystals (X : ClassicalPrestack k) : Type (u + 1) := sheafColours X.deRham

namespace Crystals

section Instances

variable (X : ClassicalPrestack k)

instance : Category (Crystals X) := inferInstanceAs (Category (sheafColours X.deRham))

instance : MonoidalCategory (Crystals X) :=
  inferInstanceAs (MonoidalCategory (sheafColours X.deRham))

instance : SymmetricCategory (Crystals X) :=
  inferInstanceAs (SymmetricCategory (sheafColours X.deRham))

instance : Preadditive (Crystals X) :=
  have := quasicategory_dgAlgebra k
  preadditiveColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance : Linear k (Crystals X) :=
  have := quasicategory_dgAlgebra k
  linearColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance : MonoidalPreadditive (Crystals X) :=
  have := quasicategory_dgAlgebra k
  monoidalPreadditiveColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance : MonoidalLinear k (Crystals X) :=
  have := quasicategory_dgAlgebra k
  monoidalLinearColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance : HasShift (Crystals X) ℤ :=
  have := quasicategory_dgAlgebra k
  hasShiftColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance : HasZeroObject (Crystals X) :=
  have := quasicategory_dgAlgebra k
  hasZeroObjectColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance (n : ℤ) : (shiftFunctor (Crystals X) n).Additive :=
  have := quasicategory_dgAlgebra k
  additiveShiftColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham n

instance : Pretriangulated (Crystals X) :=
  have := quasicategory_dgAlgebra k
  pretriangulatedColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance : IsTriangulated (Crystals X) :=
  have := quasicategory_dgAlgebra k
  isTriangulatedColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

instance : HasCoproducts.{u} (Crystals X) :=
  have := quasicategory_dgAlgebra k
  hasCoproductsColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham

variable {X} (K : Crystals X)

instance : (tensorLeft K).CommShift ℤ :=
  have := quasicategory_dgAlgebra k
  commShiftLeftColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham K

instance : (tensorRight K).CommShift ℤ :=
  have := quasicategory_dgAlgebra k
  commShiftRightColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham K

instance : (tensorLeft K).IsTriangulated :=
  have := quasicategory_dgAlgebra k
  isTriangulatedLeftColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham K

instance : (tensorRight K).IsTriangulated :=
  have := quasicategory_dgAlgebra k
  isTriangulatedRightColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham K

instance (J : Type u) : PreservesColimitsOfShape (Discrete J) (tensorRight K) :=
  have := quasicategory_dgAlgebra k
  preservesCoproducts_tensorRight (hm := isCoCartesianFamily_moduleFamilyProj k)
    (Y := X.deRham) K J

end Instances

variable {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- The pullback of crystals. -/
def pull : Crystals Y ⥤ Crystals X := colourPullback (deRhamMap f)

instance : (pull f).Monoidal := inferInstanceAs (colourPullback (deRhamMap f)).Monoidal

instance : (pull f).Braided := inferInstanceAs (colourPullback (deRhamMap f)).Braided

instance : (pull f).CommShift ℤ :=
  have := quasicategory_dgAlgebra k
  commShiftPullback (isCoCartesianFamily_moduleFamilyProj k) (deRhamMap f)

instance : (pull f).IsTriangulated :=
  have := quasicategory_dgAlgebra k
  isTriangulated_pullbackColourMap (isCoCartesianFamily_moduleFamilyProj k) (deRhamMap f)

instance : (pull f).Additive := inferInstance

instance (J : Type u) : PreservesColimitsOfShape (Discrete J) (pull f) :=
  have := quasicategory_dgAlgebra k
  Tori.preservesCoproducts_pullbackColourMap (hq := isCoCartesianFamily_moduleFamilyProj k)
    (deRhamMap f) J

instance : (pull f).Linear k :=
  have := quasicategory_dgAlgebra k
  linear_pullbackColourMap (isCoCartesianFamily_moduleFamilyProj k) (deRhamMap f)

section Comparison

variable (X : ClassicalPrestack k)

/-- The comparison of the homotopy category of crystals with the monoidal one. -/
def ofStable : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ Crystals X :=
  toSheafColours X.deRham

instance : (ofStable X).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor X.deRham)

instance : (ofStable X).CommShift ℤ :=
  have := quasicategory_dgAlgebra k
  (chosenColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham).commShift

instance : (ofStable X).IsTriangulated :=
  have := quasicategory_dgAlgebra k
  (chosenColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham).isTriangulated

attribute [local instance] preadditiveColours linearColours in
instance : (ofStable X).Linear k :=
  have := quasicategory_dgAlgebra k
  inferInstanceAs ((toColours (isCoCartesianFamily_moduleFamilyProj k) X.deRham).Linear k)

/-- The inverse comparison. -/
def toStable : Crystals X ⥤ StableHomotopy (isStableCategory_qcoh X.deRham) :=
  (ofStable X).inv

/-- The comparisons form an adjoint equivalence. -/
def stableAdjunction : ofStable X ⊣ toStable X := (ofStable X).asEquivalence.toAdjunction

instance : (toStable X).IsEquivalence := inferInstanceAs (ofStable X).inv.IsEquivalence

instance : (toStable X).CommShift ℤ := (stableAdjunction X).rightAdjointCommShift ℤ

instance : (toStable X).IsTriangulated :=
  have := (stableAdjunction X).commShift_of_leftAdjoint ℤ
  (stableAdjunction X).isTriangulated_rightAdjoint

instance : (toStable X).Linear k :=
  have : (ofStable X).asEquivalence.functor.Linear k := inferInstanceAs ((ofStable X).Linear k)
  Equivalence.inverseLinear k (ofStable X).asEquivalence

end Comparison

end Crystals

end SatakeTheory.Transforms

end
