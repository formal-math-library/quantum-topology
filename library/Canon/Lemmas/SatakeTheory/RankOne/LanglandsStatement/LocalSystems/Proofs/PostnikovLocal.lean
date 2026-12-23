import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Proofs.ChartLocality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Proofs.ClassifyingPostnikovLocal

/-!
# Classifying stacks and local systems are Postnikov local

Over a field of characteristic zero the classifying stack of an affine group of finite type is
Postnikov local, its loops at the trivial torsor being the group, and so is the stack of local
systems of such a group on a separated scheme locally of finite type.

## Main results

* `DerivedGeometry.isPostnikovLocal_classifyingStack`
* `LanglandsStatement.isPostnikovLocal_localSystems`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat

noncomputable section

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

namespace SatakeTheory.RankOne

/-- **The classifying stack of an affine group of finite type is Postnikov local.** -/
theorem DerivedGeometry.isPostnikovLocal_classifyingStack {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) :
    IsPostnikovLocal Z.obj :=
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  isPostnikovLocal_of_isClassifyingStack (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη _)

/-- **Local systems are Postnikov local**: maps out of the de Rham prestack of a separated scheme
locally of finite type into a classifying stack of an affine group of finite type. -/
theorem LanglandsStatement.isPostnikovLocal_localSystems (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) :
    IsPostnikovLocal (LanglandsStatement.localSystems X Z).obj :=
  isPostnikovLocal_mappingFibration_schemeDeRham (isEquivalence_toAnimated k) X Z.property
    (isPostnikovLocal_classifyingStack hη)

end SatakeTheory.RankOne

end
