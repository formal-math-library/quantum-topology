import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading

/-!
# Tuples of sheaves by their values

Tuples of sheaves on a prestack are given by their values at its points, with their tensor products
and inverse images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valueTensor`: the tuples of values.
* `SatakeTheory.MainEquivalence.toValues`: the values of tuples of sheaves.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat InfinityCat.Operators
  SatakeTheory.CoarseFunctor InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- Tuples of sheaves on a prestack, given by their values at its points. -/
@[reducible] def valueTensor (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
  haveI := quasicategory_dgAlgebra k
  constantMonoidal (Prestack.leftFibrations_dgPointsAlgebra Y)
    (isCoCartesianFamily_moduleFamilyProj k).1 (hasPartitionExtensions_moduleFamilyProj k)

/-- The values of tuples of sheaves. -/
def toValues (Y : Prestack k) : (sheafTensor Y).total ⟶ (valueTensor Y).total :=
  haveI := quasicategory_dgAlgebra k
  toPointwise (isCoCartesianFamily_moduleFamilyProj k) (Prestack.dgPoints.algebra Y)

/-- They keep tensor products. -/
theorem isSymmetricMonoidalFunctor_toValues (Y : Prestack k) :
    IsSymmetricMonoidalFunctor (sheafTensor Y) (valueTensor Y) (toValues Y) :=
  haveI := quasicategory_dgAlgebra k
  isSymMonFunctor_toPointwise (isCoCartesianFamily_moduleFamilyProj k) Y

/-- Inverse images of tuples of values. -/
@[reducible] def pullValues (f : X ⟶ Y) : (valueTensor Y).total ⟶ (valueTensor X).total :=
  constantFamily.pullback (Prestack.dgPoints.algebra Y) (moduleFamilyProj k)
    (Prestack.dgPointsMap f) (Prestack.dgPointsMap_algebra f)

/-- Inverse images keep tensor products. -/
theorem isSymmetricMonoidalFunctor_pullValues (f : X ⟶ Y) :
    IsSymmetricMonoidalFunctor (valueTensor Y) (valueTensor X) (pullValues f) :=
  haveI := quasicategory_dgAlgebra k
  ⟨rfl, fun _ => isCoCartesianEdge_constantPullback (Prestack.leftFibrations_dgPointsAlgebra _)
    (Prestack.leftFibrations_dgPointsAlgebra _) (isCoCartesianFamily_moduleFamilyProj k).1
      (hasPartitionExtensions_moduleFamilyProj k) _ _⟩

/-- The values of inverse images. -/
theorem toValues_pullValues (f : X ⟶ Y) :
    toValues Y ≫ pullValues f = Prestack.pullback f ≫ toValues X :=
  haveI := quasicategory_dgAlgebra k
  ((exists_constantTuples (isCoCartesianFamily_moduleFamilyProj k).1
    (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.1 _ _ _
      (Prestack.dgPointsMap_algebra f)).trans (congrArg (· ≫ toValues X)
        (LanglandsTheory.sectionsPullback_dgPointsMap f))

/-- Sheaves are given by their values. -/
instance (Y : Prestack k) :
    (colourMap (isSymmetricMonoidalFunctor_toValues Y)).IsEquivalence :=
  haveI := quasicategory_dgAlgebra k
  isEquivalence_homotopyColours (Prestack.leftFibrations_dgPointsAlgebra Y)
    (isCoCartesianFamily_moduleFamilyProj k).1 (hasPartitionExtensions_moduleFamilyProj k)
    (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _)
    (isSymMonFunctor_toPointwise (isCoCartesianFamily_moduleFamilyProj k) _)
    ((exists_constantTuples (isCoCartesianFamily_moduleFamilyProj k).1
      (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _)

end SatakeTheory.MainEquivalence

end
