import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducibleUnits
import Canon.Lemmas.MainEquivalence.Slice.Proofs.ClassUnits

/-!
# Langlands data at families of local systems

The left adjoint of the Langlands functor of a datum is fully faithful at the reducible local
systems and in their classes, if this is known for the groups with less simple roots.  Its values at
smooth families of irreducible local systems are finite.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.isFiniteFrom_of_isIrreducible`
* `SatakeTheory.MainEquivalence.LanglandsDatum.hasUnitAt_of_not_isIrreducible`
* `SatakeTheory.MainEquivalence.LanglandsDatum.hasUnitAt_of_sameClass`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} (hf : IsLocalSystemDictionary D.η f)

include hG hGd hdual hf

/-- The values at a smooth family of irreducible local systems are finite. -/
theorem isFiniteFrom_of_isIrreducible [LieAlgebra.IsKilling k (PointDerivation k Hd)]
    (C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))) (hC : C.IsIrreducible)
    (hC' : Algebra.Smooth k C.toBunPoint.algebra)
    (Q : StableHomotopy (isStableCategory_qcoh _) ⥤ D.Sheaves)
    (adjQ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f C)) ⊣ Q) (i : ℤ) :
    IsFiniteFrom (Q ⋙ D.e) (D.vacuum⟦i⟧) (hoObj (structureSheaf _)) :=
  MainEquivalence.isFiniteFrom_of_isIrreducible D.nonempty_iso hG hGd hdual
    D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits
    D.hasLanglandsLaws D.adj hf hC adjQ i

variable (hM : HasSmallerInvertibleUnits X P.simpleRoots.ncard)
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

include hM

/-- The left adjoint is fully faithful at the reducible local systems. -/
theorem hasUnitAt_of_not_isIrreducible (hA : IsField A.toBunPoint.algebra)
    (hA' : ¬ A.IsIrreducible) : HasUnitAt D.e f A :=
  MainEquivalence.hasUnitAt_of_not_isIrreducible D.isLocallyFreeOfRank D.nonempty_iso hG hGd hdual
    D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits
    D.hasLanglandsLaws D.adj hf hM hA hA'

/-- If `G` is simply connected, the left adjoint is fully faithful at the irreducible local systems
with a reducible one in their class. -/
theorem hasUnitAt_of_sameClass [LieAlgebra.IsKilling k (PointDerivation k Hd)]
    {B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) (hA : IsClosedPoint A) (hA' : A.IsIrreducible)
    (hB : IsClosedPoint B) (hB' : ¬ B.IsIrreducible) (h : A.toBunPoint.SameClass B.toBunPoint) :
    HasUnitAt D.e f A :=
  MainEquivalence.hasUnitAt_of_sameClass D.isLocallyFreeOfRank D.nonempty_iso hG hGd hdual
    D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits
    D.hasLanglandsLaws D.adj hf hP
    (fun _ => D.hasUnitAt_of_not_isIrreducible hG hGd hdual hf hM) hA hA' hB hB' h

end SatakeTheory.MainEquivalence.LanglandsDatum

end
