import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.NegatedShifts

/-!
# Half-twisted crystals of shifted crystals

The half-twisted crystal of a positive shift of a crystal on loops is the shift of its half-twisted
crystal. So constant sheaves that shift move through half-twisted crystals.

## Main results

* `MainEquivalence.isShift_rootedCrystals`: half-twisted crystals keep positive shifts.
* `MainEquivalence.sheafClass_rootedCrystals_of_isShift`: their classes, for constant sheaves that
  shift.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral SSet SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
  SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafClass pullbackClass)
open SatakeTheory.LocalHecke (localFibre inputCentre_mul_self)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ) {I : Type} [Nonempty I]
  (c : I → ChainNode ρ) {n : ℕ} {M N : Crystals (loopPrestack k H I)}
  (h : IsShift (Prestack.QCoh (loopPrestack k H I).deRham : SSet.{u + 1}) n M.as.as N.as.as)

include h

/-- **Half-twisted crystals keep positive shifts** of crystals on loops. -/
theorem isShift_rootedCrystals :
    IsShift (Prestack.QCoh (localFibre hL ρ).deRham : SSet.{u + 1}) n
      ((rootedCrystals hH 𝒜 F hρ hL c).obj M).as.as
      ((rootedCrystals hH 𝒜 F hρ hL c).obj N).as.as := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  have hS := Prestack.isStableCategory_qcoh (spinorChains hH 𝒜 F hρ).deRham
  let R := rootedCrystals hH 𝒜 F hρ hL c
  obtain ⟨y, hy⟩ := DerivedFoundations.exists_isShift
    (Prestack.isStableCategory_qcoh (localFibre hL ρ).deRham) n (R.obj M).as.as
  have hy' := (hy y).2 ⟨Iso.refl _⟩
  have hn : negatedAtInputs hL ρ (hoObj y) := fun a =>
    negatedCrystals_of_isShift (inputCentre_mul_self hL a.2.1) hy'
      (negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c M a)
  let := suspensionHasShift hS
  obtain ⟨i⟩ := (isShift_iff (suspensionShiftIso hS) hS n _ _).1
    (isShift_underlyingPullback (deRhamMap (spinorRoots hH 𝒜 F hρ hL)) hy')
  obtain ⟨j⟩ := (isShift_iff (suspensionShiftIso hS) hS n _ _).1
    (isShift_underlyingPullback (deRhamMap (spinorLoops hH 𝒜 F hρ c)) h)
  let e := rootedCrystalsIso hH 𝒜 F hρ hL c
  let K := (negatedEquivalence hH 𝒜 F hρ hL).functor
  exact (hy _).2 ⟨(negatedAtInputs hL ρ).ι.mapIso (K.preimageIso (X := ⟨_, hn⟩)
    (Y := ⟨_, negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c N⟩) (i.symm ≪≫
      (shiftFunctor (StableHomotopy hS) (n : ℤ)).mapIso (e.app M) ≪≫ j ≪≫ (e.app N).symm))⟩

/-- **Constant sheaves that shift** move through half-twisted crystals. -/
theorem sheafClass_rootedCrystals_of_isShift {J : Discrete ℕ ⥤ sheafColours (Prestack.point k)}
    (hJ : ∀ (Y : Prestack k) (n : ℕ) (M N : Prestack.qcohHo.obj (Opposite.op Y)),
      IsShift (Prestack.QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
        Nonempty ((toSheafColours Y).obj M ⊗
          (colourPullback (Prestack.toPoint Y)).obj (J.obj ⟨n⟩) ≅ (toSheafColours Y).obj N)) :
    sheafClass ((rootedCrystals hH 𝒜 F hρ hL c).obj N).as.as =
      sheafClass ((rootedCrystals hH 𝒜 F hρ hL c).obj M).as.as *
        pullbackClass (Prestack.toPoint _) (toSkeleton (J.obj ⟨n⟩)) := by
  obtain ⟨i⟩ := hJ _ n _ _ (isShift_rootedCrystals hH 𝒜 F hL hρ c h)
  rw [← toSkeleton_colourPullback]
  exact (Quotient.sound ⟨i⟩ : toSkeleton _ = toSkeleton _).symm.trans
    (Skeleton.toSkeleton_tensorObj _ _)

end MainEquivalence

end
