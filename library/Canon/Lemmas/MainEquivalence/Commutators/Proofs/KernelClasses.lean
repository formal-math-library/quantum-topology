import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CarriedSteps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours

/-!
# The crystal of the image of a representation

A Satake functor takes the sheaf of a representation for one label to a half-twisted sheaf.  Its
crystal on the chains of one step is the kernel of the representation, up to a line.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUnit_toSkeleton_colourCrystals`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral SatakeTheory.LocalHecke Simplicial
  LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))

include hS in
/-- **The crystal of the image of a representation** is its kernel, up to a line. -/
theorem exists_isUnit_toSkeleton_colourCrystals {U : FDComod.{u, u} k Hd}
    {𝒥 : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (h𝒥 : IsKernelUpToLine hL η S U 𝒥) {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero U) c)
    {A : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    (hA : toSkeleton A = pullbackClass (Tori.entryValue X BG ⟨0⟩) c) :
    ∃ d : SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham, IsUnit d ∧
      toSkeleton ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).obj
        ((colourImage (spreadReading X BG) hΦ 0).obj A)) = d * sheafClass 𝒥.as.as := by
  let L := toSheafColours (spreadPrestack X BG (Labels.{u} 0))
  have : L.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  obtain ⟨O, hO⟩ := HomotopyCategory.mk_surjective (L.objPreimage A)
  let a : L.obj (HomotopyCategory.mk O) ≅ A := L.mapIso (eqToIso hO) ≪≫ L.objObjPreimageIso A
  have hO' : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c :=
    (congr_toSkeleton_of_iso a).trans hA
  have hv := isGivenByRepresentation_ofComodule hc hO'
  let v := ((fromSpreadSheaves X BG 0).app _ O).1
  let M := S.app _ v
  let y : (twistedIndex k H X).Fiber (wholeObj.{u} 0) :=
    (hoToFiber X hH 0).obj ((hoSatake hH hS 0).obj (HomotopyCategory.mk O))
  have e₁ := congr_toSkeleton_of_iso ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).mapIso
    (heckeImageIso hH hS hΦ a))
  have e₂ := toSkeleton_colourCrystals hL hH (0 : Fin 1) y
  obtain ⟨l, hl, hl'⟩ := h𝒥
  have h : (twistedIndex k H X).obj (HomotopyCategory.mk M) = steps 1 := y.2
  rcases hM : M.1 with ⟨c', v₀, hv₀⟩
  obtain rfl : c' = LanglandsTheory.colourChain.{u} 0 :=
    ComposableArrows.ext₀ ((congrArg (fun M => M.1.obj 0) hM).symm.trans h)
  have e₃ := (sheafClass_discSheaf hL hv₀ hM h).symm.trans (hl' v hv v₀ hv₀ hM)
  have e₄ := sheafClass_stepCrystals hL ⟨HomotopyCategory.mk M, h⟩
  exact ⟨_, (RK1.isUnit_sheafClass hl).map (pullbackClass (deRhamMap (stepPoint hL))),
    e₁.symm.trans (e₂.trans (e₄.symm.trans e₃))⟩

end SatakeTheory.MainEquivalence

end
