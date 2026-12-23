import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.CarriedValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionArrow

/-!
# The values of an action

Let an operator with a module have given values at the module among its inputs and at the module
after it, which are crystals on bundles with a root and a tuple of points.  Then its sheaves there
are these crystals on the chains over the identities.  At a colour its sheaf is that of the colour.

## Main results

* `SatakeTheory.Tori.fibreSheaf_endPart`: the module after the operator.
* `SatakeTheory.Tori.inputClass_acting`, `SatakeTheory.Tori.inputClass_beside`: the classes at the
  colour and at the module of an action.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.HeckeAction (fibreSheaf sheaf_ext sectionMap_underlyingPullback)
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- A crystal on bundles with a root and a tuple of points, on the chains over an identity. -/
abbrev chainCrystal (Y : HeckeActionOperad.{u + 1})
    (M : (Prestack.QCoh (rootedTuples L Y.size).deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.QCoh (chainFibre hG (identityOperation Y)).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (deRhamMap ((chainProjection hG (identityOperation Y)).comp
    (startFunctor L (identityOperation Y))))).app _ M

/-- Its modules. -/
theorem sectionMap_chainCrystal {Y : HeckeActionOperad.{u + 1}}
    (M : (Prestack.QCoh (rootedTuples L Y.size).deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionMap _ (chainCrystal hG Y M) = (chainSpaceIso hG (identityOperation Y)).hom ≫
      operationMap hG (startFunctor L (identityOperation Y)) ≫ Prestack.sectionMap _ M := by
  rw [chainSpaceIso_hom_operationMap_assoc]
  exact sectionMap_underlyingPullback _ _

section Module

variable {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z}
  {v : partPoints (globalOperations χ hχ) (ComposableArrows.mk₁ f) ⟶ moduleFamily k}
  (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
    (moduleFamilyProj k) (ComposableArrows.mk₁ f) v)

/-- The sheaf of an operator at the module among its inputs. -/
theorem fibreSheaf_inputPart
    {M : (Prestack.QCoh (rootedTuples L Y.size).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : toPoints (globalOperations χ hχ) (ComposableArrows.mk₁ f)
      (inputPart (ModuleOperation.modulePosition Y)) ≫ v =
        operationMap hG (startFunctor L (identityOperation Y)) ≫ Prestack.sectionMap _ M) :
    fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hG)
      (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) hv (inputPart (ModuleOperation.modulePosition Y))
        (card_leaves_eq_one _ rfl) = chainCrystal hG Y M :=
  sheaf_ext ((sectionMap_pulledSheaf hv _ _ _ _).trans
    (((chainSpaceIso hG (identityOperation Y)).hom ≫= h).trans (sectionMap_chainCrystal hG M).symm))

/-- **The sheaf of an operator at the module after it.** -/
theorem fibreSheaf_endPart
    {N : (Prestack.QCoh (rootedTuples L Z.size).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : toPoints (globalOperations χ hχ) (ComposableArrows.mk₁ f)
      (endPart (ModuleOperation.modulePosition Z)) ≫ v =
        operationMap hG (startFunctor L (identityOperation Z)) ≫ Prestack.sectionMap _ N) :
    fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hG)
      (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) hv (endPart (ModuleOperation.modulePosition Z))
        (card_leaves_eq_one _ rfl) = chainCrystal hG Z N :=
  sheaf_ext ((sectionMap_pulledSheaf hv _ _ _ _).trans
    (((chainSpaceIso hG (identityOperation Z)).hom ≫= h).trans (sectionMap_chainCrystal hG N).symm))

end Module

variable {s : ℕ} {e : Fin 1 → Fin s}

/-- The identity of the colour is a part of its action. -/
abbrev toActing (e : Fin 1 → Fin s) :
    ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} 0 e)) ⟶
      (actingColour.{u} s).whole :=
  (SubOperation.toOperation (actionChain.{u} e)).map
    (⟨le_rfl, le_rfl, Fin.zero_le _, SubOperation.mem_leaves.1 (actionInput.{u} e 0).2⟩ :
      actionStart.{u} e ⟶ inputPart (π := toFinPtd.{u + 1}) (actingPosition.{u} s))

/-- **The colour of a chain over an action.** -/
abbrev colourTransport (e : Fin 1 → Fin s) :
    (chainFibre hG (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory ⥤ᵇ
      (colourFibre hG s).toBasedCategory :=
  operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (toActing.{u} e)

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  {v : partPoints (globalOperations χ hχ) (actionChain.{u} e) ⟶ moduleFamily k}
  (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
    (moduleFamilyProj k) (actionChain.{u} e) v)

/-- **The class at the colour.** -/
theorem inputClass_acting (h : toPoints (globalOperations χ hχ) (actionChain.{u} e)
      (inputPart (actingPosition.{u} s)) ≫ v = actingValue χ hχ hv₀ s) :
    inputClass (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) hv (actionInput.{u} e 0) =
    Prestack.pullbackClass (deRhamMap (colourTransport hG e))
      (Prestack.sheafClass (colourSheaf hG hv₀ s)) :=
  congrArg (fun V => Prestack.pullbackClass _ (Prestack.sheafClass V))
    (sheaf_ext ((sectionMap_pulledSheaf hv _ _ _ _).trans
      (((colourSpaceIso hG s).hom ≫= h).trans (sectionMap_colourSheaf hG hv₀ s).symm)))

/-- **The class at the module.** -/
theorem inputClass_beside {M : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : toPoints (globalOperations χ hχ) (actionChain.{u} e)
      (inputPart (besidePosition.{u} s)) ≫ v =
        operationMap hG (startFunctor L (identityOperation (besideColour.{u} s))) ≫
          Prestack.sectionMap _ M) :
    inputClass (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) hv (actionInput.{u} e 1) =
    Prestack.pullbackClass (deRhamMap (chainTransport hG (toStart (colourAction.{u + 1} 0 e))))
      (Prestack.sheafClass (chainCrystal hG (besideColour.{u} s) M)) :=
  congrArg (fun V => Prestack.pullbackClass _ (Prestack.sheafClass V))
    (fibreSheaf_inputPart hG (Y := besideColour.{u} s) hv h)

end SatakeTheory.Tori

end
