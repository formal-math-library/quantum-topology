import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointExt
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.CompactCrystals
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Unit
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SchemePresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.CrystalLocalisation

/-!
# The structure sheaf of a smooth de Rham prestack is compact

On a smooth separated scheme of finite type over a field of characteristic zero the functions are a
coherent D-module, so compact in the derived category.  As the crystals localise the complexes of
D-modules, the structure sheaf of the de Rham prestack is compact, and pushforward to the point
preserves colimits.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `SatakeTheory.isCardinalCompact_structureSheaf_of_smooth`: compactness.
* `SatakeTheory.exists_pushforward_of_smooth`: the cocontinuous pushforward.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands InfinityFoundations
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement (schemeDeRham)
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)
open scoped Cardinal

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom]

/-- **The structure sheaf of the de Rham prestack of a smooth scheme is compact.** -/
theorem isCardinalCompact_structureSheaf_of_smooth :
    SSet.IsCardinalCompact.{u} ℵ₀ (structureSheaf (schemeDeRham X)) := by
  obtain ⟨F, η, hη⟩ := exists_schemeStacks (k := k) (smoothSeparatedFiniteType k).ι
  obtain ⟨Φ, Λ, hΛ, hloc⟩ := exists_crystalComparison_localization η hη
  obtain ⟨Y, rfl⟩ : ∃ Y : (smoothSeparatedFiniteType k).FullSubcategory, Y.obj = X :=
    ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨L, hL⟩ := hloc Y
  obtain ⟨_, K, ⟨eK⟩, hu⟩ :=
    exists_isUnitObject_of_isCompatibleLocalization (fun _ h => h.1) hΛ Y hL
  have : Y.obj.left.IsSeparated := ⟨by
    rw [Limits.terminal.hom_ext (Limits.terminal.from Y.obj.left)
      (Y.obj.hom ≫ Limits.terminal.from _)]
    infer_instance⟩
  have : AlgebraicGeometry.IsNoetherian Y.obj.left := isNoetherian_left_of_smooth
  let := HasDerivedCategory.standard (DModule Y.obj)
  -- the functions are compact in the derived category
  let e : K ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (DModule.structureSheaf Y.obj) :=
    ((isQuasicoherentDModule Y.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ)).preimageIso
      (eK ≪≫ ((HomologicalComplex.singleMapHomologicalComplex (isQuasicoherentDModule Y.obj).ι
        (ComplexShape.up ℤ) 0).symm.app (DModule.structureSheaf Y.obj) :))
  have hK : CompactThick.factorsFiniteSums.{u} _ (DerivedCategory.Q.obj K) :=
    (CompactThick.factorsFiniteSums.{u} _).prop_of_iso
      ((DerivedCategory.singleFunctorIsoCompQ (DModule Y.obj) 0).app _ ≪≫
        DerivedCategory.Q.mapIso e.symm)
      (factorsFiniteSums_single_of_isCoherentDModule isHolonomicDModule_structureModule.1)
  -- so is their crystal, the unit
  have hS := isStableCategory_qcoh (deRham (F.obj Y))
  have := hS.quasicategory
  let := hoPreadditive hS
  let := hasZeroObject_hoFunctor hS.exists_zero
  let := suspensionHasShift hS
  let := additive_shiftFunctor_hoFunctor hS
  let := cofiberPretriangulated hS (suspensionShiftIso hS)
  obtain ⟨j⟩ := nonempty_iso_structureSheaf_of_isUnitVertex (IsUnitObject.isUnitVertex hu)
  have hO := isCardinalCompact_of_retract ⟨j.inv, j.hom, j.inv_hom_id⟩
    ((isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hS (isCocomplete_qcoh _) _).2
      (factorsFiniteSums_hoObj_of_isLocalizationAt hS (isLocalizationAt_quasiIso_dModule hL.1) hK))
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily (k := k)
  obtain ⟨ψ, hψ⟩ := exists_isPointwiseEquivalence_functorDeRham_deRham (η.app Y)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hη Y))
  exact (congrArg (SSet.IsCardinalCompact.{u} ℵ₀) (underlyingPullback_app_structureSheaf ψ)).mp
    (((isEquivalence_underlying_pullback_of_fibrewise ψ hψ).isCardinalCompact_iff ℵ₀ _).2 hO)

/-- **Pushforward from a smooth de Rham prestack to the point** exists and preserves colimits. -/
theorem exists_pushforward_of_smooth [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) :
    ∃ G : underlyingQCat (qcohMonoidal hq (schemeDeRham X)) ⟶
        underlyingQCat (qcohMonoidal hq (point k)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
        (D := qcohMonoidal hq (schemeDeRham X))
        (isSymMonFunctor_pullback hq (toPoint (schemeDeRham X)))) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom := by
  let f := underlyingFunctor (C := qcohMonoidal hq (point k))
    (D := qcohMonoidal hq (schemeDeRham X)) (isSymMonFunctor_pullback hq (toPoint (schemeDeRham X)))
  have := (isStableCategory_qcoh (point k)).quasicategory
  have : Quasicategory (QCoh (schemePrestack X).deRham : SSet.{u + 1}) :=
    (isStableCategory_qcoh _).quasicategory
  obtain ⟨G, ⟨a⟩⟩ := exists_adjunction_of_overObjects f fun d =>
    exists_isStronglyFinal_overObjects
      (isPresentable_qcoh_point (k := k) (underlyingQCat (qcohMonoidal hq (point k))).property)
      (LanglandsStatement.RankOne.hasSmallFillers_qcoh_deRham_schemePrestack X) f.hom
      ((preservesSmallColimits_iff _).1
        (preservesSmallColimits_underlyingPullback_field (toPoint (schemeDeRham X)))) d
  refine ⟨G, ⟨a⟩, InfinityCat.Adjunction.preservesSmallColimits_of_isCompactGenerator.{u, u + 1} a
    (isStableCategory_qcoh (point k)) (isStableCategory_qcoh (schemeDeRham X))
    (isCocomplete_qcoh (point k)) (isCocomplete_qcoh (schemeDeRham X))
    (x := structureSheaf (point k)) (isCompactGenerator_structureSheaf_point (k := k)) ?_⟩
  exact (congrArg (SSet.IsCardinalCompact.{u} ℵ₀)
    (underlyingPullback_app_structureSheaf (toPoint (schemeDeRham X)))).mpr
      (isCardinalCompact_structureSheaf_of_smooth X)

end SatakeTheory

end
