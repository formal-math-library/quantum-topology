import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.ExtendedFamilies
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.ForgottenComplexes
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.SchemeStackClasses
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ForgetfulSquare
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison

/-!
# Crystals and the stack of a smooth scheme

Let the functors from the derived categories of D-modules on smooth schemes to crystals come from
one family of modules, which over the points in reductions consists of the values of complexes.
Then pullback to the stack of a scheme is forgetting the action on D-modules, under an equivalence
of the derived category of quasi-coherent modules with the sheaves on the stack that takes line
bundles to invertible sheaves.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 5.

## Main results

* `SatakeTheory.ExtendsReductionPoints.exists_forget`: pullback to the stack.
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Simplicial SSet
open AlgebraicGeometry.Scheme.Modules (qcProp)
open ClassicalLanglands (forgetQuasicoherent)
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open InfinityCat.RelativeLocalization (CocartesianLifts)
open LanglandsTheory.CrystalPoint (finiteTypePoints isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

/-- **Pullback to the stack of a smooth scheme forgets the action** of D-modules. -/
theorem ExtendsReductionPoints.exists_forget (hE : ExtendsReductionPoints E)
    (X : (smoothSeparatedFiniteType k).FullSubcategory)
    [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]
    {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y)) {s : F.obj X.obj ⟶ deRham (F.obj X.obj)}
    (hs : IsToDeRham s) {φ : deRham (F.obj X.obj) ⟶ (schemePrestack X.obj).deRham}
    (hφ : ReductionPoint.toDgPoints (θ.app X.obj) ≫ dgPointsMap φ = finiteTypePoints X.obj) :
    ∃ E₀ : DerivedCategory (qcProp X.obj.left).FullSubcategory ⥤
        hoFunctor.obj (QCoh (F.obj X.obj) : SSet.{u + 1}), E₀.IsEquivalence ∧
      Nonempty ((forgetQuasicoherent X.obj).mapDerivedCategory ⋙ E₀ ≅
        E X ⋙ (hoFunctor.map (underlyingPullback (s ≫ φ))).toFunctor) ∧
      Nonempty (E₀.obj ((singleFunctor _ 0).obj
        ⟨SheafOfModules.unit _, Scheme.Modules.isQuasicoherent_unit _⟩) ≅
          hoObj (structureSheaf (F.obj X.obj))) ∧
      ∀ L : (qcProp X.obj.left).FullSubcategory, L.obj.IsInvertible →
        ∃ x : (QCoh (F.obj X.obj) : SSet.{u + 1}) _⦋0⦌, IsUnit (sheafClass x) ∧
          Nonempty (E₀.obj ((singleFunctor _ 0).obj L) ≅ hoObj x) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have : X.obj.left.IsSeparated := Scheme.isSeparated_left X.obj
  have : CompactSpace X.obj.left :=
    have := X.property.2.2
    QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨D⟩ := DiscreteHomotopy.nonempty (k := k)
  obtain ⟨c⟩ := CocartesianLifts.nonempty (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))
    fun A {_} f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f
  have hθ' : ∀ Z, IsUniversalMapTo IsDerivedStack ((smoothStackMap F θ).app Z) := fun Z => hθ Z.obj
  obtain ⟨Φ₀, Λ₀, hΛ₀⟩ := exists_isFamilyOver_qcoh_smooth (smoothStackMap F θ)
    (fun R S φ hφ Z hZ hR =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 Z hZ hR).2.2.2.1) c D hθ'
  obtain ⟨E', L, q, h, u, Φ', ⟨hΦ', hn, huc⟩, hu, -, -, hsingle⟩ :=
    exists_schemeStackEquivalences_single hM F θ hθ D
  obtain ⟨Φ, Λ, hΦ, he, hX⟩ := hE
  obtain ⟨t, l, ht, hl, ⟨e⟩⟩ := hX X
  let Y := qcsScheme (smoothSeparatedFiniteType_le_qcsSchemes (k := k)) X
  have : Quasicategory (DMod (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have : Quasicategory (QCoh (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have hfp := CoarseFunctor.isForgetfulSquare_schemeDeRham _ hθ' hΦ he ⟨Φ₀, hΛ₀⟩ X hs hφ
  have := (isSymmetricMonoidal_qcohProj hM (deRham (F.obj X.obj))).isCoCartesianFibration.1
  have hl' : (l ≫ underlyingPullback φ) ≫ (DMod (F.obj X.obj)).ι = t ≫ Λ X ≫ pullback φ := by
    rw [Category.assoc, underlyingPullback, Subcomplex.lift_ι, reassoc_of% hl]
    exact Category.assoc _ _ _
  obtain ⟨e₁⟩ := nonempty_iso_forget_kFlat h F θ D hu hsingle X ⟨Φ₀, hΛ₀⟩ hfp ht
    (l := l ≫ underlyingPullback φ) (hl' ▸ CatTransfer.areNaturallyEquivalentOver_rfl _)
  let eY := homotopyEquivalenceOfScheme h Y (hu Y)
  obtain ⟨-, -, hloc, -⟩ := exists_monoidal_isCrystalComparison.{w} k
  have := hloc X
  have hmap : (hoFunctor.map l).toFunctor ⋙
      (hoFunctor.map (underlyingPullback (s ≫ φ))).toFunctor =
        (hoFunctor.map (l ≫ underlyingPullback φ)).toFunctor ⋙
          (hoFunctor.map (underlyingPullback s)).toFunctor := by
    rw [underlyingPullback_comp, hoFunctor.map_comp, hoFunctor.map_comp]
    rfl
  let e₂ : E X ⋙ (hoFunctor.map (underlyingPullback (s ≫ φ))).toFunctor ⋙ eY.functor ≅
      (forgetQuasicoherent X.obj).mapDerivedCategory :=
    Localization.liftNatIso (fromKFlat X.obj ⋙ DerivedCategory.Q)
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X ⋙
        (hoFunctor.map (underlyingPullback (s ≫ φ))).toFunctor ⋙ eY.functor)
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ (forgetQuasicoherent X.obj).mapDerivedCategory) _ _
      (Functor.isoWhiskerRight e ((hoFunctor.map (underlyingPullback (s ≫ φ))).toFunctor ⋙
          eY.functor) ≪≫
        Functor.isoWhiskerLeft nerveToHo (Functor.isoWhiskerRight (eqToIso hmap) eY.functor) ≪≫
        e₁ ≪≫ Functor.isoWhiskerLeft (fromKFlat X.obj)
          (forgetQuasicoherent X.obj).mapDerivedCategoryFactors.symm)
  obtain ⟨ψ, -, -, -, hψ⟩ := exists_lineClasses_schemeStack hM F θ hθ h hΦ' hn huc
  have hline (M : (qcProp X.obj.left).FullSubcategory) (hMi : M.obj.IsInvertible) :
      ∃ x : (QCoh (F.obj X.obj) : SSet.{u + 1}) _⦋0⦌,
        sheafClass x = ψ Y (Scheme.LineClass.mk M.obj hMi) ∧
          Nonempty (eY.inverse.obj ((singleFunctor _ 0).obj M) ≅ hoObj x) := by
    have hc := h.isSheafInDegree_single (X := Y) hMi 0
    obtain ⟨i⟩ := h.nonempty_iso_single (X := Y) M hc
    exact ⟨_, hψ Y M.obj hMi _ hc, ⟨(hoFunctor.map (u Y)).toFunctor.mapIso
      ((h.homotopyEquivalence Y).inverse.mapIso i.symm ≪≫
        (h.homotopyEquivalence Y).unitIso.symm.app _)⟩⟩
  refine ⟨eY.inverse, inferInstance, ⟨Functor.isoWhiskerRight e₂.symm eY.inverse ≪≫
    Functor.isoWhiskerLeft (E X ⋙ (hoFunctor.map (underlyingPullback (s ≫ φ))).toFunctor)
      eY.unitIso.symm ≪≫ Functor.rightUnitor _⟩, ?_, ?_⟩
  · obtain ⟨x, hx, ⟨i⟩⟩ := hline ⟨SheafOfModules.unit _, Scheme.Modules.isQuasicoherent_unit _⟩
      (Scheme.Modules.isInvertible_unit _)
    have h₁ : sheafClass x = sheafClass (structureSheaf (F.obj X.obj)) :=
      hx.trans ((map_one (ψ Y)).trans (sheafClass_structureSheaf _).symm)
    exact ⟨i ≪≫ (sheafClass_eq_iff.1 h₁).some⟩
  · intro M hMi
    obtain ⟨x, hx, hi⟩ := hline M hMi
    exact ⟨x, hx ▸ (Group.isUnit _).map (ψ Y), hi⟩

end SatakeTheory

end
