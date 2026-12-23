import Canon.Lemmas.CategoryTheory.Localization.UniversalMorphism
import Canon.Lemmas.LanglandsSpectral.RK1.Kernel.SingleTupleForget
import Canon.Lemmas.SatakeTheory.RankOne.IndProper.PointCohomology.ScalarPullback
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.LiftedSchemeStacks
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.AffinePushforwardHomotopy

/-!
# Crystals on a smooth scheme are the derived category of D-modules, over forgetting

Let `u` identify the derived categories of schemes with the sheaves on their stacks, agreeing on
K-flat complexes with the inverse images at lifted points.  Then on a smooth separated scheme of
finite type the sheaves on the de Rham prestack of the stack are the derived category of
D-modules, and pullback from it forgets the connection.

## Main results

* `LanglandsSpectral.RankOne.exists_crystals_equivalence`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals ClassicalLanglands
  SatakeTheory.RankOne.ClassicalLanglands
open SatakeTheory.RankOne.SmoothCrystalsLight (IsExtendedInverseImage exists_forgetfulCrystals)
open SSet.Truncated (mapHomotopyCategory)
open AlgebraicGeometry.Scheme.Modules (qcProp)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne _root_.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback forgets the action on K-flat complexes, for any functor on K-flat complexes of
modules that extends the inverse images. -/
theorem areNaturallyEquivalent_forget_kFlat
    {P : ObjectProperty (Over (AlgebraicGeometry.Spec (CommRingCat.of k)))}
    {X : P.FullSubcategory} {Y : Prestack k} {q : Y ⟶ deRham Y}
    {Λ : (dModuleOver X).toSSet ⟶ DModTensor Y} {Λ₀ : kFlatFibre X ⟶ QCohTensor Y}
    {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DMod Y}
    {m : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ QCoh Y}
    (hq : IsForgetfulSquare q Λ Λ₀)
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι = nerveMap (DModuleTuple.single X))
    {i : (isKFlatDModuleComplex X.obj).FullSubcategory ⥤ CochainComplex (DModule X.obj) ℤ}
    (hnat : AreNaturallyEquivalentOver (qcohProj (deRham Y)) (nerveMap i ≫ L ≫ (DMod Y).ι)
      (s ≫ Λ))
    {s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X}
    (hs₀ : s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X))
    (h₀ : AreNaturallyEquivalentOver (qcohProj Y) (m ≫ (QCoh Y).ι) (s₀ ≫ Λ₀)) :
    AreNaturallyEquivalent (nerveMap i ≫ L ≫ underlyingPullback q)
      (nerveMap (underlyingKFlat X.obj) ≫ m) := by
  obtain ⟨v, hv, hvn⟩ := hq
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hpY := (isSymmetricMonoidal_qcohProj hM Y).isCoCartesianFibration
  have := hpY.1
  have hvs : s ≫ v = nerveMap (underlyingKFlat X.obj) ≫ s₀ := by
    refine (cancel_mono (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι).1 ?_
    rw [Category.assoc, hv, reassoc_of% hs, Category.assoc, hs₀]
    exact congrArg nerveMap (single_comp_forget_tuple X)
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right
    (pullback q) (pullback_proj q) hnat
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left s hvn
  rw [reassoc_of% hvs] at h₂
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (underlyingKFlat X.obj)) h₀
  simp only [Category.assoc] at h₁ h₂ h₃
  have hover := CatTransfer.areNaturallyEquivalentOver_trans hpY h₁
    (CatTransfer.areNaturallyEquivalentOver_trans hpY h₂
      (CatTransfer.areNaturallyEquivalentOver_symm hpY h₃))
  have e₁ : (nerveMap i ≫ L ≫ underlyingPullback q) ≫ (QCoh Y).ι =
      nerveMap i ≫ L ≫ (DMod Y).ι ≫ pullback q := by
    simp only [Category.assoc, underlyingPullback, Subcomplex.lift_ι]
  have e₂ : (nerveMap (underlyingKFlat X.obj) ≫ m) ≫ (QCoh Y).ι =
      nerveMap (underlyingKFlat X.obj) ≫ m ≫ (QCoh Y).ι := Category.assoc _ _ _
  rw [← e₁, ← e₂] at hover
  have hp : ∀ {Z : SSet.{u + 1}} (f : Z ⟶ (QCoh Y : SSet.{u + 1})),
      (f ≫ (QCoh Y).ι) ≫ qcohProj Y = SSet.const (NFin.pt.{u + 1} 1) := fun f => by
    rw [Category.assoc, InfinityCat.fibre_ι_comp, comp_const]
  have key := PointCohomology.lift_fibre hover (hp _) (hp _)
  have l₁ : ∀ {Z : SSet.{u + 1}} (f : Z ⟶ (QCoh Y : SSet.{u + 1})),
      Subcomplex.lift _ (range_le_fibre _ _ _ (hp f)) = f := fun f =>
    (cancel_mono (QCoh Y).ι).1 (Subcomplex.lift_ι _ _)
  rwa [l₁, l₁] at key

variable {E : SSet.{u + 1}} {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (qcsSchemes k)} (h : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
  (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
  (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
  (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) (D : DiscreteHomotopy k)
  {u : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.familyValue q X : SSet.{u + 1}) ⟶
    (Prestack.QCoh (F.obj X.obj) : SSet.{u + 1})}

include hη in
/-- **Crystals are D-modules over forgetting the connection.** -/
theorem exists_crystals_equivalence (hu : ∀ X, InfinityCat.IsEquivalence (u X))
    (hsingle : ∀ (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
      (Λ₀ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
        kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X.obj)),
      IsExtendedInverseImage (smoothStackMap F η) c D Λ₀ →
      ∀ (X : (smoothSeparatedFiniteType k).FullSubcategory)
        (s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X),
        s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj
            (P := smoothSeparatedFiniteType k)) X).ι = nerveMap (Scheme.KFlatTuple.single X) →
        AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj X.obj))
          (h.modelLocalization (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
            u (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
              (Prestack.QCoh (F.obj X.obj)).ι)
          (s₀ ≫ Λ₀ X))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]
    [HasDerivedCategory.{u + 1} (DModule X.obj)] {s : F.obj X.obj ⟶ deRham (F.obj X.obj)}
    (hs : IsToDeRham s) :
    ∃ Λ : DerivedCategory (DModule X.obj) ≌
        hoFunctor.obj (QCoh (deRham (F.obj X.obj)) : SSet.{u + 1}),
      Nonempty (Λ.functor ⋙ (hoFunctor.map (underlyingPullback s)).toFunctor ⋙
          (homotopyEquivalenceOfScheme h (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X)
            (hu _)).functor ≅
        (forgetQuasicoherent X.obj).mapDerivedCategory) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c⟩ := CocartesianLifts.nonempty (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))
    fun A {_} f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f
  let η' := smoothStackMap F η
  have hη' : ∀ Z, IsUniversalMapTo IsDerivedStack (η'.app Z) := fun Z => hη Z.obj
  obtain ⟨Φ₀, Λ₀, hΦ₀, he₀⟩ := exists_isFamilyOver_qcoh_smooth η'
    (fun R S φ hφ Z hZ hR =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 Z hZ hR).2.2.2.1) c D hη'
  obtain ⟨Λd, hloc, hforget⟩ := exists_forgetfulCrystals η' hη'
  have hfp := hforget c D Λ₀ ⟨Φ₀, hΦ₀, he₀⟩ X s hs
  obtain ⟨LD, hLD⟩ := hloc X
  let Y := qcsScheme (smoothSeparatedFiniteType_le_qcsSchemes (k := k)) X
  have : Quasicategory (DMod (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have : Quasicategory (QCoh (F.obj X.obj) : SSet.{u + 1}) := quasicategory_qcoh _
  have := h.quasicategory_derivedQCoh Y
  -- the equivalence
  let H : CochainComplex (DModule X.obj) ℤ ⥤
      hoFunctor.obj (QCoh (deRham (F.obj X.obj)) : SSet.{u + 1}) :=
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map LD)
  let W := HomologicalComplex.quasiIso (DModule X.obj) (ComplexShape.up ℤ)
  have : (isQuasicoherentDModule X.obj).ι.PreservesHomology :=
    { preservesKernels := fun {_ _} _ => (isQuasicoherentDModule X.obj).preservesKernels_ι _
      preservesCokernels := fun {_ _} _ => (isQuasicoherentDModule X.obj).preservesCokernels_ι _ }
  have hW : qcQuasiIso X.obj = W := by
    ext K L f
    exact (HomologicalComplex.mem_quasiIso_iff _).trans
      ((HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
        (isQuasicoherentDModule X.obj).ι).trans (HomologicalComplex.mem_quasiIso_iff _).symm)
  have hH : H.IsLocalization W :=
    hW ▸ isLocalization_nerveToHo_comp (isLocalizationAt_mem_of_isLocalization hLD.1)
  let Λ := Localization.uniq (DerivedCategory.Q (C := DModule X.obj)) H W
  let eΛ : DerivedCategory.Q ⋙ Λ.functor ≅ H := Localization.compUniqFunctor _ _ _
  refine ⟨Λ, ?_⟩
  obtain ⟨-, sD, i, ⟨φ⟩, hsD, hnat⟩ := hLD
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      kFlatFibre X, s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj
        (P := smoothSeparatedFiniteType k)) X).ι = nerveMap (Scheme.KFlatTuple.single X) := by
    have hsingle : nerveMap (Scheme.KFlatTuple.single X) ≫
        operatorToBase (Scheme.KFlatTuple.proj.{u} (P := smoothSeparatedFiniteType k)) =
          SSet.const (nerveEquiv.symm (op X)) := by
      ext d σ
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    exact ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hsingle), Subcomplex.lift_ι _ _⟩
  let m : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (QCoh (F.obj X.obj) : SSet.{u + 1}) := h.modelLocalization Y ≫ u Y
  obtain ⟨η₁⟩ := (areNaturallyEquivalent_forget_kFlat hfp hsD hnat hs₀ (m := m)
    ((congrArg (AreNaturallyEquivalentOver _ · (s₀ ≫ Λ₀ X)) (Category.assoc _ _ _)).mpr
      (hsingle c Λ₀ ⟨Φ₀, hΦ₀, he₀⟩ X s₀ hs₀))).nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_comp] at η₁
  let e₁ := Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap i).symm)
      (mapHomotopyCategory ((truncation 2).map LD) ⋙
        mapHomotopyCategory ((truncation 2).map (underlyingPullback s))) ≪≫
    Functor.isoWhiskerLeft nerveToHo η₁ ≪≫
    Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap (underlyingKFlat X.obj)))
      (mapHomotopyCategory ((truncation 2).map m))
  obtain ⟨e₂⟩ := h.nonempty_kFlatToHo_comp_homotopyEquivalence Y
  have := isEquivalence_hoFunctor_map (hu Y)
  let U := (hoFunctor.map (underlyingPullback s)).toFunctor
  let eY := (homotopyEquivalenceOfScheme h Y (hu Y)).functor
  let fc := (forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ)
  let a : i ≅ fromKFlat X.obj :=
    Functor.fullyFaithfulCancelRight (qcInclusion X.obj) (φ ≪≫ (fromKFlatIso X.obj).symm)
  let i₀ := X.obj.left.hasQuasicoherentTerms.lift (Scheme.isKFlatQuasicoherent X.obj.left).ι
    (fun K => K.property.1) ⋙ Scheme.Modules.fromQuasicoherentTerms X.obj.left
  let φ₀ : i₀ ⋙ (qcProp X.obj.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (Scheme.isKFlatQuasicoherent X.obj.left).ι :=
    NatIso.ofComponents fun _ => HomologicalComplex.Hom.isoOfComponents fun _ => Iso.refl _
  let φfc : fromKFlat X.obj ⋙ fc ≅ underlyingKFlat X.obj ⋙ i₀ :=
    Functor.fullyFaithfulCancelRight
      ((qcProp X.obj.left).ι.mapHomologicalComplex (ComplexShape.up ℤ))
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (fromKFlat X.obj) (NatIso.ofComponents fun _ =>
          HomologicalComplex.Hom.isoOfComponents fun _ => Iso.refl _ :
            fc ⋙ (qcProp X.obj.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
              qcInclusion X.obj ⋙ forgetActionComplex X.obj) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (fromKFlatIso X.obj) (forgetActionComplex X.obj) ≪≫
        (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
          (isKFlatDModuleComplex X.obj).ι ⋙ forgetActionComplex X.obj ≅
            underlyingKFlat X.obj ⋙ (Scheme.isKFlatQuasicoherent X.obj.left).ι) ≪≫
        (Functor.isoWhiskerLeft (underlyingKFlat X.obj) φ₀).symm)
  -- on K-flat complexes
  let e₃ : nerveToHo ⋙ (hoFunctor.map m).toFunctor ⋙ eY ≅
      Scheme.Modules.kFlatToDerived X.obj.left := by
    refine eqToIso ?_ ≪≫ (Functor.isoWhiskerLeft (h.kFlatToHo Y)
      (Functor.isoWhiskerRight (hoFunctor.map (u Y)).toFunctor.asEquivalence.unitIso.symm
        (h.homotopyEquivalence Y).functor ≪≫ Functor.leftUnitor _)) ≪≫ e₂
    simp only [m, hoFunctor.map_comp]
    rfl
  let e : fromKFlat X.obj ⋙ (H ⋙ U ⋙ eY) ≅ fromKFlat X.obj ⋙ (fc ⋙ DerivedCategory.Q) :=
    Functor.isoWhiskerRight a.symm _ ≪≫ Functor.isoWhiskerRight e₁ eY ≪≫
      Functor.isoWhiskerLeft (underlyingKFlat X.obj) e₃ ≪≫
      (Functor.isoWhiskerRight φfc DerivedCategory.Q).symm
  have hF : W.IsInvertedBy (H ⋙ U ⋙ eY) := fun K K' f hf => by
    have := Localization.inverts H W f hf
    change IsIso (eY.map (U.map (H.map f)))
    infer_instance
  have hG : W.IsInvertedBy (fc ⋙ DerivedCategory.Q) :=
    (MorphismProperty.IsInvertedBy.iff_of_iso W
      (forgetQuasicoherent X.obj).mapDerivedCategoryFactors).1
        (MorphismProperty.IsInvertedBy.of_comp W _ (Localization.inverts DerivedCategory.Q W) _)
  have : Smooth X.obj.hom := X.property.1
  obtain ⟨R, S, r, t, -, hr, ht⟩ := exists_kFlatResolution_zigzag (X := X.obj)
  obtain ⟨eC⟩ := Localization.nonempty_iso_of_resolution hF hG r t
    (fun K => hW ▸ hr K) (fun K => hW ▸ ht K) e
  exact ⟨Localization.liftNatIso DerivedCategory.Q W (DerivedCategory.Q ⋙ Λ.functor ⋙ U ⋙ eY)
    (DerivedCategory.Q ⋙ (forgetQuasicoherent X.obj).mapDerivedCategory) _ _
    (Functor.isoWhiskerRight eΛ (U ⋙ eY) ≪≫ eC ≪≫
      (forgetQuasicoherent X.obj).mapDerivedCategoryFactors.symm)⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
