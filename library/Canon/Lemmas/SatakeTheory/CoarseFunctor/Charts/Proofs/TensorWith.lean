import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.FamilyProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SpecSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.FlatTensor

/-!
# Tensor products of crystals with flat D-modules

Tensoring quasi-coherent D-modules with a flat one is exact.  The crystal of the tensor product of
a complex with a flat D-module is the tensor product of their crystals, naturally in both.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.tensorWith`: the functor.
* `SatakeTheory.CoarseFunctor.preservesFiniteLimits_colimits_tensorWith`: exactness.
* `SatakeTheory.CoarseFunctor.nonempty_tensorWith_iso`: crystals.
-/

universe w u v v'

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.SmoothCrystals
  TensorProduct Limits DerivedGeometry.Prestack InfinityCat SSet
open DerivedCategory (Q singleFunctor)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral.RankOne (ColoursQCoh)
open MonoidalCategory (tensor)
open LanglandsSatake (sectionTensor tensorSectionLift bijective_tensorSectionLift
  shortExact_of_addEquiv)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] sectionsAlgebra functionsModule

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- Tensoring quasi-coherent D-modules with one on the right. -/
def tensorWith : DModule X ⥤ DModule X ⥤ DModule X :=
  (Functor.curry.obj (quasicoherentTensor X)).flip

variable {X} (K : DModule X)

omit [Smooth X.hom] in
instance additive_dModuleTensor_flip (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((dModuleTensor X).flip.obj N).Additive :=
  ⟨fun {_ _ φ ψ} => congrArg (fun α => α.app N) ((dModuleTensor X).map_add (f := φ) (g := ψ))⟩

/-- Among all sheaves of D-modules it is the tensor product over the functions. -/
def tensorWithIso : (tensorWith X).obj K ⋙ (isQuasicoherentDModule X).ι ≅
    (isQuasicoherentDModule X).ι ⋙ (dModuleTensor X).flip.obj K.obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {M N} φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg (((dModuleTensor X).map φ.hom).app K.obj ≫ ·)
      (((dModuleTensor X).obj N.obj).map_id K.obj)).trans (Category.comp_id _)

instance additive_tensorWith : ((tensorWith X).obj K).Additive := by
  have : ((tensorWith X).obj K ⋙ (isQuasicoherentDModule X).ι).Additive :=
    Functor.additive_of_iso (tensorWithIso K).symm
  exact Functor.additive_of_comp_faithful _ (isQuasicoherentDModule X).ι

variable {K} in
/-- Tensors of sections are natural in the first module. -/
theorem tensorWith_map_tensorSectionLift {M N : DModule X} (φ : M ⟶ N)
    (t : Γ((forgetAction X).obj M.obj, ⊤) ⊗[Γ(X.left, ⊤)] Γ((forgetAction X).obj K.obj, ⊤)) :
    ((((tensorWith X).obj K).map φ).hom.val.app (op ⊤)).hom
        (tensorSectionLift M.obj K.obj ⊤ t) =
      tensorSectionLift N.obj K.obj ⊤ ((Scheme.Modules.Hom.appLinearMap
        ((forgetAction X).map φ.hom) ⊤).rTensor _ t) := by
  let h := ((((tensorWith X).obj K).map φ).hom.val.app (op ⊤)).hom.toAddMonoidHom
  let p := (tensorSectionLift M.obj K.obj ⊤).toAddMonoidHom
  let q := ((tensorSectionLift N.obj K.obj ⊤).comp ((Scheme.Modules.Hom.appLinearMap
    ((forgetAction X).map φ.hom) ⊤).rTensor _)).toAddMonoidHom
  induction t using TensorProduct.induction_on with
  | zero => exact ((congrArg h (map_zero p)).trans (map_zero h)).trans (map_zero q).symm
  | add t t' ht ht' => exact (((congrArg h (map_add p t t')).trans (map_add h _ _)).trans
      (congrArg₂ (· + ·) ht ht')).trans (map_add q t t').symm
  | tmul m n =>
    let T := LanglandsSatake.tensorModules X
    have h₁ := LanglandsSatake.tensorModules_map_sectionTensor φ.hom (𝟙 K.obj)
      (show DSections M.obj ⊤ from m) (show DSections K.obj ⊤ from n)
    have h₂ := LanglandsSatake.tensorModules_map_sectionTensor (𝟙 N.obj) (𝟙 K.obj)
      (φ.hom.val.app (op ⊤) m) (show DSections K.obj ⊤ from n)
    exact (congrArg ((T.map ((𝟙 N.obj, 𝟙 K.obj) : (N.obj, K.obj) ⟶ (N.obj, K.obj))).val.app
      (op ⊤)) h₁).trans h₂

/-- **Tensoring with a flat D-module is exact** on an affine scheme. -/
theorem preservesFiniteLimits_colimits_tensorWith [X.left.IsSeparated]
    (hX : IsAffineOpen (⊤ : X.left.Opens))
    (hK : Module.Flat Γ(X.left, ⊤) Γ((forgetAction X).obj K.obj, ⊤)) :
    PreservesFiniteLimits ((tensorWith X).obj K) ∧
      PreservesFiniteColimits ((tensorWith X).obj K) := by
  refine (((tensorWith X).obj K).exact_tfae.out 0 3).1 fun S hS => ?_
  have h := hS.map_of_exact (openSections hX)
  have hi := h.moduleCat_injective_f
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact
  have hs := h.moduleCat_surjective_g
  let l {M N : DModule X} (φ : M ⟶ N) : Γ((forgetAction X).obj M.obj, ⊤) →ₗ[Γ(X.left, ⊤)]
      Γ((forgetAction X).obj N.obj, ⊤) :=
    Scheme.Modules.Hom.appLinearMap ((forgetAction X).map φ.hom) ⊤
  let e (M : DModule X) : Γ((forgetAction X).obj M.obj, ⊤) ⊗[Γ(X.left, ⊤)]
      Γ((forgetAction X).obj K.obj, ⊤) ≃+ (openSections hX).obj (((tensorWith X).obj K).obj M) :=
    AddEquiv.ofBijective (tensorSectionLift M.obj K.obj ⊤).toAddMonoidHom
      (bijective_tensorSectionLift M.property K.property hX)
  have := isEquivalence_openSections hX
  refine ShortExact.reflects_shortExact_of_faithful (openSections hX)
    (ShortExact.reflects_shortExact_of_faithful (forget₂ _ AddCommGrpCat)
      (shortExact_of_addEquiv (e S.X₁) (e S.X₂) (e S.X₃)
        (f := ((l S.f).rTensor _).toAddMonoidHom) (g := ((l S.g).rTensor _).toAddMonoidHom)
        (tensorWith_map_tensorSectionLift S.f) (tensorWith_map_tensorSectionLift S.g)
        (Module.Flat.rTensor_preserves_injective_linearMap _ hi) (rTensor_exact _ he hs)
        (LinearMap.rTensor_surjective _ hs)))

/-- Tensoring with a family of D-modules, among all sheaves of D-modules. -/
def uncurryTensorWithIso {J : Type*} [Category* J] (κ : J ⥤ DModule X) :
    Functor.uncurry.obj (κ ⋙ tensorWith X) ⋙ (isQuasicoherentDModule X).ι ≅
      (κ ⋙ (isQuasicoherentDModule X).ι).prod (isQuasicoherentDModule X).ι ⋙
        Functor.uncurry.obj (dModuleTensor X).flip :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {M N} φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine congrArg₂ (· ≫ ·) (Eq.trans (congrArg (fun α => α.app (κ.obj M.1).obj ≫ _)
      ((dModuleTensor X).map_id M.2.obj)) (Category.id_comp _)) ?_
    exact (congrArg (((dModuleTensor X).map φ.2.hom).app (κ.obj N.1).obj ≫ ·)
      (((dModuleTensor X).obj N.2.obj).map_id (κ.obj N.1).obj)).trans (Category.comp_id _)

omit [CharZero k] [Smooth X.hom] in
/-- Flat D-modules in any degree are K-flat complexes. -/
theorem isKFlatDModuleComplex_single {M : DModule X} (hM : flatDModules X M) (d : ℤ) :
    isKFlatDModuleComplex X
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj M.obj) := by
  let K := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M.obj
  let e := ((CochainComplex.singleFunctors (SheafOfModules.{u}
    (differentialOperatorSheaf X))).shiftIso (-d) d 0 (neg_add_cancel d)).app M.obj
  let F (U : X.left.Opens) := (Scheme.Modules.toPresheafOfModules X.left ⋙
    PresheafOfModules.evaluation _ (op U)).mapHomologicalComplex (ComplexShape.up ℤ)
  have h : isKFlatDModuleComplex X (K⟦-d⟧) :=
    isKFlatQuasicoherent_of_iso (((forgetActionComplex X).commShiftIso (-d)).app K).symm
      ⟨fun n => hM.1 (n + -d), fun U hU => ((hM.2 U hU).shift (-d)).of_iso
        (((F U).commShiftIso (-d)).app ((forgetActionComplex X).obj K)).symm⟩
  exact isKFlatQuasicoherent_of_iso ((forgetActionComplex X).mapIso e) h

section Crystals

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}

/-- **Crystals of tensor products with flat D-modules** are the tensor products of the crystals. -/
theorem nonempty_tensorWith_iso (hE : ExtendsReductionPoints E) [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (X : (smoothSeparatedFiniteType k).FullSubcategory)
    [(fromKFlat X.obj ⋙ Q).IsLocalization ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))]
    {J : Type v} [Category.{v'} J] (κ : J ⥤ DModule X.obj) (hκ : ∀ j, flatDModules X.obj (κ.obj j))
    [∀ j, PreservesFiniteLimits ((κ ⋙ tensorWith X.obj).obj j)]
    [∀ j, PreservesFiniteColimits ((κ ⋙ tensorWith X.obj).obj j)]
    [∀ j, ((κ ⋙ tensorWith X.obj).obj j).Additive] (d : ℤ) :
    Nonempty (Functor.uncurry.obj (LanglandsSatake.derivedBifunctor (κ ⋙ tensorWith X.obj)) ⋙
        shiftFunctor _ (-d) ⋙ E X ⋙ toColours hm _ ≅
      CategoryTheory.Prod.swap J _ ⋙ (E X ⋙ toColours hm _).prod
        (κ ⋙ singleFunctor _ d ⋙ E X ⋙ toColours hm _) ⋙
          tensor (ColoursQCoh hm (schemePrestack X.obj).deRham)) := by
  obtain ⟨Φ, Λ, h, -, hX⟩ := hE
  obtain ⟨s, l, hs, hl, ⟨n⟩⟩ := hX X
  obtain ⟨m, hm', ⟨i⟩⟩ := exists_kFlatTensor_iso (fun _ h => h.1) h hs hl
  obtain ⟨c⟩ := hm'.nonempty_iso
  let σ : J ⥤ (isKFlatDModuleComplex X.obj).FullSubcategory :=
    (isKFlatDModuleComplex X.obj).lift (κ ⋙ (isQuasicoherentDModule X.obj).ι ⋙
      HomologicalComplex.single _ (ComplexShape.up ℤ) d)
        fun j => isKFlatDModuleComplex_single (hκ j) d
  let H := (isQuasicoherentDModule X.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  let s := HomologicalComplex.singleMapHomologicalComplex (isQuasicoherentDModule X.obj).ι
    (ComplexShape.up ℤ) d
  let δ : σ ⋙ (isKFlatDModuleComplex X.obj).ι ≅ κ ⋙ (isQuasicoherentDModule X.obj).ι ⋙
    HomologicalComplex.single _ (ComplexShape.up ℤ) d := Iso.refl _
  let δ' : σ ⋙ fromKFlat X.obj ≅ κ ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) d :=
    Functor.fullyFaithfulCancelRight H (Functor.isoWhiskerLeft σ (fromKFlatIso X.obj) ≪≫
      Functor.isoWhiskerLeft κ s.symm)
  obtain ⟨e⟩ := nonempty_complexFamily_iso (uncurryTensorWithIso κ) (fromKFlatIso X.obj) c δ
  exact nonempty_derivedFamily_iso (κ ⋙ tensorWith X.obj)
    (W := (qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) e δ' n i

end Crystals

end SatakeTheory.CoarseFunctor

end
