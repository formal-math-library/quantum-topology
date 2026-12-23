import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BimoduleConstants
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddedFunctors

/-!
# The direct image of a bimodule along a closed embedding, with a second action

Let `T` be an `(f⁻¹R, A)`-bimodule on `X` with constants acting alike from the two sides. The
functor `N ↦ f_*(T ⊗ N)` from `A`-modules to `R`-modules lifts to one from modules over `A ⊗ f⁻¹R`
to modules over `R ⊗ R`, left adjoint to the lift of `M ↦ Hom(T, f⁻¹M)`; and `T ⊗ -` on the second
action lifts to a functor from modules over `A ⊗ A` to modules over `A ⊗ f⁻¹R`.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.biImage`, `ClassicalLanglands.RelativeBimodule.biRestriction`
* `ClassicalLanglands.RelativeBimodule.biImageAdjunction`
* `ClassicalLanglands.RelativeBimodule.secondTensor`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules

universe u

namespace SatakePackage.ClassicalLanglands

open SatakePackage

/-- The two factors of a pair sheaf commute. -/
theorem pairFirst_mul_pairSecond {Y : TopCat.{u}} {K : Type u} [CommRing K]
    {A B : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : CentralConstants K A)
    (β : CentralConstants K B) (U : (Opens Y)ᵒᵖ) (a : A.obj.obj U) (b : B.obj.obj U) :
    (pairFirst α β).hom.app U a * (pairSecond α β).hom.app U b =
      (pairSecond α β).hom.app U b * (pairFirst α β).hom.app U a :=
  (isTensorPair_pairPresheaf α β).map_mul_comm (φ := pairFirst α β) (π := pairSecond α β)
    rfl rfl U.unop a b

end SatakePackage.ClassicalLanglands

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)

/-- `T ⊗ -` on modules over `A ⊗ f⁻¹R`, with the action of `f⁻¹R` carried along. -/
def biTensor : SheafOfModules.{u} (pairSheaf γ (α.pullback f)) ⥤
    SheafOfModules.{u} (pairSheaf (α.pullback f) (α.pullback f)) :=
  (isTensorPair_pairPresheaf γ (α.pullback f)).liftFunctor
    (φ := pairFirst γ (α.pullback f)) (π := pairSecond γ (α.pullback f)) rfl rfl
    (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
    (φ' := pairFirst (α.pullback f) (α.pullback f))
    (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl T.isLocalAlong_sheafTensorOnSheaves
    fun N => ((isTensorPair_pairPresheaf γ (α.pullback f)).hasConstants_moduleAction
      (φ := pairFirst γ (α.pullback f)) (π := pairSecond γ (α.pullback f)) rfl rfl N).map
        T.isLocalAlong_sheafTensorOnSheaves hT.preserved_sheafTensor

/-- `Hom(T, -)` on modules over `f⁻¹R ⊗ f⁻¹R`, with the second action carried along. -/
def biHom : SheafOfModules.{u} (pairSheaf (α.pullback f) (α.pullback f)) ⥤
    SheafOfModules.{u} (pairSheaf γ (α.pullback f)) :=
  (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f)).liftFunctor
    (φ := pairFirst (α.pullback f) (α.pullback f))
    (π := pairSecond (α.pullback f) (α.pullback f)) rfl rfl
    (isTensorPair_pairPresheaf γ (α.pullback f))
    (φ' := pairFirst γ (α.pullback f)) (π' := pairSecond γ (α.pullback f)) rfl rfl
    T.isLocalAlong_sheafHom
    fun N => ((isTensorPair_pairPresheaf (α.pullback f) (α.pullback f)).hasConstants_moduleAction
      (φ := pairFirst (α.pullback f) (α.pullback f))
      (π := pairSecond (α.pullback f) (α.pullback f)) rfl rfl N).map
        T.isLocalAlong_sheafHom hT.preserved_sheafHom

instance : (biHom hT).Additive := IsTensorPair.liftFunctor_additive ..

/-- It lifts the tensor product. -/
def biTensorIso :
    biTensor hT ⋙ SheafOfModules.restrictScalars (pairFirst (α.pullback f) (α.pullback f)) ≅
      SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)) ⋙ T.sheafTensorOnSheaves :=
  IsTensorPair.liftFunctorIso _ _ _ _ _ _ _ _

/-- It lifts the homomorphisms. -/
def biHomIso :
    biHom hT ⋙ SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)) ≅
      SheafOfModules.restrictScalars (pairFirst (α.pullback f) (α.pullback f)) ⋙ T.sheafHom :=
  IsTensorPair.liftFunctorIso _ _ _ _ _ _ _ _

/-- The lift of `T ⊗ -` is left adjoint to that of `Hom(T, -)`. -/
def biTensorAdjunction : biTensor hT ⊣ biHom hT :=
  IsTensorPair.liftAdjunction _ _ _ _ _ _ _ _ _ _ T.sheafTensorAdjunction

section Image

variable {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

/-- The lift of `N ↦ f_*(T ⊗ N)` to modules with a second action. -/
def biImage : SheafOfModules.{u} (pairSheaf γ (α.pullback f)) ⥤ SheafOfModules.{u} E :=
  biTensor hT ⋙ h.directImageFunctor hφ hπ
    (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
    (φ' := pairFirst (α.pullback f) (α.pullback f))
    (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl

/-- The lift of `M ↦ Hom(T, f⁻¹M)` to modules with a second action. -/
def biRestriction : SheafOfModules.{u} E ⥤ SheafOfModules.{u} (pairSheaf γ (α.pullback f)) :=
  h.inverseImageFunctor hφ hπ
    (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
    (toE' := toPairSheaf (α.pullback f) (α.pullback f))
    (φ' := pairFirst (α.pullback f) (α.pullback f))
    (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl ⋙ biHom hT

/-- `biImage` lifts the embedding image. -/
def biImageIso :
    biImage hT h hφ hπ ⋙ SheafOfModules.restrictScalars φ ≅
      SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)) ⋙ T.embeddingImage :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (biTensor hT)
      (h.directImageFunctorIso hφ hπ
        (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
        (φ' := pairFirst (α.pullback f) (α.pullback f))
        (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (biTensorIso hT) (inverseImagePushforward f R)

variable (hf : Topology.IsClosedEmbedding f)
  (hAnn : ∀ N : SheafOfModules.{u} A, IsAnnihilated (T.sheafTensorOnSheaves.obj N))

/-- Being annihilated is invariant under isomorphism. -/
theorem _root_.SatakePackage.ClassicalLanglands.IsAnnihilated.of_iso
    {F F' : SheafOfModules.{u} (inverseImageRing f R.obj)} (e : F ≅ F') (hF : IsAnnihilated F) :
    IsAnnihilated F' := fun x t => by
  obtain ⟨W, V, hW, hx, s, n, a, hs, ha, hspan⟩ :=
    hF x ((SheafOfModules.stalkAb _ x).map e.inv t)
  refine ⟨W, V, hW, hx, e.hom.val.app (op W) s, n, a, ?_, fun l => ?_, hspan⟩
  · refine (stalkAb_map_stalkGerm e.hom W x hx s).symm.trans ?_
    rw [hs]
    exact ConcreteCategory.congr_hom ((SheafOfModules.stalkAb _ x).mapIso e).inv_hom_id t
  · exact ((e.hom.val.app (op W)).hom.map_smul _ s).symm.trans
      ((congrArg _ (ha l)).trans (map_zero _))

include hAnn in
theorem isAnnihilated_biTensor (N : SheafOfModules.{u} (pairSheaf γ (α.pullback f))) :
    IsAnnihilated ((SheafOfModules.restrictScalars (pairFirst (α.pullback f) (α.pullback f))).obj
      ((biTensor hT).obj N)) :=
  IsAnnihilated.of_iso ((biTensorIso hT).app N).symm (hAnn _)

/-- **`N ↦ f_*(T ⊗ N)` with a second action is left adjoint to `M ↦ Hom(T, f⁻¹M)` with one.** -/
def biImageAdjunction : biImage hT h hφ hπ ⊣ biRestriction hT h hφ hπ :=
  h.embeddedAdjunction hφ hπ (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
    (φ' := pairFirst (α.pullback f) (α.pullback f))
    (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl hf
    (biTensorAdjunction hT) (isAnnihilated_biTensor hT hAnn)

instance : (biRestriction hT h hφ hπ).Additive := by
  have := IsTensorPair.inverseImageFunctor_additive h hφ hπ
    (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
    (toE' := toPairSheaf (α.pullback f) (α.pullback f))
    (φ' := pairFirst (α.pullback f) (α.pullback f))
    (π' := pairSecond (α.pullback f) (α.pullback f)) rfl rfl
  unfold biRestriction
  infer_instance

variable (hflat : T.IsStalkFlat)

include hf hflat in
theorem preservesMonomorphisms_biImage : (biImage hT h hφ hπ).PreservesMonomorphisms :=
  have := (hflat.preservesFiniteLimits_colimits_embeddingImage hf).1
  IsTensorPair.preservesMonomorphisms_of_restrictScalarsIso (biImageIso hT h hφ hπ)

end Image

section Second

variable {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ π₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

/-- `T ⊗ -` on the second action, with the first one carried along. -/
def secondTensor : SheafOfModules.{u} E ⥤ SheafOfModules.{u} (pairSheaf γ (α.pullback f)) :=
  h.symm.liftFunctor hπ hφ (isTensorPair_pairPresheaf γ (α.pullback f)).symm
    (φ' := pairSecond γ (α.pullback f)) (π' := pairFirst γ (α.pullback f)) rfl rfl
    T.isLocalAlong_sheafTensorOnSheaves
    fun N => (h.symm.hasConstants_moduleAction hπ hφ N).map
      T.isLocalAlong_sheafTensorOnSheaves hT.preserved_sheafTensor

instance : (secondTensor hT h hφ hπ).Additive :=
  IsTensorPair.liftFunctor_additive ..

/-- It lifts the tensor product on the second action. -/
def secondTensorIso :
    secondTensor hT h hφ hπ ⋙ SheafOfModules.restrictScalars (pairSecond γ (α.pullback f)) ≅
      SheafOfModules.restrictScalars π ⋙ T.sheafTensorOnSheaves :=
  IsTensorPair.liftFunctorIso _ _ _ _ _ _ _ _

include hφ hπ in
/-- With `T` flat from the right the tensor product on the second action keeps
monomorphisms. -/
theorem preservesMonomorphisms_secondTensor (hflat : T.IsStalkFlat) :
    (secondTensor hT h hφ hπ).PreservesMonomorphisms :=
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  IsTensorPair.preservesMonomorphisms_of_restrictScalarsIso (secondTensorIso hT h hφ hπ)

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE]

/-- `T ⊗ -` on the second action is a left adjoint. -/
theorem isLeftAdjoint_secondTensor : (secondTensor hT h hφ hπ).IsLeftAdjoint :=
  (h.symm.liftAdjunction hπ hφ (isTensorPair_pairPresheaf γ (α.pullback f)).symm
    (φ' := pairSecond γ (α.pullback f)) (π' := pairFirst γ (α.pullback f)) rfl rfl
    T.isLocalAlong_sheafTensorOnSheaves
    (fun N => (h.symm.hasConstants_moduleAction hπ hφ N).map
      T.isLocalAlong_sheafTensorOnSheaves hT.preserved_sheafTensor)
    T.isLocalAlong_sheafHom
    (fun N => ((isTensorPair_pairPresheaf γ (α.pullback f)).symm.hasConstants_moduleAction
      (φ := pairSecond γ (α.pullback f)) (π := pairFirst γ (α.pullback f)) rfl rfl N).map
        T.isLocalAlong_sheafHom hT.preserved_sheafHom)
    T.sheafTensorAdjunction).isLeftAdjoint

end Second

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
