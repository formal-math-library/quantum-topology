/-
Tensor products with the direct image of the structure sheaf along a section.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.TwoBaseChanges
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.PullbackFactors
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DerivedTensorPairing
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ExternalProductSingle

/-!
# Tensor products with the direct image of the structure sheaf along a section

Let `p : W ⟶ A` have free functions and the affine morphism `ρ` as a section.  If the cover of `A`
is localising, tensoring the direct image of the structure sheaf with the pullback of a bounded
coherent complex gives the direct image of the complex: on every open the higher Tor vanish, as
restrictions are flat, and dévissage extends this from sheaves to complexes.

## Main results

In `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Comorphism.IsSectionOf`:

* `quasiIso_barToImage`
* `derivedTensorImageBoundedIso`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule Limits ComplexShape

open HomologicalComplex MonoidalCategory TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {A : GradedRingDiagram Q}

namespace SectionPairing

open _root_.AlgebraicGeometry.GradedRingDiagram.SectionPairing

variable {X : GradedRingDiagram P} {M N N' L L' : X.Modules} (β : SectionPairing M N L)
  (β' : SectionPairing M N' L') (φ : N ⟶ N') (ψ : L ⟶ L')
  (h : ∀ U x y, β'.bilin U x (totMap U φ y) = totMap U ψ (β.bilin U x y))

include h in
/-- The values of compatible pairings are compatible. -/
theorem pairValue_naturality (A : (X.prod X).Site) (B : X.Site)
    (z : (((GradedRingDiagram.externalProduct X X).obj M).obj N).obj.obj A)
    (y : (Map.diagonal X).homTo A B) :
    β'.pairValue A B ((((GradedRingDiagram.externalProduct X X).obj M).map φ).hom.app A z) y =
      ψ.hom.app B (β.pairValue A B z y) := by
  change External.weightPart M N A at z
  by_cases hA : A.pos ≤ (B.pos, B.pos)
  swap
  · rw [β.pairValue_of_not_le hA, β'.pairValue_of_not_le hA]
    exact (map_zero _).symm
  rw [β.pairValue_of_le hA]
  refine (β'.pairValue_of_le hA _ y).trans ?_
  show (y.1 • β'.mulPair B.pos (External.pairRes M N' hA
    (External.pairTotMap (𝟙 M) φ A.pos z.1))) B.wt = _
  have key : β'.mulPair B.pos (External.pairRes M N' hA (External.pairTotMap (𝟙 M) φ A.pos z.1)) =
      totMap B.pos ψ (β.mulPair B.pos (External.pairRes M N hA z.1)) := by
    generalize z.1 = w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul x x' =>
      rw [External.pairTotMap, TensorProduct.map_tmul, External.totMapLin_id, External.pairRes_tmul,
        External.pairRes_tmul, mulPair_tmul, mulPair_tmul, ← h]
      exact congrArg (β'.bilin B.pos _) (totRes_totMap hA.2 φ x').symm
  rw [key, ← map_smul]
  exact totMapLin_apply ψ _ B.wt

include h in
/-- The maps out of the tensor product with the bimodule of the diagonal are natural. -/
theorem map_comp_descTensor :
    (tensorWith (Map.diagonal X).bimodule).map
      (((GradedRingDiagram.externalProduct X X).obj M).map φ) ≫
        β'.toPairing.descTensor = β.toPairing.descTensor ≫ ψ :=
  β.toPairing.map_comp_descTensor β'.toPairing _ ψ fun A B z y =>
    β.pairValue_naturality β' φ ψ h A B z y

end SectionPairing

section Values

-- the categories of modules as they appear in `tensorWith`
variable {F : @Functor (RightModule ℂ A.Site)
    (ObjectProperty.FullSubcategory.category (IsLinearCopresheaf ℂ A.Site)) (RightModule ℂ W.Site)
    (ObjectProperty.FullSubcategory.category (IsLinearCopresheaf ℂ W.Site))}
  {G : W.Modules ⥤ (W.prod W).Modules}
  {H : @Functor (RightModule ℂ (W.prod W).Site)
    (ObjectProperty.FullSubcategory.category (IsLinearCopresheaf ℂ (W.prod W).Site))
    (RightModule ℂ W.Site)
    (ObjectProperty.FullSubcategory.category (IsLinearCopresheaf ℂ W.Site))}
  {K : A.Modules ⥤ W.Modules}
  (app : ∀ M : A.Modules, H.obj (G.obj (F.obj M)) ⟶ K.obj M)
  (naturality : ∀ {M N : A.Modules} (f : M ⟶ N),
    H.map (G.map (F.map f)) ≫ app N = app M ≫ K.map f)

/-- A transformation out of a composite of three functors from its values. -/
def transOfValues : (F ⋙ G : A.Modules ⥤ (W.prod W).Modules) ⋙ H ⟶ K where
  app := app
  naturality _ _ f := naturality f

theorem isIso_transOfValues_app {γ : (F ⋙ G : A.Modules ⥤ (W.prod W).Modules) ⋙ H ⟶ K}
    (hγ : γ = transOfValues app naturality) {M : A.Modules} (h : IsIso (app M)) :
    IsIso (γ.app M) := by
  subst hγ
  exact h

end Values

namespace Comorphism.IsSectionOf

open _root_.AlgebraicGeometry.GradedRingDiagram.Comorphism
  _root_.AlgebraicGeometry.GradedRingDiagram.Comorphism.IsSectionOf

variable {ρ : Comorphism W A} {p : Map W A} (hρ : ρ.IsSectionOf p)

variable (ρ p) in
/-- The external product of the direct image of the structure sheaf with the pullback. -/
@[reducible] def imageExternal : A.Modules ⥤ (W.prod W).Modules :=
  tensorWith p.bimodule ⋙
    (GradedRingDiagram.externalProduct W W).obj (ρ.directImage.obj (unitSheaf A))

/-- The pairings into the direct images are natural in the sheaf. -/
theorem imageBilin_naturality {M N : A.Modules} (χ : M ⟶ N) (U : P)
    (x : Tot (ρ.directImage.obj (unitSheaf A)) U) (y : Tot (pullModule p M) U) :
    imageBilin (hρ.pullToImage.app N) U x (totMap U ((tensorWith p.bimodule).map χ) y) =
      totMap U (ρ.directImage.map χ) (imageBilin (hρ.pullToImage.app M) U x y) := by
  refine (ρ.totEquiv N U).injective ?_
  have e : totMap U (hρ.pullToImage.app N) (totMap U ((tensorWith p.bimodule).map χ) y) =
      totMap U (ρ.directImage.map χ) (totMap U (hρ.pullToImage.app M) y) :=
    congr($(((totFunctor U).map_comp _ _).symm.trans ((congrArg (totFunctor U).map
      (hρ.pullToImage.naturality χ)).trans ((totFunctor U).map_comp _ _))) y)
  refine (totEquiv_imageBilin _ U x _).trans ?_
  refine Eq.trans ?_ (totEquiv_totMap ρ χ _).symm
  refine Eq.trans ?_ (congrArg (totMap (ρ.base U) χ) (totEquiv_imageBilin _ U x y)).symm
  refine Eq.trans ?_ (map_smul _ _ _).symm
  exact congrArg (imageUnitValue U x • ·) ((congrArg _ e).trans (totEquiv_totMap ρ χ _))

/-- Multiplication into the direct image. -/
def imageTensorMap :
    imageExternal ρ p ⋙ tensorWith (Map.diagonal W).bimodule ⟶ ρ.directImage :=
  transOfValues (F := tensorWith p.bimodule)
    (G := (GradedRingDiagram.externalProduct W W).obj (ρ.directImage.obj (unitSheaf A)))
    (H := tensorWith (Map.diagonal W).bimodule) (K := ρ.directImage)
    (fun M => (imagePairing (hρ.pullToImage.app M)).toPairing.descTensor)
    (fun {M N} χ => SectionPairing.map_comp_descTensor (imagePairing (hρ.pullToImage.app M))
      (imagePairing (hρ.pullToImage.app N)) ((tensorWith p.bimodule).map χ)
      (ρ.directImage.map χ) (hρ.imageBilin_naturality χ))

/-- The bar complexes along the diagonal to the direct image in degree zero. -/
def barToImage : imageExternal ρ p ⋙ bar (Map.diagonal W).bimodule ⟶
    ρ.directImage ⋙ single W.Modules (up ℤ) 0 :=
  Functor.whiskerLeft (imageExternal ρ p) (barToTensor (Map.diagonal W).bimodule) ≫
    Functor.whiskerRight hρ.imageTensorMap (single W.Modules (up ℤ) 0)

variable [p.HasFreeFunctions] [IsLocalizing A]

omit [p.HasFreeFunctions] in
include hρ in
/-- Over the functions on the target the direct image of the structure sheaf is flat. -/
theorem flat_restrictScalars_image (U : P) :
    Module.Flat (A.ring (p.base U)) ((ModuleCat.restrictScalars (p.app U).toRingHom).obj
      ((totFunctor U).obj (ρ.directImage.obj (unitSheaf A)))) := by
  let : Algebra (A.ring (p.base U)) (A.ring (ρ.base U)) :=
    (A.res (hρ.base_le U)).toRingHom.toAlgebra
  have : Module.Flat (A.ring (p.base U)) (A.ring (ρ.base U)) :=
    IsNoetherianFlat.flat (hρ.base_le U)
  exact Module.Flat.of_linearEquiv (M := A.ring (ρ.base U))
    ({ imageUnitEquiv (ρ := ρ) U with
        map_smul' := fun f a => (imageUnitValue_smul U (p.app U f) a).trans
          (congrArg (· * imageUnitValue U a) (hρ.app_app U f)) } :
      (ModuleCat.restrictScalars (p.app U).toRingHom).obj
        ((totFunctor U).obj (ρ.directImage.obj (unitSheaf A))) ≃ₗ[A.ring (p.base U)]
        A.ring (ρ.base U))

include hρ in
/-- The bar complex along the diagonal is exact away from degree zero. -/
theorem exactAt_bar_imageExternal (M : A.Modules) {n : ℤ} (hn : n ≠ 0) :
    ((bar (Map.diagonal W).bimodule).obj ((imageExternal ρ p).obj M)).ExactAt n :=
  exactAt_bar_diagonal_of_torIndependent fun U => by
    let D := ρ.directImage.obj (unitSheaf A)
    refine ⟨totResolution D U, inferInstance, fun _ => Module.Flat.of_free, totResolutionAug D U,
      inferInstance, ?_⟩
    obtain ⟨e⟩ := nonempty_tot_tensorWith_iso p
      (fun i hi => RightModule.exactAt_bar p.bimodule M hi) (N := M) U
    refine ExactAt.of_iso ?_ ((NatIso.mapHomologicalComplex
      ((tensoringRight (ModuleCat (W.ring U))).mapIso e) (up ℤ)).app (totResolution D U)).symm
    refine CochainComplex.exactAt_tensorRight_extendScalars (flat_app_of_hasFreeFunctions p U) _
      (fun _ => Module.Flat.of_free) (totResolutionAug D U) fun G hG₀ hG σ hσ => ?_
    have := hρ.flat_restrictScalars_image U
    have hq := CochainComplex.quasiIso_tensorRight_of_flat σ hG ((totFunctor (p.base U)).obj M)
    have := hq.quasiIsoAt n
    exact (exactAt_iff_of_quasiIsoAt
      (((tensorRight ((totFunctor (p.base U)).obj M)).mapHomologicalComplex _).map σ) n).2
      (ShortComplex.exact_of_isZero_X₂ _
        ((tensorRight _).map_isZero (isZero_single_obj_X (up ℤ) 0 _ n hn)))

omit [p.HasFreeFunctions] in
/-- Multiplication is an isomorphism on coherent sheaves. -/
theorem isIso_imageTensorMap_app {M : A.Modules} (hM : IsCoherent M) :
    IsIso (hρ.imageTensorMap.app M) :=
  isIso_transOfValues_app (F := tensorWith p.bimodule)
    (G := (GradedRingDiagram.externalProduct W W).obj (ρ.directImage.obj (unitSheaf A)))
    (H := tensorWith (Map.diagonal W).bimodule) (K := ρ.directImage)
    (fun M => (imagePairing (hρ.pullToImage.app M)).toPairing.descTensor)
    (fun {M N} χ => SectionPairing.map_comp_descTensor (imagePairing (hρ.pullToImage.app M))
      (imagePairing (hρ.pullToImage.app N)) ((tensorWith p.bimodule).map χ)
      (ρ.directImage.map χ) (hρ.imageBilin_naturality χ)) rfl
    (SectionPairing.isIso_descTensor _ fun U => hρ.bijective_lift_imagePairing hM U)

/-- **On a coherent sheaf the bar complex resolves the direct image.** -/
theorem quasiIso_barToImage {M : A.Modules} (hM : IsCoherent M) :
    QuasiIso (hρ.barToImage.app M) := by
  have := quasiIso_barToTensor_of_exactAt (Map.diagonal W).bimodule
    (M := (imageExternal ρ p).obj M) fun _ hi => hρ.exactAt_bar_imageExternal M hi
  have := hρ.isIso_imageTensorMap_app hM
  exact inferInstanceAs (QuasiIso
    ((barToTensor (Map.diagonal W).bimodule).app ((imageExternal ρ p).obj M) ≫
      (single W.Modules (up ℤ) 0).map (hρ.imageTensorMap.app M)))

instance (q : ℤ) :
    PreservesFiniteLimits (bar (Map.diagonal W).bimodule ⋙ eval W.Modules (up ℤ) q) := by
  let G := bar (Map.diagonal W).bimodule ⋙ eval W.Modules (up ℤ) q
  have : G.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun _ h =>
    exact_map_bar_eval _ h q
  exact G.preservesFiniteLimits_of_preservesHomology

instance (q : ℤ) :
    PreservesFiniteColimits (bar (Map.diagonal W).bimodule ⋙ eval W.Modules (up ℤ) q) := by
  let G := bar (Map.diagonal W).bimodule ⋙ eval W.Modules (up ℤ) q
  have : G.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun _ h =>
    exact_map_bar_eval _ h q
  exact G.preservesFiniteColimits_of_preservesHomology

variable (ρ p) in
/-- The pullback tensored with the direct image of the structure sheaf, computed termwise. -/
@[reducible] def derivedImageExternal : DerivedCategory A.Modules ⥤ DerivedCategory W.Modules :=
  ((tensorWith p.bimodule).mapDerivedCategory ⋙
      ((GradedRingDiagram.externalProduct W W).obj
        (ρ.directImage.obj (unitSheaf A))).mapDerivedCategory) ⋙
    derivedPullback (Map.diagonal W)

variable (ρ p) in
/-- The pullback tensored with the direct image of the structure sheaf. -/
def derivedTensorImageIso :
    derivedPullback p ⋙ (derivedTensor W).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj (ρ.directImage.obj (unitSheaf A))) ≅
      derivedImageExternal ρ p :=
  Functor.isoWhiskerRight (derivedPullbackIsoTensor p) _ ≪≫
    Functor.isoWhiskerLeft _ ((derivedTensor W).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app _) ≪≫
      Functor.isoWhiskerRight (derivedExternalProductObjSingleIso _)
        (derivedPullback (Map.diagonal W))) ≪≫
    (Functor.associator _ _ _).symm

instance : Localization.Lifting DerivedCategory.Q (quasiIso A.Modules (up ℤ))
    (HomologicalComplex₂.totalisation (imageExternal ρ p ⋙ bar (Map.diagonal W).bimodule) ⋙
      DerivedCategory.Q)
    (derivedImageExternal ρ p) :=
  HomologicalComplex₂.mapMapLifting (bar (Map.diagonal W).bimodule) (tensorWith p.bimodule)
    ((GradedRingDiagram.externalProduct W W).obj (ρ.directImage.obj (unitSheaf A)))
    (derivedPullbackFactors (Map.diagonal W))

instance : Localization.Lifting DerivedCategory.Q (quasiIso A.Modules (up ℤ))
    (ρ.directImage.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
    ρ.directImage.mapDerivedCategory :=
  ⟨ρ.directImage.mapDerivedCategoryFactors⟩

/-- **Multiplication into the direct image on derived categories.** -/
def derivedTensorImageMap :
    derivedPullback p ⋙ (derivedTensor W).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj (ρ.directImage.obj (unitSheaf A))) ⟶
      ρ.directImage.mapDerivedCategory :=
  (derivedTensorImageIso ρ p).hom ≫
    Localization.liftNatTrans DerivedCategory.Q (quasiIso A.Modules (up ℤ))
      (HomologicalComplex₂.totalisation (imageExternal ρ p ⋙ bar (Map.diagonal W).bimodule) ⋙
        DerivedCategory.Q)
      (ρ.directImage.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) _ _
      (Functor.whiskerRight (HomologicalComplex₂.totalisationMap hρ.barToImage ≫
        (HomologicalComplex₂.totalisationSingleIso ρ.directImage).hom) DerivedCategory.Q)

/-- **At bounded coherent complexes multiplication into the direct image is an isomorphism.** -/
theorem isIso_derivedTensorImageMap_app {K : DerivedCategory A.Modules}
    (hK : isBoundedCoherent A K) : IsIso (hρ.derivedTensorImageMap.app K) :=
  HomologicalComplex₂.isIso_app_of_bounded (bar (Map.diagonal W).bimodule)
    (jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := W.Site)) (imageExternal ρ p)
    (isInvertedBy_totalisation_bar (Map.diagonal W).bimodule) hρ.barToImage hK.1
    (fun k _ ⟨i⟩ => hρ.quasiIso_barToImage ((hK.2 k).of_iso i.symm)) (derivedTensorImageIso ρ p)
    (γ := hρ.derivedTensorImageMap) rfl

/-- **Tensoring the direct image of the structure sheaf with a pullback is the direct image**,
naturally on bounded coherent complexes. -/
def derivedTensorImageBoundedIso :
    (isBoundedCoherent A).ι ⋙ derivedPullback p ⋙ (derivedTensor W).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj (ρ.directImage.obj (unitSheaf A))) ≅
      (isBoundedCoherent A).ι ⋙ ρ.directImage.mapDerivedCategory :=
  have (K : (isBoundedCoherent A).FullSubcategory) :
      IsIso ((Functor.whiskerLeft (isBoundedCoherent A).ι hρ.derivedTensorImageMap).app K) :=
    hρ.isIso_derivedTensorImageMap_app K.2
  have := NatIso.isIso_of_isIso_app
    (Functor.whiskerLeft (isBoundedCoherent A).ι hρ.derivedTensorImageMap)
  asIso (Functor.whiskerLeft (isBoundedCoherent A).ι hρ.derivedTensorImageMap)

end Comorphism.IsSectionOf

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
