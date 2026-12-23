import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.InverseImageDegreeZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.LogExtensionPullback

/-!
# The first Chern class under inverse images

Let `f : X ⟶ Y` be a morphism of smooth schemes over a field of characteristic zero, `L` and `L'`
line bundles on `Y` and `X` and `φ : L ⟶ f_* L'` a map that takes frames to frames. Then the first
Chern class of `L` goes to that of `L'` under the derived inverse image, and under the inverse
image of modules when that is exact, through `Lf^* O_Y ≅ O_X`.

## Main definitions

* `LanglandsSatake.derivedInverseImageStructureModuleIso`: `Lf^* O_Y ≅ O_X`.

## Main results

* `LanglandsSatake.mapExactFunctor_chernClass_comp`: naturality in `Ext` for exact inverse images.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Limits TopologicalSpace Opposite
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory

namespace SatakePackage.LanglandsSatake

section Generic

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {O N O₀ N₀ : C}

/-- Two composable classes transported along a map of the middle and an isomorphism of the ends. -/
theorem ext_comp_comp_iso (i : O₀ ≅ O) {θ : N ⟶ N₀} {a : Ext O N 1} {b : Ext N O 1}
    {a₀ : Ext O₀ N₀ 1} {b₀ : Ext N₀ O₀ 1}
    (ea : a.comp (Ext.mk₀ θ) (add_zero 1) = (Ext.mk₀ i.inv).comp a₀ (zero_add 1))
    (eb : b.comp (Ext.mk₀ i.inv) (add_zero 1) = (Ext.mk₀ θ).comp b₀ (zero_add 1)) :
    (a₀.comp b₀ (rfl : 1 + 1 = 2)).comp (Ext.mk₀ i.hom) (add_zero 2) =
      (Ext.mk₀ i.hom).comp (a.comp b rfl) (zero_add 2) := by
  have key : (a.comp b rfl).comp (Ext.mk₀ i.inv) (add_zero 2) =
      (Ext.mk₀ i.inv).comp (a₀.comp b₀ rfl) (zero_add 2) := by
    rw [Ext.comp_assoc _ _ _ (rfl : 1 + 1 = 2) (add_zero 1) (by lia), eb,
      ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by lia), ea,
      Ext.comp_assoc _ _ _ (zero_add 1) rfl (by lia)]
  calc (a₀.comp b₀ (rfl : 1 + 1 = 2)).comp (Ext.mk₀ i.hom) (add_zero 2)
      = ((Ext.mk₀ i.hom).comp ((Ext.mk₀ i.inv).comp (a₀.comp b₀ rfl) (zero_add 2))
          (zero_add 2)).comp (Ext.mk₀ i.hom) (add_zero 2) := by
        rw [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
    _ = _ := by
        rw [← key, Ext.comp_assoc _ _ _ (zero_add 2) (add_zero 2) (by lia),
          Ext.comp_assoc _ _ _ (add_zero 2) (add_zero 0) (by lia), Ext.mk₀_comp_mk₀,
          Iso.inv_hom_id, Ext.comp_mk₀_id]

/-- A map of two short exact sequences to the images of two others under a functor, an isomorphism
at the ends: the products of the classes correspond. -/
private theorem ext_comp_comp_iso_of_squares {A : Type*} [Category* A] [Abelian A] (F : A ⥤ C)
    [F.PreservesZeroMorphisms] {Z N U E : A} {N' U' E' : C} {i : N ⟶ U} {p : U ⟶ Z} {j : Z ⟶ E}
    {q : E ⟶ N} {hip : i ≫ p = 0} {hjq : j ≫ q = 0} {i' : N' ⟶ U'} {p' : U' ⟶ O} {j' : O ⟶ E'}
    {q' : E' ⟶ N'} {hip' : i' ≫ p' = 0} {hjq' : j' ≫ q' = 0}
    (hS : ((ShortComplex.mk i p hip).map F).ShortExact)
    (hT : ((ShortComplex.mk j q hjq).map F).ShortExact)
    (hS' : (ShortComplex.mk i' p' hip').ShortExact) (hT' : (ShortComplex.mk j' q' hjq').ShortExact)
    (ι : F.obj Z ≅ O) {θ : N' ⟶ F.obj N} {u : U' ⟶ F.obj U} {G : E' ⟶ F.obj E}
    (s₁ : θ ≫ F.map i = i' ≫ u) (s₂ : u ≫ F.map p ≫ ι.hom = p')
    (t₁ : j' ≫ G = ι.inv ≫ F.map j) (t₂ : G ≫ F.map q = q' ≫ θ) {c : Ext O O 2}
    (hc : c = hS'.extClass.comp hT'.extClass (rfl : 1 + 1 = 2)) :
    (hS.extClass.comp hT.extClass (rfl : 1 + 1 = 2)).comp (Ext.mk₀ ι.hom) (add_zero 2) =
      (Ext.mk₀ ι.hom).comp c (zero_add 2) := by
  subst hc
  let φ : ShortComplex.mk i' p' hip' ⟶ (ShortComplex.mk i p hip).map F :=
    ShortComplex.homMk θ u ι.inv s₁ ((Iso.eq_comp_inv ι).2 ((Category.assoc _ _ _).trans s₂))
  let ψ : ShortComplex.mk j' q' hjq' ⟶ (ShortComplex.mk j q hjq).map F :=
    ShortComplex.homMk ι.inv G θ t₁.symm t₂
  exact ext_comp_comp_iso ι (ShortComplex.ShortExact.extClass_naturality hS' hS φ)
    (ShortComplex.ShortExact.extClass_naturality hT' hT ψ)

end Generic

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth Y.hom] {L : Y.left.Modules} {L' : X.left.Modules} (hL : HasFrames L)
  (hL' : HasFrames L') (φ : L ⟶ (Scheme.Modules.pushforward f.left).obj L')
  (hφ : ∀ (U : Y.left.Opens) (e : Γ(L, U)), IsFrame L e →
    IsFrame L' (V := f.left ⁻¹ᵁ U) (φ.app U e))

set_option synthInstance.maxHeartbeats 400000

include hφ in
/-- The two extensions of `L` under inverse image in degree zero give the class of `L'`. -/
theorem map_extClass_comp_transferPullbackEval :
    (((shortExact_map_augmentationSequence f).extClass).comp
        (shortExact_map_logSequence f hL).extClass rfl).comp
          (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso f).hom).comp (chernClass X L' hL') (zero_add 2) := by
  obtain ⟨G, h₁, h₂⟩ := exists_logSequence_hom f φ hL hL' hφ
  exact ext_comp_comp_iso_of_squares (transferBimodule f).sheafTensorOnSheaves
    (shortExact_map_augmentationSequence f) (shortExact_map_logSequence f hL)
    (augmentationSequence_shortExact X) (logSequence_shortExact X L' hL')
    (transferPullbackEvalIso f) (augmentationPullback_comp f) (oneTensorOne_evaluationAtOne f)
    h₁ h₂ rfl

include hφ in
/-- **The first Chern class is natural for exact inverse images of modules.** -/
theorem mapExactFunctor_chernClass_comp
    [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
    [PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves] :
    ((chernClass Y L hL).mapExactFunctor (transferBimodule f).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso f).hom).comp (chernClass X L' hL') (zero_add 2) := by
  refine Eq.trans ?_ (map_extClass_comp_transferPullbackEval f hL hL' φ hφ)
  refine congrArg (fun z => Ext.comp z (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2)) ?_
  exact (Ext.mapExactFunctor_comp _ (augmentationSequence_shortExact Y).extClass
      (logSequence_shortExact Y L hL).extClass rfl).trans
    (congrArg₂ (fun a b => Ext.comp a b rfl)
      (Ext.mapExactFunctor_extClass _ (augmentationSequence_shortExact Y))
      (Ext.mapExactFunctor_extClass _ (logSequence_shortExact Y L hL)))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [Smooth X.hom] in
/-- The derived inverse image of the functions is the functions. -/
def derivedInverseImageStructureModuleIso :
    (derivedInverseImage f).obj ((singleFunctor _ 0).obj (structureModule Y)) ≅
      (singleFunctor _ 0).obj (structureModule X) :=
  @asIso _ _ _ _ ((inverseImageToDegreeZero f).app (structureModule Y))
      (isIso_inverseImageToDegreeZero_structureModule f) ≪≫
    (singleFunctor _ 0).mapIso (transferPullbackEvalIso f)

end SatakePackage.LanglandsSatake
