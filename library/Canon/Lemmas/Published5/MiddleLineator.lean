/-
In a bimodule category, acting from the right by a fixed object commutes with the left action
through the middle associators.
-/
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.TensorCat.BimoduleBalanced

/-!
# The middle associator as a lineator

* `Published5.leftLinearActionRight`: on a bimodule category the functor `- ⊙ᵣ d` is a module
  functor for the left action, with the middle associators as lineators.
* `Published5.isLeftModuleTransformation_map`, `Published5.isLeftModuleTransformation_tensor`,
  `Published5.isLeftModuleTransformation_unit`: the morphisms `m ⊴ᵣ f`, the associators and the
  unitors of the right action are module transformations.
* `Published5.isLeftModuleTransformation_whiskerLeft`,
  `Published5.isLeftModuleTransformation_whiskerRight`: module transformations stay module
  transformations when they are whiskered by a module functor.
-/

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v u

section Middle

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- The middle associator is natural in the object acting from the left. -/
@[reassoc]
theorem middleAssocIso_naturality_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c' m d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)

/-- The middle associator is natural in the object acted on. -/
@[reassoc]
theorem middleAssocIso_naturality_middle (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    (c ⊴ₗ g) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c m' d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (g ⊵ᵣ d) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)

/-- The middle associator is natural in the object acting from the right. -/
@[reassoc]
theorem middleAssocIso_naturality_right (c : C) (m : M) {d d' : D} (h : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (BimoduleCategory.middleAssocIso c m d').hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ h) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h

/-- On a bimodule category the functor `m ↦ m ⊙ᵣ d` is a module functor for the left action: its
lineators are the middle associators `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)`. -/
@[instance_reducible]
def leftLinearActionRight (d : D) : (MonoidalRightAction.actionRight M d).LeftLinear C :=
  leftLinearOfLineator (MonoidalRightAction.actionRight M d)
    (fun c m => BimoduleCategory.middleAssocIso c m d)
    (fun f m => middleAssocIso_naturality_left f m d)
    (fun c _ _ f => middleAssocIso_naturality_middle c f d)
    (fun c c' m => (BimoduleCategory.pentagon_left c c' m d).symm)
    (fun m => BimoduleCategory.triangle_left m d)

attribute [local instance] leftLinearActionRight leftLinearComp leftLinearId

/-- The natural transformation `m ⊴ᵣ f` is a module transformation. -/
theorem isLeftModuleTransformation_map {d d' : D} (f : d ⟶ d') :
    ((MonoidalRightAction.curriedAction D M).map f).IsLeftModuleTransformation C :=
  fun c m => (middleAssocIso_naturality_right c m f).symm

/-- The associators `m ⊙ᵣ (d ⊗ d') ≅ (m ⊙ᵣ d) ⊙ᵣ d'` of a right action, as an isomorphism of
functors of `m`. -/
@[simps!]
def actionRightTensorIso (M : Type u) [Category.{v} M] [MonoidalRightAction D M] (d d' : D) :
    MonoidalRightAction.actionRight M (d ⊗ d') ≅
      MonoidalRightAction.actionRight M d ⋙ MonoidalRightAction.actionRight M d' :=
  NatIso.ofComponents (fun m => αᵣ m d d') fun {m m'} f => by
    change f ⊵ᵣ (d ⊗ d') ≫ (αᵣ m' d d').hom = (αᵣ m d d').hom ≫ (f ⊵ᵣ d) ⊵ᵣ d'
    simp

/-- The associators of the right action of a bimodule category are a module transformation. -/
theorem isLeftModuleTransformation_tensor (d d' : D) :
    (actionRightTensorIso M d d').hom.IsLeftModuleTransformation C :=
  fun c m => BimoduleCategory.pentagon_right c m d d'

/-- The unitors of the right action of a bimodule category are a module transformation. -/
theorem isLeftModuleTransformation_unit :
    (MonoidalRightAction.actionUnitNatIso D M).hom.IsLeftModuleTransformation C :=
  fun c m => (BimoduleCategory.triangle_right c m).trans (Category.comp_id _).symm

end Middle

section Whisker

variable {C M N P : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
  [MonoidalLeftAction C M] [Category.{v} N] [MonoidalLeftAction C N] [Category.{v} P]
  [MonoidalLeftAction C P]

attribute [local instance] leftLinearComp

/-- Whiskering a module transformation by a module functor that is applied afterwards gives a
module transformation. -/
theorem isLeftModuleTransformation_whiskerRight {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C]
    {η : F ⟶ G} (hη : η.IsLeftModuleTransformation C) (H : N ⥤ P) [H.LeftLinear C] :
    (Functor.whiskerRight η H).IsLeftModuleTransformation C := fun c m => by
  have h := hη c m
  change (H.map (δₗ F c m) ≫ δₗ H c (F.obj m)) ≫ c ⊴ₗ H.map (η.app m) =
    H.map (η.app (c ⊙ₗ m)) ≫ H.map (δₗ G c m) ≫ δₗ H c (G.obj m)
  rw [← Functor.map_comp_assoc, ← h, Functor.map_comp_assoc, δₗ_naturality_right, Category.assoc]

/-- Whiskering a module transformation by a module functor that is applied first gives a module
transformation. -/
theorem isLeftModuleTransformation_whiskerLeft (F : M ⥤ N) [F.LeftLinear C] {G H : N ⥤ P}
    [G.LeftLinear C] [H.LeftLinear C] {η : G ⟶ H} (hη : η.IsLeftModuleTransformation C) :
    (Functor.whiskerLeft F η).IsLeftModuleTransformation C := fun c m => by
  have h := hη c (F.obj m)
  change (G.map (δₗ F c m) ≫ δₗ G c (F.obj m)) ≫ c ⊴ₗ η.app (F.obj m) =
    η.app (F.obj (c ⊙ₗ m)) ≫ H.map (δₗ F c m) ≫ δₗ H c (F.obj m)
  rw [Category.assoc, h, ← NatTrans.naturality_assoc]

end Whisker

end Published5
