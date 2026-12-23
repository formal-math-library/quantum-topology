/-
The dual category of a module category over a left and over a right action.
-/
import Canon.CategoryTheory.Bicategory.FullyDualizable
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Canon.TensorCat.ModuleEnd
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Module endofunctors over a right action

The objects of the dual category of a module category are its right exact module endofunctors.
`TensorCat.ModuleEnd` takes them over a left action, with `F ⊗ G` the functor that first applies
`G`.  `CategoryTheory.MonoidalCategory.RightModuleEndofunctor` takes all module endofunctors over a
right action, with `F ⊗ G` the functor that first applies `F`.

A right action of `C` is a left action of `C` with the reversed tensor product, so the first
category, with the reversed tensor product, is the full monoidal subcategory of the second one on
the right exact linear functors.

## Main results

* `SharedLemmasB.ModuleEndofunctors.toRight`: the functor to the endofunctors over a right action,
  full and faithful (`fullyFaithfulToRight`) and monoidal (`coreMonoidalToRight`).
* `SharedLemmasB.ModuleEndofunctors.mem_essImage_toRight_iff`: its image.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction TensorCat MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear
open scoped MonoidalRightAction

namespace SharedLemmasB.ModuleEndofunctors

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]

/-- A module structure for the right action of `C` from one for the left action of the monoidal
opposite. -/
@[instance_reducible]
def rightLinear (F : M ⥤ M) [F.LeftLinear Cᴹᵒᵖ] : F.RightLinear C where
  μᵣ m c := μₗ F (mop c) m
  δᵣ m c := δₗ F (mop c) m
  μᵣ_naturality_right m _ _ f := μₗ_naturality_left F f.mop m
  μᵣ_naturality_left f c := μₗ_naturality_right F (mop c) f
  μᵣ_associativity m c c' := μₗ_associativity F (mop c') (mop c) m
  μᵣ_unitality m := μₗ_unitality (C := Cᴹᵒᵖ) F m
  δᵣ_naturality_right m _ _ f := δₗ_naturality_left F f.mop m
  δᵣ_naturality_left f c := δₗ_naturality_right F (mop c) f
  δᵣ_associativity m c c' := δₗ_associativity F (mop c') (mop c) m
  δᵣ_unitality_inv m := δₗ_unitality_inv (C := Cᴹᵒᵖ) F m
  μᵣ_comp_δᵣ m c := μₗ_comp_δₗ F (mop c) m
  δᵣ_comp_μᵣ m c := δₗ_comp_μₗ F (mop c) m

/-- A module structure for the left action of the monoidal opposite of `C` from one for the right
action of `C`. -/
@[instance_reducible]
def leftLinear (F : M ⥤ M) [F.RightLinear C] : F.LeftLinear Cᴹᵒᵖ where
  μₗ c m := μᵣ F m (unmop c)
  δₗ c m := δᵣ F m (unmop c)
  μₗ_naturality_left f m := μᵣ_naturality_right F m f.unmop
  μₗ_naturality_right c _ _ f := μᵣ_naturality_left F f (unmop c)
  μₗ_associativity c c' m := μᵣ_associativity F m (unmop c') (unmop c)
  μₗ_unitality m := μᵣ_unitality F m
  δₗ_naturality_left f m := δᵣ_naturality_right F m f.unmop
  δₗ_naturality_right c _ _ f := δᵣ_naturality_left F f (unmop c)
  δₗ_associativity c c' m := δᵣ_associativity F m (unmop c') (unmop c)
  δₗ_unitality_inv m := δᵣ_unitality_inv F m
  μₗ_comp_δₗ c m := μᵣ_comp_δᵣ F m (unmop c)
  δₗ_comp_μₗ c m := δᵣ_comp_μᵣ F m (unmop c)

variable (k C M) in
/-- The functor from the dual category for the left action of the monoidal opposite of `C` to the
module endofunctors for the right action of `C`, with the reversed tensor product. -/
def toRight : ModuleEnd k Cᴹᵒᵖ M ⥤ (RightModuleEndofunctor C M)ᴹᵒᵖ where
  obj F := mop { toFunctor := F.toFunctor, rightLinear := rightLinear F.toFunctor }
  map {F G} f := Quiver.Hom.mop ⟨ModuleEnd.natTrans f, fun m c => by
    have h := ModuleEnd.natTrans_μₗ f (mop c) m
    exact h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The morphisms of module endofunctors are the same for the two actions. -/
def fullyFaithfulToRight : (toRight k C M).FullyFaithful where
  preimage {F G} f := ⟨f.unmop.1, fun c m => by
    have h := f.unmop.2 m (unmop c)
    change f.unmop.1.app m ⊵ᵣ unmop c ≫ μₗ G.toFunctor c m =
      μₗ F.toFunctor c m ≫ f.unmop.1.app (c ⊙ₗ m) at h
    rw [← cancel_mono (μₗ G.toFunctor c m), Category.assoc, Category.assoc, δₗ_comp_μₗ,
      Category.comp_id, ← cancel_epi (μₗ F.toFunctor c m), μₗ_comp_δₗ_assoc]
    exact h⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The functor between the two kinds of module endofunctors is monoidal: in both categories the
tensor product is composition, in the two orders. -/
def coreMonoidalToRight : (toRight k C M).CoreMonoidal where
  εIso := Iso.refl _
  μIso F G := (RightModuleEndofunctor.isoMk (Iso.refl (G.toFunctor ⋙ F.toFunctor)) fun m c => by
    have h : 𝟙 ((G.toFunctor ⋙ F.toFunctor).obj m) ⊵ᵣ c ≫ μₗ (F ⊗ G).toFunctor (mop c) m =
        μₗ (F ⊗ G).toFunctor (mop c) m ≫ 𝟙 ((G.toFunctor ⋙ F.toFunctor).obj (m ⊙ᵣ c)) :=
      (congrArg (· ≫ _) (MonoidalRightAction.id_actionHomLeft c _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact h).mop
  μIso_hom_natural_left {F G} f X := Quiver.Hom.unmop_inj (RightModuleEndofunctor.hom_ext
    (NatTrans.ext (funext fun m => by
      change (ModuleEnd.natTrans f).app (X.toFunctor.obj m) ≫ 𝟙 _ =
        𝟙 _ ≫ (ModuleEnd.natTrans f).app (X.toFunctor.obj m)
      simp)))
  μIso_hom_natural_right X f := Quiver.Hom.unmop_inj (RightModuleEndofunctor.hom_ext
    (NatTrans.ext (funext fun m => by
      change X.toFunctor.map ((ModuleEnd.natTrans f).app m) ≫ 𝟙 _ =
        𝟙 _ ≫ X.toFunctor.map ((ModuleEnd.natTrans f).app m)
      simp)))
  associativity X Y Z := Quiver.Hom.unmop_inj (RightModuleEndofunctor.hom_ext
    (NatTrans.ext (funext fun m => by
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ X.toFunctor.map (𝟙 _) ≫ 𝟙 _
      simp)))
  left_unitality X := Quiver.Hom.unmop_inj (RightModuleEndofunctor.hom_ext
    (NatTrans.ext (funext fun m => by
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp)))
  right_unitality X := Quiver.Hom.unmop_inj (RightModuleEndofunctor.hom_ext
    (NatTrans.ext (funext fun m => by
      change 𝟙 _ = X.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp)))

/-- **The module endofunctors of the dual category.** Over a right action, a module endofunctor
comes from the dual category for the monoidal opposite exactly when it is linear and right exact. -/
theorem mem_essImage_toRight_iff (F : RightModuleEndofunctor C M) :
    (toRight k C M).essImage (mop F) ↔ F.toFunctor.IsRightExactLinear k := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    let i : G.toFunctor ≅ F.toFunctor :=
      { hom := e.hom.unmop.1
        inv := e.inv.unmop.1
        hom_inv_id := congrArg (fun f => f.unmop.1) e.hom_inv_id
        inv_hom_id := congrArg (fun f => f.unmop.1) e.inv_hom_id }
    exact ⟨Functor.additive_of_iso i, Functor.linear_of_iso k i,
      preservesFiniteColimits_of_natIso i⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨{ toFunctor := F.toFunctor
             additive := h₁
             linear := h₂
             preservesFiniteColimits := h₃
             leftLinear := leftLinear F.toFunctor }, ⟨Iso.refl _⟩⟩

end SharedLemmasB.ModuleEndofunctors
