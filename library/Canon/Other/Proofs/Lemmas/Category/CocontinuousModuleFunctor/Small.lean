import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Yoneda
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Evaluation at a split generator

If every evaluation `U m ⊙ₗ g ⟶ m` splits, a morphism of module functors is determined by its
component at `g` and is invertible when that component is, so the category of module functors has
small spaces of morphisms. Its copy with small spaces of morphisms is a linear category.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  {g : M} {U : M ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)
  (hsplit : ∀ m, ∃ s : m ⟶ U.obj m ⊙ₗ g, s ≫ InternalEnd.ev adj m = 𝟙 m)

/-- The component at an object acted on is the acted component. -/
theorem app_actionObj {F G : CocontinuousModuleFunctor k C M L} (α : F ⟶ G) (c : C) (m : M) :
    app α (c ⊙ₗ m) = δₗ F.obj.functor c m ≫ c ⊴ₗ app α m ≫ μₗ G.obj.functor c m := by
  rw [← app_μₗ, Functor.LeftLinear.δₗ_comp_μₗ_assoc]

include hsplit in
/-- A morphism of module functors is determined by its component at a split generator. -/
theorem hom_ext_of_split {F G : CocontinuousModuleFunctor k C M L} {α β : F ⟶ G}
    (h : app α g = app β g) : α = β := hom_ext fun m ↦ by
  obtain ⟨s, hs⟩ := hsplit m
  have : ∀ γ : F ⟶ G, app γ m =
      F.obj.functor.map s ≫ app γ (U.obj m ⊙ₗ g) ≫ G.obj.functor.map (InternalEnd.ev adj m) :=
    fun γ ↦ by
      rw [← γ.hom.natTrans.naturality, ← F.obj.functor.map_comp_assoc, hs,
        CategoryTheory.Functor.map_id, Category.id_comp]
  rw [this α, this β, app_actionObj, app_actionObj, h]

include hsplit in
/-- Between cocontinuous module functors there are small sets of morphisms. -/
theorem locallySmall : LocallySmall.{v} (CocontinuousModuleFunctor k C M L) :=
  have : (forget k C M L ⋙ (evaluation M L).obj g).Faithful :=
    ⟨fun h ↦ hom_ext_of_split adj hsplit h⟩
  locallySmall_of_faithful (forget k C M L ⋙ (evaluation M L).obj g)

section Shrink

variable [Preadditive C] [Linear k C] [IsBilinearAction k C L]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]

/-- The scalar action on small morphisms of module functors. -/
noncomputable instance (X Y : ShrinkHoms (CocontinuousModuleFunctor k C M L)) : SMul k (X ⟶ Y) :=
  ⟨fun r f ↦ (ShrinkHoms.functor (CocontinuousModuleFunctor k C M L)).map
    (r • (ShrinkHoms.inverse (CocontinuousModuleFunctor k C M L)).map f)⟩

theorem inverse_map_smul {X Y : ShrinkHoms (CocontinuousModuleFunctor k C M L)} (r : k)
    (f : X ⟶ Y) : (ShrinkHoms.inverse (CocontinuousModuleFunctor k C M L)).map (r • f) =
      r • (ShrinkHoms.inverse (CocontinuousModuleFunctor k C M L)).map f :=
  (equivShrink _).symm_apply_apply _

/-- The copy with small morphism spaces of the category of module functors is linear. -/
noncomputable instance : Linear k (ShrinkHoms (CocontinuousModuleFunctor k C M L)) :=
  let F := ShrinkHoms.inverse (CocontinuousModuleFunctor k C M L)
  { homModule := fun _ _ ↦
      Function.Injective.module k F.mapAddHom F.map_injective fun r f ↦ inverse_map_smul r f
    smul_comp := fun _ _ _ r f g ↦ F.map_injective (by
      rw [Functor.map_comp, inverse_map_smul, Linear.smul_comp, ← Functor.map_comp]
      exact (inverse_map_smul r (f ≫ g)).symm)
    comp_smul := fun _ _ _ f r g ↦ F.map_injective (by
      rw [Functor.map_comp, inverse_map_smul, Linear.comp_smul, ← Functor.map_comp]
      exact (inverse_map_smul r (f ≫ g)).symm) }

end Shrink

end Canon.CocontinuousModuleFunctor
