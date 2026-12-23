/-
The functor between the two categories of local modules preserves the twists.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links5.Proofs.LocalModules.Braided
import Canon.Published5.LocalModules.Twist

/-!
# The twist of local modules in two presentations

Let `A` be a separable commutative algebra of a ribbon category `C` on which the twist is trivial.
The twist of a local module is that of the underlying object of `C`.  Among the retracts of free
modules it is the twist of the generator followed by the idempotent: the functor
`Links5.localToRetract hA` carries the one to the other.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits

namespace Links5

open Canon Canon.CentralAlgebra TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

omit [IsCommMonObj A] in
/-- The image of a morphism of local modules is the morphism of the generators followed by the
idempotent. -/
theorem localToRetract_map_hom_f (hA : IsSeparableAlgebra A) {M N : LocalMod A} (f : M ⟶ N) :
    ((localToRetract hA).map f).hom.f =
      (FreeModule.free (centralOf A)).map f.1 ≫ ((localToRetract hA).obj N).obj.p := by
  have h : (⟨f.1 ≫ LocalMod.sec hA N⟩ : (FreeMod.of M.X : FreeMod A) ⟶ FreeMod.of N.X) =
      FreeMod.inc f.1 ≫ LocalMod.idem hA N :=
    FreeMod.hom_ext (FreeMod.of_inc_comp_hom f.1 (LocalMod.idem hA N)).symm
  exact (congrArg (extendFree A).map h).trans (((extendFree A).map_comp _ _).trans
    (congrArg (· ≫ _) (extendFree_map_inc A f.1)))

/-- An endomorphism of a local module that is the twist on the underlying object is carried to the
twist of the generator cut down by the idempotent. -/
theorem localToRetract_map_twist [RigidCategory C] [RibbonCategory C] (hA : IsSeparableAlgebra A)
    (hθ : (RibbonCategory.twist A).hom = 𝟙 A) {M : LocalMod A} (f : M ⟶ M)
    (hf : f.1 = (RibbonCategory.twist M.X).hom) :
    (localToRetract hA).map f = (LocalModules.twist hθ ((localToRetract hA).obj M)).hom :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ ((localToRetract_map_hom_f hA f).trans
    (congrArg (fun t => (FreeModule.free (centralOf A)).map t ≫ _) hf)))

/-- **The published twist of a local module is the twist of the proofs.** -/
theorem localToRetract_map_twist_app [RigidCategory C] [RibbonCategory C]
    (hA : IsSeparableAlgebra A) (hθ : (RibbonCategory.twist A).hom = 𝟙 A) (M : LocalMod A) :
    (localToRetract hA).map
        ((Published5.LocalModules.twist (isRibbon_otherTwist C).1 hθ).hom.app M) =
      (LocalModules.twist hθ ((localToRetract hA).obj M)).hom :=
  localToRetract_map_twist hA hθ _ rfl

end Links5
