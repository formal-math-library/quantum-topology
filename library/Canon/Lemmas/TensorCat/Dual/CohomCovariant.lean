/-
The internal co-Hom functor in its covariant variable: linearity, right exactness and the
lineator for the right action.
-/
import Canon.Lemmas.TensorCat.Dual.CoHom
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Canon.TensorCat.BimoduleBalancedAction

/-!
# The internal co-Hom functor in the covariant variable

Let a linear monoidal category `B` act on the right on a linear category `M`, through an
action that is right exact linear in each variable, and let `ch` be a choice of internal
co-Homs `⟨X, Y⟩` (`TensorCat.CoHom`). For a fixed `X` the functor `Y ↦ ⟨X, Y⟩` is left
adjoint to `Z ↦ X ⊙ᵣ Z`, which commutes with the right actions of `B` by the associator of
the action. Hence

* `TensorCat.CoHom.isRightExactLinear_functor_obj`: `Y ↦ ⟨X, Y⟩` is right exact linear;
* `TensorCat.CoHom.rightLinear`: when the objects of `B` have right duals, `Y ↦ ⟨X, Y⟩`
  commutes with the right actions of `B`, by isomorphisms `⟨X, Y ⊙ᵣ b⟩ ≅ ⟨X, Y⟩ ⊗ b`;
* `TensorCat.CoHom.sigma`, `TensorCat.CoHom.δᵣ_rightLinear`: the lineator is the morphism
  that carries the coevaluation of `⟨X, Y ⊙ᵣ b⟩` to the coevaluation of `⟨X, Y⟩` acted on by
  `b`;
* `TensorCat.CoHom.map_sigma`: the lineator is natural in `X`.

The functor `X ↦ ⟨X, Y⟩` of the contravariant variable is additive and linear
(`TensorCat.CoHom.additive_functor_flip_obj`, `TensorCat.CoHom.linear_functor_flip_obj`).
When `B` is a finite linear abelian category, the internal co-Homs out of `X` exist as soon
as the functor `Z ↦ X ⊙ᵣ Z` preserves finite limits
(`TensorCat.nonempty_coHom_of_preservesFiniteLimits`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalRightAction

open Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

namespace CoHom

section Sigma

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalRightAction B M] (ch : ∀ X Y : M, CoHom B X Y)

/-- The morphism `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b` that carries the coevaluation of
`⟨X, Y ⊙ᵣ b⟩` to the coevaluation of `⟨X, Y⟩` acted on by `b`. -/
def sigma (X Y : M) (b : B) : (ch X (Y ⊙ᵣ b)).obj ⟶ (ch X Y).obj ⊗ b :=
  (ch X (Y ⊙ᵣ b)).homEquiv _ ((ch X Y).coev ⊵ᵣ b ≫ (αᵣ X (ch X Y).obj b).inv)

/-- The morphism `sigma` carries the coevaluation of `⟨X, Y ⊙ᵣ b⟩` to the coevaluation of
`⟨X, Y⟩` acted on by `b`, followed by the inverse associator of the action. -/
@[reassoc]
theorem coev_sigma (X Y : M) (b : B) :
    (ch X (Y ⊙ᵣ b)).coev ≫ X ⊴ᵣ sigma ch X Y b =
      (ch X Y).coev ⊵ᵣ b ≫ (αᵣ X (ch X Y).obj b).inv :=
  coev_comp_homEquiv _ _

/-- The morphisms `sigma` are natural in the first variable of the internal co-Hom. -/
theorem map_sigma {X X' : M} (g : X ⟶ X') (Y : M) (b : B) :
    map ch g (𝟙 (Y ⊙ᵣ b)) ≫ sigma ch X Y b = sigma ch X' Y b ≫ map ch g (𝟙 Y) ▷ b := by
  apply (ch X' (Y ⊙ᵣ b)).hom_ext_coev
  have h₃ : X' ⊴ᵣ (map ch g (𝟙 Y) ▷ b) = (αᵣ X' (ch X' Y).obj b).hom ≫
      (X' ⊴ᵣ map ch g (𝟙 Y)) ⊵ᵣ b ≫ (αᵣ X' (ch X Y).obj b).inv :=
    MonoidalRightAction.actionHomRight_whiskerRight _ _ _
  have h₄ : g ⊵ᵣ ((ch X Y).obj ⊗ b) = (αᵣ X (ch X Y).obj b).hom ≫
      (g ⊵ᵣ (ch X Y).obj) ⊵ᵣ b ≫ (αᵣ X' (ch X Y).obj b).inv :=
    MonoidalRightAction.actionHomLeft_tensor _ _ _
  have h₅ := coev_map_id_right ch g Y
  rw [MonoidalRightAction.actionHomRight_comp, coev_map_id_right_assoc,
    MonoidalRightAction.actionHomRight_comp, coev_sigma_assoc, h₃, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, h₅,
    ← MonoidalRightAction.action_exchange, coev_sigma_assoc, h₄, Iso.inv_hom_id_assoc,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc]

end Sigma

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  [Preadditive B] [Linear k B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
  (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
  (ch : ∀ X Y : M, CoHom B X Y)

include h

/-- The corepresenting bijections of an internal co-Hom are additive. -/
theorem homEquiv_add {X Y : M} (c : CoHom B X Y) {Z : B} (f g : Y ⟶ X ⊙ᵣ Z) :
    c.homEquiv Z (f + g) = c.homEquiv Z f + c.homEquiv Z g := by
  have hX : ((MonoidalRightAction.curriedAction B M).flip.obj X).Additive := (h.2 X).1
  have hadd : ∀ a b : c.obj ⟶ Z, X ⊴ᵣ (a + b) = X ⊴ᵣ a + X ⊴ᵣ b := fun a b =>
    ((MonoidalRightAction.curriedAction B M).flip.obj X).map_add
  apply (c.homEquiv Z).symm.injective
  rw [Equiv.symm_apply_apply, homEquiv_symm_apply, hadd, Preadditive.comp_add,
    coev_comp_homEquiv, coev_comp_homEquiv]

/-- The corepresenting bijections of an internal co-Hom are linear. -/
theorem homEquiv_smul {X Y : M} (c : CoHom B X Y) {Z : B} (r : k) (f : Y ⟶ X ⊙ᵣ Z) :
    c.homEquiv Z (r • f) = r • c.homEquiv Z f := by
  have hX : ((MonoidalRightAction.curriedAction B M).flip.obj X).Linear k := (h.2 X).2.1
  have hsmul : ∀ a : c.obj ⟶ Z, X ⊴ᵣ (r • a) = r • X ⊴ᵣ a := fun a => hX.map_smul a r
  apply (c.homEquiv Z).symm.injective
  rw [Equiv.symm_apply_apply, homEquiv_symm_apply, hsmul, Linear.comp_smul,
    coev_comp_homEquiv]

/-- The morphisms induced between internal co-Homs are additive in the morphism of the
first variable. -/
theorem map_add_left {X X' Y Y' : M} (g g' : X ⟶ X') (f : Y ⟶ Y') :
    map ch (g + g') f = map ch g f + map ch g' f := by
  have hb : ((MonoidalRightAction.curriedAction B M).obj (ch X Y').obj).Additive :=
    (h.1 (ch X Y').obj).1
  have hadd : (g + g') ⊵ᵣ (ch X Y').obj = g ⊵ᵣ (ch X Y').obj + g' ⊵ᵣ (ch X Y').obj :=
    ((MonoidalRightAction.curriedAction B M).obj (ch X Y').obj).map_add
  unfold map
  rw [hadd, Preadditive.comp_add, Preadditive.comp_add, homEquiv_add h]

/-- The morphisms induced between internal co-Homs are linear in the morphism of the first
variable. -/
theorem map_smul_left {X X' Y Y' : M} (r : k) (g : X ⟶ X') (f : Y ⟶ Y') :
    map ch (r • g) f = r • map ch g f := by
  have hb : ((MonoidalRightAction.curriedAction B M).obj (ch X Y').obj).Linear k :=
    (h.1 (ch X Y').obj).2.1
  have hsmul : (r • g) ⊵ᵣ (ch X Y').obj = r • g ⊵ᵣ (ch X Y').obj := hb.map_smul g r
  unfold map
  rw [hsmul, Linear.comp_smul, Linear.comp_smul, homEquiv_smul h]

/-- For a fixed second variable the internal co-Hom functor `X ↦ ⟨X, Y⟩`, on the opposite
category, is additive. -/
theorem additive_functor_flip_obj (Y : M) : ((functor ch).flip.obj Y).Additive where
  map_add {_ _} {g g'} := map_add_left h ch g.unop g'.unop (𝟙 Y)

attribute [local instance] opLinear in
/-- For a fixed second variable the internal co-Hom functor `X ↦ ⟨X, Y⟩`, on the opposite
category, is linear. -/
theorem linear_functor_flip_obj (Y : M) :
    letI := additive_functor_flip_obj h ch Y
    ((functor ch).flip.obj Y).Linear k :=
  letI := additive_functor_flip_obj h ch Y
  { map_smul := fun g r => map_smul_left h ch r g.unop (𝟙 Y) }

/-- For a fixed first variable the internal co-Hom functor `Y ↦ ⟨X, Y⟩` is right exact
linear: it is left adjoint to the functor `Z ↦ X ⊙ᵣ Z`, which is additive and linear. -/
theorem isRightExactLinear_functor_obj (X : M) :
    IsRightExactLinear k ((functor ch).obj (op X)) := by
  have hadd : (MonoidalRightAction.actionLeft B X).Additive := (h.2 X).1
  have hlin : (MonoidalRightAction.actionLeft B X).Linear k := (h.2 X).2.1
  have h₁ : ((functor ch).obj (op X)).Additive := (adjunction ch X).left_adjoint_additive
  have h₂ : PreservesColimitsOfSize.{0, 0} ((functor ch).obj (op X)) :=
    (adjunction ch X).leftAdjoint_preservesColimits
  exact ⟨h₁, linear_leftAdjoint (adjunction ch X), PreservesFiniteColimits.mk
    fun J _ _ => inferInstance⟩

variable [RightRigidCategory B]

/-- When the objects of `B` have right duals, the internal co-Hom functor `Y ↦ ⟨X, Y⟩`
commutes with the right actions of `B`: it is left adjoint to the functor `Z ↦ X ⊙ᵣ Z`,
which commutes with them by the associator of the action. -/
@[instance_reducible]
noncomputable def rightLinear (X : M) : ((functor ch).obj (op X)).RightLinear B :=
  letI : (MonoidalRightAction.actionLeft B X).RightLinear B :=
    BalancedFunctor.ofRightAction.rightLinear k B M h X
  leftAdjointRightLinear (adjunction ch X)

/-- The lineator `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b` of the internal co-Hom functor carries the
coevaluation of `⟨X, Y ⊙ᵣ b⟩` to the coevaluation of `⟨X, Y⟩` acted on by `b`, followed by
the inverse associator of the action. -/
theorem coev_δᵣ (X Y : M) (b : B) :
    letI := rightLinear h ch X
    (ch X (Y ⊙ᵣ b)).coev ≫ X ⊴ᵣ δᵣ ((functor ch).obj (op X)) Y b =
      (ch X Y).coev ⊵ᵣ b ≫ (αᵣ X (ch X Y).obj b).inv :=
  letI : (MonoidalRightAction.actionLeft B X).RightLinear B :=
    BalancedFunctor.ofRightAction.rightLinear k B M h X
  unit_comp_map_leftAdjointδᵣ (adjunction ch X) Y b

/-- The lineators of the internal co-Hom functor `Y ↦ ⟨X, Y⟩` for the right actions of `B`
are the morphisms `sigma`. -/
theorem δᵣ_rightLinear (X Y : M) (b : B) :
    letI := rightLinear h ch X
    δᵣ ((functor ch).obj (op X)) Y b = sigma ch X Y b :=
  (ch X (Y ⊙ᵣ b)).hom_ext_coev ((coev_δᵣ h ch X Y b).trans (coev_sigma ch X Y b).symm)

end CoHom

section Existence

variable {k : Type v} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  [Preadditive B] [Linear k B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]

/-- A linear category `M` with finite limits and finite-dimensional morphism spaces, acted on
the right by a finite linear abelian monoidal category `B` through an action that is right
exact linear in each variable, has the internal co-Homs out of every object `X` for which the
functor `Z ↦ X ⊙ᵣ Z` preserves finite limits: that functor has a left adjoint. -/
theorem nonempty_coHom_of_preservesFiniteLimits [IsFiniteAbelian k B] [HasFiniteLimits M]
    (hfin : ∀ X Y : M, Module.Finite k (X ⟶ Y))
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M)) (X : M)
    [PreservesFiniteLimits ((MonoidalRightAction.curriedAction B M).flip.obj X)] (Y : M) :
    Nonempty (CoHom B X Y) := by
  have := (h.2 X).1
  have := (h.2 X).2.1
  have := IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits
    ((MonoidalRightAction.curriedAction B M).flip.obj X) hfin
  exact ⟨CoHom.ofAdjunction (X := X)
    (Adjunction.ofIsRightAdjoint ((MonoidalRightAction.curriedAction B M).flip.obj X)) Y⟩

end Existence

end TensorCat
