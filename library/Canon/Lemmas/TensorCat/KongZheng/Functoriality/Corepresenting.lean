/-
Morphisms between actions, through an object corepresenting the morphisms into an action.
-/
import Canon.Lemmas.TensorCat.ActionCounit

/-!
# Corepresenting objects for a right action

For objects `m`, `m'` of a category with a right action of `B`, a morphism `ω : m ⟶ m' ⊙ᵣ Ω`
corepresents `X ↦ Hom (m, m' ⊙ᵣ X)` when `g ↦ ω ≫ m' ⊴ᵣ g` is bijective for every `X`.  Then
morphisms `m ⊙ᵣ Z ⟶ m' ⊙ᵣ W` are morphisms `Ω ⊗ Z ⟶ W`, for an object `Z` with a dual.

* `TensorCat.Corepresents`: the condition.
* `TensorCat.Corepresents.bijective_bend`: the statement.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalRightAction

universe v u v₂ u₂

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The morphism `ω : m ⟶ m' ⊙ᵣ Ω` corepresents the morphisms from `m` into `m' ⊙ᵣ X`. -/
def Corepresents {m m' : M} {Ω : B} (ω : m ⟶ m' ⊙ᵣ Ω) : Prop :=
  ∀ X : B, Function.Bijective fun g : Ω ⟶ X => ω ≫ m' ⊴ᵣ g

namespace Corepresents

variable {m m' : M} {Ω : B} {ω : m ⟶ m' ⊙ᵣ Ω}

/-- The transposes of the two sides agree. -/
theorem bend_symm {Z Z' : B} [ExactPairing Z Z'] {W : B} (h : Ω ⟶ W ⊗ Z') :
    ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ (tensorRightHomEquiv Ω Z Z' W).symm h =
      (actionRightHomEquiv Z' Z m (m' ⊙ᵣ W)).symm (ω ≫ m' ⊴ᵣ h ≫ (αᵣ m' W Z').hom) := by
  have h1 : (αᵣ m' W Z').hom ⊵ᵣ Z ≫ (αᵣ (m' ⊙ᵣ W) Z' Z).inv =
      (αᵣ m' (W ⊗ Z') Z).inv ≫ m' ⊴ᵣ (α_ W Z' Z).hom ≫ (αᵣ m' W (Z' ⊗ Z)).hom := by
    rw [Iso.eq_inv_comp, ← cancel_mono (αᵣ (m' ⊙ᵣ W) Z' Z).hom]
    simp
  rw [actionRightHomEquiv_symm_apply, actionRightCounit_eq,
    MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% h1]
  simp [tensorRightHomEquiv, MonoidalRightAction.action_actionHomRight,
    MonoidalRightAction.actionHom_rightUnitor, MonoidalRightAction.actionHomRight_whiskerRight]

/-- Morphisms `m ⊙ᵣ Z ⟶ m' ⊙ᵣ W` are morphisms `Ω ⊗ Z ⟶ W`. -/
theorem bijective_bend (hω : Corepresents ω) (Z Z' : B) [ExactPairing Z Z'] (W : B) :
    Function.Bijective fun g : Ω ⊗ Z ⟶ W => ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ g := by
  let e : (Ω ⊗ Z ⟶ W) ≃ (m ⊙ᵣ Z ⟶ m' ⊙ᵣ W) :=
    (tensorRightHomEquiv Ω Z Z' W).trans <| (Equiv.ofBijective _ (hω (W ⊗ Z'))).trans <|
      ((Iso.refl m).homCongr (αᵣ m' W Z')).trans (actionRightHomEquiv Z' Z m (m' ⊙ᵣ W)).symm
  have he : (fun g : Ω ⊗ Z ⟶ W => ω ⊵ᵣ Z ≫ (αᵣ m' Ω Z).inv ≫ m' ⊴ᵣ g) = e := by
    funext g
    obtain ⟨h, rfl⟩ := (tensorRightHomEquiv Ω Z Z' W).symm.surjective g
    rw [bend_symm]
    simp [e, Iso.homCongr]
  rw [he]
  exact e.bijective

end Corepresents

end TensorCat
