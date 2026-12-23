import Canon.Lemmas.TensorCat.GCrossed.OfBraided
import Canon.Lemmas.TensorCat.TwistKink

/-!
# The kink and the transport of a trivial action

For a braided pivotal category with a grading, seen as a braided crossed category with trivial
action, the morphism that closes the crossed braiding of an object with itself on the right is
the twist of the pivotal structure, and the identifications of the functors of the action are
identities.

* `TensorCat.BraidedGCrossed.ofBraided_kink`: the closed crossed braiding.
* `TensorCat.BraidedGCrossed.ofBraided_unitIso_hom_app`,
  `TensorCat.BraidedGCrossed.ofBraided_transport`: the identifications.
-/

universe w w' v u

namespace TensorCat.BraidedGCrossed

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (γ : Grading G C)
  (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X)

/-- The unit isomorphism of the trivial action is the identity. -/
theorem ofBraided_unitIso_hom_app (X : C) :
    ((ofBraided k γ hγ).action.unitIso.hom.app X : X ⟶ X) = 𝟙 X :=
  ((ofBraided k γ hγ).action.unitIso_hom_app_F 1 X).trans
    (by change 𝟙 X ≫ eqToHom _ = 𝟙 _; simp)

/-- The identification of the functor of `g⁻¹` after that of `g` with the identity changes
nothing. -/
theorem ofBraided_transport (g : G) {X Y : C} (f : X ⟶ Y) :
    (f ≫ ((ofBraided k γ hγ).action.γ g⁻¹ g).hom.app Y ≫
        eqToHom (congrArg (fun m => ((ofBraided k γ hγ).action.F m).obj Y) (inv_mul_cancel g)) ≫
          (ofBraided k γ hγ).action.unitIso.hom.app Y : X ⟶ Y) = f := by
  rw [ofBraided_unitIso_hom_app]
  change f ≫ 𝟙 Y ≫ eqToHom _ ≫ 𝟙 Y = f
  simp

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The crossed braiding of an object with itself, closed on the right, is the twist of the
pivotal structure. -/
theorem ofBraided_kink (g : G) (X : C) (hX : γ.component g X) :
    (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫
      ((ofBraided k γ hγ).braiding g X hX X).hom ▷ (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).hom ≫
      X ◁ ((pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ (ρ_ X).hom =
      (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X := by
  rw [pivotalTwist_hom_app_eq_rightPartialTrace]
  dsimp only [Pivotal.rightPartialTrace]
  rw [PivotalCategoryB.leftDualPairing_evaluation]
  rfl

end TensorCat.BraidedGCrossed
