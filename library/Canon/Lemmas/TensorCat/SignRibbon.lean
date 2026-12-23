/-
Representations of the group with two elements, with the action of its generator as twist.
-/
import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.Lemmas.CoendAlgebra.GroupFunctions
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.TensorCat.SignRep
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# A symmetric ribbon category with a nontrivial twist

On the representations of the group `ℤˣ` with two elements the action of `-1` is a monoidal
automorphism of the identity functor.  With the symmetry of the tensor product it is a twist, and
on finite-dimensional representations a ribbon structure, because it is its own inverse.

* `TensorCat.signRepTwist V`: the action of `-1` on the objects of `V` with an action of `ℤˣ`;
* `TensorCat.isRibbon_signRepTwist`, `TensorCat.signRepTwist_ne_refl`: on finite-dimensional
  representations it is a ribbon structure, and not the identity when `2 ≠ 0`;
* `TensorCat.signReps k`: all representations, a locally presentable category, in which the
  finite-dimensional ones are included by a braided functor.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat

/-- In a symmetric category with duals a monoidal automorphism of the identity functor that is its
own inverse is a ribbon structure. -/
theorem isRibbon_of_symmetric {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X Y : C, θ.hom.app (X ⊗ Y) = (θ.hom.app X ⊗ₘ θ.hom.app Y))
    (h₁ : θ.hom.app (𝟙_ C) = 𝟙 _) (h₂ : ∀ X, θ.hom.app X ≫ θ.hom.app X = 𝟙 X) : IsRibbon θ := by
  refine ⟨fun X Y => by rw [SymmetricCategory.symmetry_assoc, hθ], fun X => ?_⟩
  let t (Y : C) : Y ⟶ Y := θ.hom.app Y
  change rightAdjointMate (t X) = t (Xᘁ)
  have h : (t (Xᘁ) ⊗ₘ t X) ≫ ε_ X (Xᘁ) = ε_ X (Xᘁ) :=
    (congrArg (· ≫ ε_ X (Xᘁ)) (hθ (Xᘁ) X).symm).trans ((θ.hom.naturality (ε_ X (Xᘁ))).symm.trans
      ((congrArg (ε_ X (Xᘁ) ≫ ·) h₁).trans (Category.comp_id _)))
  have key : (Xᘁ : C) ◁ t X ≫ ε_ X (Xᘁ) = t (Xᘁ) ▷ X ≫ ε_ X (Xᘁ) := by
    conv_lhs => rw [← h]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, h₂, tensorHom_id]
  have := congrArg (tensorRightHomEquiv (Xᘁ : C) X (Xᘁ : C) (𝟙_ C)) key
  rw [tensorRightHomEquiv_whiskerLeft_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at this
  exact (cancel_mono _).1 this

variable (V : Type u) [Category.{v} V]

/-- The action of `-1` on an object with an action of `ℤˣ`. -/
def signAct (X : Action V ℤˣ) : X ≅ X :=
  have h : X.ρ (-1) ≫ X.ρ (-1) = 𝟙 X.V := (map_mul X.ρ (-1) (-1)).symm.trans (map_one X.ρ)
  Action.mkIso ⟨X.ρ (-1), X.ρ (-1), h, h⟩ fun _ =>
    (map_mul X.ρ _ _).symm.trans ((congrArg X.ρ (mul_comm _ _)).trans (map_mul X.ρ _ _))

/-- The action of `-1`, as an automorphism of the identity functor. -/
def signRepTwist : 𝟭 (Action V ℤˣ) ≅ 𝟭 (Action V ℤˣ) :=
  NatIso.ofComponents (signAct V) fun f => Action.hom_ext _ _ (f.comm _).symm

variable (k : Type) [Field k]

/-- On the finite-dimensional representations the action of `-1` is a ribbon structure. -/
theorem isRibbon_signRepTwist : IsRibbon (signRepTwist (FGModuleCat.{0} k)) :=
  isRibbon_of_symmetric (fun _ _ => Action.hom_ext _ _ rfl) (Action.hom_ext _ _ rfl) fun X =>
    (signAct _ X).hom_inv_id

/-- On the line on which `-1` acts by the sign the twist is not the identity. -/
theorem signRepTwist_ne_refl (h : (2 : k) ≠ 0) : signRepTwist (FGModuleCat.{0} k) ≠ Iso.refl _ := by
  intro e
  have h₁ : intUnitsSign k (-1) * 1 = 1 :=
    congrArg (fun θ => (θ.hom.app (characterLine (intUnitsSign k))).hom.hom.hom (1 : k)) e
  rw [intUnitsSign_neg_one, mul_one] at h₁
  exact h (by rw [← one_add_one_eq_two]; nth_rw 1 [← h₁]; exact neg_add_cancel 1)

/-- The representations of `ℤˣ` on vector spaces, as a locally presentable linear category. -/
abbrev signReps : Pr.{0, 0, 1} k where
  carrier := Action (ModuleCat.{0} k) ℤˣ
  isLocallyPresentable := by
    have := PrTensor.isLocallyPresentable_moduleCat.{0} k
    have : IsLocallyPresentable.{0} (((SingleObj ℤˣ)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{0} k) := inferInstance
    exact ((opOpEquivalence (SingleObj ℤˣ)).congrLeft.trans
      (Action.functorCategoryEquivalence (ModuleCat.{0} k) ℤˣ).symm).isLocallyPresentable

/-- The inclusion of the finite-dimensional representations is braided. -/
@[implicit_reducible] def braidedFDInclusion : (CoendAlgebraLemmas.fdInclusion k ℤˣ).Braided where
  braided X Y := Action.hom_ext _ _ ((ModuleCat.isFG k).ι.map_braiding X.V Y.V)

end TensorCat
