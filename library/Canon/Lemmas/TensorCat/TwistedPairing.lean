import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# The left duality of a twist and the Drinfeld morphism

An automorphism `θ` of the identity functor of a braided monoidal category with right duals
makes every right dual `Xᘁ` a left dual of `X` through the pairing
`TensorCat.twistedPairing θ X`. The comparison of the two right duals `X` and `Xᘁᘁ` of `Xᘁ` is
then `θ_X` followed by the Drinfeld morphism. Morphisms slide through the twisted evaluations
as their mates, and for a twist the twisted pairing of a tensor product is the tensor product
of the twisted pairings: these are the hypotheses under which the isomorphisms `X ≅ Xᘁᘁ` form
a pivotal structure.

Conversely, the Drinfeld morphism `u_X : X ⟶ Xᘁᘁ` is not monoidal: `u_X ⊗ u_Y` and
`u_{X ⊗ Y}` differ by the double braiding. Hence an automorphism `θ` of the identity functor
is a twist exactly when `u ∘ θ` is compatible with the tensor product:
`TensorCat.isTwist_iff_comp_drinfeldMorphism_tensor`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Precomposing the Drinfeld morphism with an automorphism `t` of `X` gives the comparison of
the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is made a right dual of `Xᘁ` by the
braiding and `t`. -/
theorem comp_drinfeldMorphism_eq_rightDualIso_hom (X : C) (t : X ≅ X) :
    t.hom ≫ drinfeldMorphism X =
      (rightDualIso (Pivotal.twistedSwap X (Xᘁ : C) t) HasRightDual.exact).hom := by
  have h : @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (Pivotal.twistedSwap X (Xᘁ : C) t) =
      t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := rfl
  dsimp only [drinfeldMorphism, rightDualIso, rightAdjointMate]
  rw [h]
  simp only [comp_whiskerRight, Category.assoc, id_whiskerRight, whiskerLeft_id,
    Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ (t.hom ▷ 𝟙_ C ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫
          (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
          t.hom ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C)ᘁ : C))) ⊗≫
          (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- The inverse of the comparison of the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is
made a right dual of `Xᘁ` by the braiding: the coevaluation of `X` followed by the inverse
braiding, on the right of `Xᘁᘁ`, and the evaluation of `Xᘁ` on the first two factors. -/
theorem isoOfLeftDualPairing_exactPairing_swap_inv (X : C) :
    (PivotalCategoryB.isoOfLeftDualPairing (exactPairing_swap X (Xᘁ : C))).inv =
      (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
        (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom := by
  change (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
    ((Xᘁ : C)ᘁ : C) ◁ (𝟙 (Xᘁ : C) ▷ X) ≫ (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫
    ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom = _
  simp

/-- The composite `u_X ∘ θ_X` of an automorphism of the identity functor and the Drinfeld
morphism is the comparison of the two right duals `X` and `Xᘁᘁ` of `Xᘁ`, where `X` is made a
right dual of `Xᘁ` by the pairing twisted by `θ`. -/
theorem twist_comp_drinfeldMorphism (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    θ.hom.app X ≫ drinfeldMorphism X =
      (PivotalCategoryB.isoOfLeftDualPairing (twistedPairing θ X)).hom :=
  comp_drinfeldMorphism_eq_rightDualIso_hom X (θ.app X)

/-- The Drinfeld morphism followed by the composite `Xᘁᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⊗ X ⟶ X` of the
coevaluation of `X`, the inverse braiding and the evaluation of `Xᘁ` is the identity of `X`. -/
theorem drinfeldMorphism_hom_inv_id (X : C) :
    drinfeldMorphism X ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫
        ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
          (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom =
      𝟙 X := by
  rw [← isoOfLeftDualPairing_exactPairing_swap_inv, drinfeldMorphism_eq_isoOfLeftDualPairing_hom,
    Iso.hom_inv_id]

/-- The composite `Xᘁᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⊗ X ⟶ X` of the coevaluation of `X`, the inverse braiding
and the evaluation of `Xᘁ`, followed by the Drinfeld morphism, is the identity of `Xᘁᘁ`. -/
theorem drinfeldMorphism_inv_hom_id (X : C) :
    ((ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
        (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom) ≫
      drinfeldMorphism X = 𝟙 ((Xᘁ : C)ᘁ : C) := by
  rw [← isoOfLeftDualPairing_exactPairing_swap_inv, drinfeldMorphism_eq_isoOfLeftDualPairing_hom,
    Iso.inv_hom_id]

/-- For an isomorphism `ψ : X ≅ Xᘁᘁ` with `ψ = u_X ∘ θ_X`, the coevaluation of `Xᘁ` followed
by the inverse of `ψ` is the coevaluation `𝟙 ⟶ Xᘁ ⊗ X` of the pairing twisted by `θ`. -/
theorem coevaluation_comp_whiskerLeft_inv_of_hom_eq (θ : 𝟭 C ≅ 𝟭 C) {X : C}
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (hψ : ψ.hom = θ.hom.app X ≫ drinfeldMorphism X) :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv =
      @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (twistedPairing θ X) := by
  have h : ψ = PivotalCategoryB.isoOfLeftDualPairing (twistedPairing θ X) :=
    Iso.ext (hψ.trans (twist_comp_drinfeldMorphism θ X))
  rw [h]
  exact PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv (twistedPairing θ X)
    HasRightDual.exact

/-- Morphisms slide through the twisted evaluations as their right mates. -/
theorem whiskerRight_comp_twistedPairing_evaluation (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (twistedPairing θ Y) =
      X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (twistedPairing θ X) := by
  have h : Pivotal.rightMate X (Xᘁ : C) Y (Yᘁ : C) f =
      @Pivotal.leftMate C _ _ X (Xᘁ : C) Y (Yᘁ : C) (twistedPairing θ X) (twistedPairing θ Y) f :=
    matesAgree_twistedPairing θ f
  rw [← @Pivotal.leftMate_evaluation C _ _ X (Xᘁ : C) Y (Yᘁ : C) (twistedPairing θ X)
    (twistedPairing θ Y) f, ← h]
  rfl

/-- For a twist, the twisted pairing of a tensor product is the tensor product of the
twisted pairings, under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem twistedPairing_tensor_evaluation {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (twistedPairing θ (X ⊗ Y)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) := by
  have h : Pivotal.rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (𝟙 (X ⊗ Y)) =
      @Pivotal.leftMate C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
        (twistedPairing θ (X ⊗ Y))
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) (𝟙 (X ⊗ Y)) :=
    matesAgree_twistedPairing_tensor hθ X Y
  have h' := @Pivotal.leftMate_evaluation C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
    ((Yᘁ : C) ⊗ (Xᘁ : C)) (twistedPairing θ (X ⊗ Y))
    (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) (𝟙 (X ⊗ Y))
  rw [id_whiskerRight, Category.id_comp] at h'
  rw [← h', ← h]
  rfl

/-- The composite `u ∘ θ` of a twist and the Drinfeld morphism is natural. -/
theorem twist_comp_drinfeldMorphism_naturality (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    f ≫ θ.hom.app Y ≫ drinfeldMorphism Y =
      (θ.hom.app X ≫ drinfeldMorphism X) ≫ rightAdjointMate (rightAdjointMate f) := by
  rw [twist_comp_drinfeldMorphism, twist_comp_drinfeldMorphism]
  exact PivotalCategoryB.isoOfLeftDualPairing_naturality (twistedPairing θ)
    (whiskerRight_comp_twistedPairing_evaluation θ) f

/-- For a twist `θ`, the composite `u ∘ θ` with the Drinfeld morphism is compatible with the
tensor product, through the canonical comparison of double duals. -/
theorem twist_comp_drinfeldMorphism_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    (θ.hom.app (X ⊗ Y) ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
      (θ.hom.app X ≫ drinfeldMorphism X) ⊗ₘ (θ.hom.app Y ≫ drinfeldMorphism Y) := by
  rw [twist_comp_drinfeldMorphism, twist_comp_drinfeldMorphism, twist_comp_drinfeldMorphism]
  exact PivotalCategoryB.isoOfLeftDualPairing_tensor (twistedPairing θ)
    (twistedPairing_tensor_evaluation hθ) X Y

end TensorCat

namespace CategoryTheory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Compatibility with the tensor product of the isomorphisms `X ≅ Xᘁᘁ` of three left-duality
pairings, of `X ⊗ Y`, of `X` and of `Y`: when the pairing of `X ⊗ Y` is the tensor product of
the pairings of `Y` and `X` under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the
isomorphism of `X ⊗ Y` is the tensor product of the isomorphisms of `X` and `Y`, through the
canonical comparison of double duals. -/
theorem isoOfLeftDualPairing_tensor_of_evaluation {X Y : C}
    (pXY : ExactPairing ((X ⊗ Y)ᘁ : C) (X ⊗ Y)) (pX : ExactPairing (Xᘁ : C) X)
    (pY : ExactPairing (Yᘁ : C) Y)
    (ht : (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
          @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) pXY =
        @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X pY pX)) :
    (isoOfLeftDualPairing pXY).hom ≫ doubleDualTensorHom X Y =
      (isoOfLeftDualPairing pX).hom ⊗ₘ (isoOfLeftDualPairing pY).hom := by
  apply eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : C) ⊗ (Xᘁ : C))
    (B' := ((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C))
  have hL : ((isoOfLeftDualPairing pXY).hom ≫ doubleDualTensorHom X Y) ▷
        ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X pY pX) := by
    rw [← ht]
    dsimp only [doubleDualTensorHom, rightDualTensorIso]
    simp only [comp_whiskerRight, Category.assoc]
    rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
      ← Category.assoc, ← whisker_exchange, Category.assoc, isoOfLeftDualPairing_hom_evaluation]
  rw [hL]
  symm
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing pY).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((isoOfLeftDualPairing pX).hom ▷ ((((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
            ((Xᘁ : C)ᘁ : C) ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [ExactPairing.tensor_evaluation, tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing pY).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
            (isoOfLeftDualPairing pX).hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ (((isoOfLeftDualPairing pY).hom ▷ (Yᘁ : C) ≫
            ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((isoOfLeftDualPairing pX).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
      monoidal
    _ = _ := by
      rw [isoOfLeftDualPairing_hom_evaluation, isoOfLeftDualPairing_hom_evaluation]
      rfl

end PivotalCategoryB

/-- The canonical comparison `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` of double duals is an isomorphism. -/
instance isIso_doubleDualTensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X Y : C) : IsIso (doubleDualTensorHom X Y) := by
  have h : IsIso (rightAdjointMate (rightDualTensorIso X Y).inv) :=
    ⟨rightAdjointMate (rightDualTensorIso X Y).hom, by
      rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id], by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩
  unfold doubleDualTensorHom
  infer_instance

end CategoryTheory

namespace TensorCat

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- An automorphism `θ` of the identity functor is a twist as soon as the composite `u ∘ θ`
with the Drinfeld morphism is compatible with the tensor product, through the canonical
comparison of double duals. -/
theorem isTwist_of_comp_drinfeldMorphism_tensor (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X Y : C,
      (θ.hom.app (X ⊗ Y) ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
        (θ.hom.app X ≫ drinfeldMorphism X) ⊗ₘ (θ.hom.app Y ≫ drinfeldMorphism Y)) :
    IsTwist θ := by
  intro X Y
  let tXY : X ⊗ Y ≅ X ⊗ Y := (β_ X Y ≪≫ β_ Y X) ≪≫ (θ.app X ⊗ᵢ θ.app Y)
  have htXY : tXY.hom = Pivotal.monodromy X Y ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := by
    simp [tXY, Pivotal.monodromy]
  have ht : (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
          (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
          (twistedPairing θ X)) := by
    have h : Pivotal.rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
          (𝟙 (X ⊗ Y)) =
        @Pivotal.leftMate C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
          (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
            (twistedPairing θ X)) (𝟙 (X ⊗ Y)) :=
      Pivotal.matesAgree_twistedSwap_tensor X (Xᘁ : C) Y (Yᘁ : C) ((X ⊗ Y)ᘁ : C) (θ.app X)
        (θ.app Y) tXY htXY
    have h' := @Pivotal.leftMate_evaluation C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
      ((Yᘁ : C) ⊗ (Xᘁ : C)) (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY)
      (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (twistedPairing θ Y)
        (twistedPairing θ X)) (𝟙 (X ⊗ Y))
    rw [id_whiskerRight, Category.id_comp] at h'
    rw [← h', ← h]
    rfl
  have key : tXY.hom ≫ drinfeldMorphism (X ⊗ Y) =
      θ.hom.app (X ⊗ Y) ≫ drinfeldMorphism (X ⊗ Y) := by
    rw [← cancel_mono (doubleDualTensorHom X Y), hθ X Y,
      comp_drinfeldMorphism_eq_rightDualIso_hom (X ⊗ Y) tXY, twist_comp_drinfeldMorphism,
      twist_comp_drinfeldMorphism]
    exact PivotalCategoryB.isoOfLeftDualPairing_tensor_of_evaluation
      (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY) (twistedPairing θ X) (twistedPairing θ Y)
      ht
  rw [← (cancel_mono (drinfeldMorphism (X ⊗ Y))).1 key, htXY]
  simp [Pivotal.monodromy]

/-- An automorphism `θ` of the identity functor is a twist exactly when the composite `u ∘ θ`
with the Drinfeld morphism is compatible with the tensor product, through the canonical
comparison of double duals. -/
theorem isTwist_iff_comp_drinfeldMorphism_tensor (θ : 𝟭 C ≅ 𝟭 C) :
    IsTwist θ ↔ ∀ X Y : C,
      (θ.hom.app (X ⊗ Y) ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
        (θ.hom.app X ≫ drinfeldMorphism X) ⊗ₘ (θ.hom.app Y ≫ drinfeldMorphism Y) :=
  ⟨fun h X Y => twist_comp_drinfeldMorphism_tensor h X Y,
    isTwist_of_comp_drinfeldMorphism_tensor θ⟩

end Twist

end TensorCat
