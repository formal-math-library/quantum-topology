import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.TensorCat.RibbonSpherical

/-!
# The Drinfeld morphism of a tensor product and the traces of the pivotal structure of a twist

Let `u` be the Drinfeld morphism of a braided monoidal category with duals.

* `TensorCat.monodromy_comp_drinfeldMorphism_tensor`: `u_X ⊗ u_Y = u_{X ⊗ Y} ∘ c_{Y,X} ∘ c_{X,Y}`,
  through the canonical comparison of double duals (EGNO Proposition 8.9.3).
* `TensorCat.isTwist_iff_exists_pivotalCategory`: an automorphism `θ` of the identity functor
  is a twist exactly when the isomorphisms `u_X ∘ θ_X` are those of a pivotal structure
  (EGNO (8.35)).
* `TensorCat.rightTrace_twistPivotal`, `TensorCat.leftTrace_twistPivotal`: for the pivotal
  structure of a twist `θ`, the right trace of `f` is `TensorCat.ribbonTrace θ f` and the left
  trace is `TensorCat.ribbonTrace θ` of the dual morphism.
* `TensorCat.isSpherical_twistPivotal`: the pivotal structure of a ribbon structure is
  spherical; `TensorCat.IsRibbon.ribbonTrace_eq_leftTrace_twistPivotal` is the same statement
  read as a second formula for the trace.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The Drinfeld morphism of a tensor product: `u_X ⊗ u_Y = u_{X ⊗ Y} ∘ c_{Y,X} ∘ c_{X,Y}`,
through the canonical comparison `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` of double duals. -/
theorem monodromy_comp_drinfeldMorphism_tensor (X Y : C) :
    ((β_ X Y).hom ≫ (β_ Y X).hom ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
      drinfeldMorphism X ⊗ₘ drinfeldMorphism Y := by
  let θ : 𝟭 C ≅ 𝟭 C := Iso.refl _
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
  have key : (tXY.hom ≫ drinfeldMorphism (X ⊗ Y)) ≫ doubleDualTensorHom X Y =
      (θ.hom.app X ≫ drinfeldMorphism X) ⊗ₘ (θ.hom.app Y ≫ drinfeldMorphism Y) := by
    rw [comp_drinfeldMorphism_eq_rightDualIso_hom (X ⊗ Y) tXY, twist_comp_drinfeldMorphism,
      twist_comp_drinfeldMorphism]
    exact PivotalCategoryB.isoOfLeftDualPairing_tensor_of_evaluation
      (Pivotal.twistedSwap (X ⊗ Y) ((X ⊗ Y)ᘁ : C) tXY) (twistedPairing θ X) (twistedPairing θ Y)
      ht
  rw [htXY] at key
  simpa [θ, Pivotal.monodromy] using key

/-- An automorphism `θ` of the identity functor is a twist exactly when the isomorphisms
`u_X ∘ θ_X`, with `u` the Drinfeld morphism, are the pivotal isomorphisms of a pivotal
structure. -/
theorem isTwist_iff_exists_pivotalCategory (θ : 𝟭 C ≅ 𝟭 C) :
    IsTwist θ ↔ ∃ P : PivotalCategoryB C, ∀ X : C,
      (@PivotalCategoryB.pivotalIso C _ _ _ P X).hom = θ.hom.app X ≫ drinfeldMorphism X := by
  constructor
  · intro h
    exact ⟨twistPivotal θ h, fun X => rfl⟩
  · rintro ⟨P, hP⟩
    refine isTwist_of_comp_drinfeldMorphism_tensor θ fun X Y => ?_
    rw [← hP, ← hP, ← hP]
    exact P.pivotalIso_tensor X Y

/-- The right trace of the pivotal structure of a twist `θ` is the trace with respect to
`θ`. -/
theorem rightTrace_twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) {X : C} (f : X ⟶ X) :
    @PivotalCategoryB.rightTrace C _ _ _ (twistPivotal θ h) X f = ribbonTrace θ f :=
  rfl

/-- The left trace of the pivotal structure of a twist `θ` is the trace with respect to `θ`
of the dual morphism. -/
theorem leftTrace_twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) {X : C} (f : X ⟶ X) :
    @PivotalCategoryB.leftTrace C _ _ _ (twistPivotal θ h) X f = ribbonTrace θ (fᘁ) := by
  have key : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (Xᘁ : C) ◁ (@PivotalCategoryB.pivotalIso C _ _ _ (twistPivotal θ h) X).inv =
      @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (twistedPairing θ X) :=
    coevaluation_comp_whiskerLeft_inv_of_hom_eq θ _ rfl
  have h₁ : @PivotalCategoryB.leftTrace C _ _ _ (twistPivotal θ h) X f =
      @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (twistedPairing θ X) f := by
    change η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
      (Xᘁ : C) ◁ ((@PivotalCategoryB.pivotalIso C _ _ _ (twistPivotal θ h) X).inv ≫ f) ≫
        ε_ X (Xᘁ : C) = _
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc, key,
      Category.assoc]
    rfl
  rw [h₁, h.ribbonTrace_eq_rightTrace_dual X (Xᘁ : C) (fᘁ)]
  exact (@Pivotal.rightTrace_rightMate C _ _ X (Xᘁ : C) _ (twistedPairing θ X) f).symm

/-- The pivotal structure of a ribbon structure is spherical. -/
theorem isSpherical_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    @IsSpherical C _ _ _ (twistPivotal θ h.1) :=
  @IsSpherical.mk C _ _ _ (twistPivotal θ h.1) fun {X} f =>
    (leftTrace_twistPivotal θ h.1 f).trans (ribbonTrace_rightMate h X (Xᘁ : C) f)

/-- For a ribbon structure `θ`, the trace with respect to `θ` is also the left trace of the
pivotal structure `u ∘ θ`: the loop closed on the left through the inverse of `u ∘ θ`. -/
theorem IsRibbon.ribbonTrace_eq_leftTrace_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {X : C}
    (f : X ⟶ X) :
    ribbonTrace θ f = @PivotalCategoryB.leftTrace C _ _ _ (twistPivotal θ h.1) X f :=
  ((leftTrace_twistPivotal θ h.1 f).trans (ribbonTrace_rightMate h X (Xᘁ : C) f)).symm

end TensorCat
