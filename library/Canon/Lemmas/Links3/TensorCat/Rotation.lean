/-
Properties of the rotation of the morphisms from the unit object of a pivotal category.
-/
import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.Pivotal.Turn
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The rotation of morphisms from the unit object

The rotation carries the first tensor factor of a morphism `𝟙 ⟶ V ⊗ W` to the last place.  It is
natural in both factors, it exchanges the factors of a tensor product of two morphisms, and after a
second rotation the morphism is back.

## Main results

* `Published3.Links.Rotation.rotate_comp_tensorHom`: naturality.
* `Published3.Links.Rotation.rotate_tensorPoint`: the rotation of a tensor product.
* `Published3.Links.Rotation.rotate_rotate`: the rotation is an involution.
* `Published3.Links.Rotation.rotation_three`: the rotation of a triple tensor product.
-/

universe w v u

namespace Published3.Links.Rotation

open CategoryTheory MonoidalCategory FrobeniusSchur PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The rotation is the turn through the two-sided dual. -/
theorem rotate_eq_turn {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    rotate f = @Pivotal.turn C _ _ V (Vᘁ : C) _ (leftDualPairing V) W f := by
  rw [rotate, Pivotal.turn, leftDualPairing_coevaluation, Category.assoc]
  rfl

/-- The rotation is natural in both factors. -/
theorem rotate_comp_tensorHom {V Y W W' : C} (f : 𝟙_ C ⟶ V ⊗ W) (g : V ⟶ Y) (h : W ⟶ W') :
    rotate (f ≫ (g ⊗ₘ h)) = rotate f ≫ (h ⊗ₘ g) := by
  have h1 : rotate ((f ≫ V ◁ h) ≫ g ▷ W') = rotate (f ≫ V ◁ h) ≫ W' ◁ g := by
    rw [rotate_eq_turn, rotate_eq_turn]
    exact @Pivotal.turn_comp_whiskerRight C _ _ V (Vᘁ : C) Y (Yᘁ : C) _ (leftDualPairing V) _
      (leftDualPairing Y) W' _ g (matesAgree g)
  have h2 : rotate (f ≫ V ◁ h) = rotate f ≫ h ▷ V := by
    rw [rotate_eq_turn, rotate_eq_turn]
    exact @Pivotal.turn_comp_whiskerLeft C _ _ V (Vᘁ : C) _ (leftDualPairing V) W W' f h
  rw [tensorHom_def', ← Category.assoc, h1, h2, Category.assoc, ← tensorHom_def]

/-- The rotation of the coevaluation `𝟙 ⟶ V ⊗ Vᘁ`. -/
theorem rotate_coevaluation (V : C) : rotate (η_ V (Vᘁ : C)) =
    η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (pivotalIso V).inv := by
  have h : (ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ η_ V (Vᘁ : C) ≫ (α_ (Vᘁ : C) V (Vᘁ : C)).inv ≫
      ε_ V (Vᘁ : C) ▷ (Vᘁ : C) ≫ (λ_ (Vᘁ : C)).hom = 𝟙 _ := by
    simp
  rw [rotate, h, id_whiskerRight, Category.comp_id]

/-- A second rotation gives the coevaluation back. -/
theorem rotate_rotate_coevaluation (V : C) : rotate (rotate (η_ V (Vᘁ : C))) = η_ V (Vᘁ : C) := by
  have h1 : rotate (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (𝟙 (Vᘁ : C) ⊗ₘ (pivotalIso V).inv)) =
      rotate (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫ ((pivotalIso V).inv ⊗ₘ 𝟙 (Vᘁ : C)) :=
    rotate_comp_tensorHom _ _ _
  rw [id_tensorHom, tensorHom_id, rotate_coevaluation (Vᘁ : C)] at h1
  rw [rotate_coevaluation, h1]
  rw [← (Iso.hom_comp_eq_id _).1 (pivotalIso_rightDual_hom_comp V),
    coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.comp_id]

/-- The rotation is an involution. -/
theorem rotate_rotate {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) : rotate (rotate f) = f := by
  obtain ⟨g, rfl⟩ : ∃ g : (Vᘁ : C) ⟶ W, f = η_ V (Vᘁ : C) ≫ (𝟙 V ⊗ₘ g) := by
    refine ⟨Pivotal.bendLeft V (Vᘁ : C) f, ?_⟩
    rw [id_tensorHom, Pivotal.coevaluation_comp_whiskerLeft_bendLeft]
  rw [rotate_comp_tensorHom, rotate_comp_tensorHom, rotate_rotate_coevaluation]

/-- The rotation of `𝟙 ⟶ 𝟙 ⊗ 𝟙`. -/
theorem rotate_leftUnitor_inv : rotate (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by
  have h : rotate (λ_ (𝟙_ C)).inv = dim (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv := by
    dsimp only [rotate, dim, leftTrace]
    monoidal
  rw [h, dim_unit, Category.id_comp]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The tensor product of two morphisms from the unit object, as a morphism from the unit object. -/
def tensorPoint {V W : C} (a : 𝟙_ C ⟶ V) (b : 𝟙_ C ⟶ W) : 𝟙_ C ⟶ V ⊗ W :=
  (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)

/-- The rotation exchanges the factors of a tensor product. -/
theorem rotate_tensorPoint {V W : C} (a : 𝟙_ C ⟶ V) (b : 𝟙_ C ⟶ W) :
    rotate (tensorPoint a b) = tensorPoint b a := by
  rw [tensorPoint, rotate_comp_tensorHom, rotate_leftUnitor_inv, tensorPoint]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The associator carries the last factor of a triple tensor product inwards. -/
theorem tensorPoint_comp_associator {X W : C} (a b : 𝟙_ C ⟶ X) (f : 𝟙_ C ⟶ W) :
    tensorPoint (tensorPoint b f) a ≫ (α_ X W X).hom = tensorPoint b (tensorPoint f a) := by
  have h : ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ f)) ⊗ₘ a = (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ ((b ⊗ₘ f) ⊗ₘ a) := by
    rw [whiskerRight_comp_tensorHom]
  have h' : b ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ a)) = 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ (f ⊗ₘ a)) := by
    rw [whiskerLeft_comp_tensorHom]
  rw [tensorPoint, tensorPoint, tensorPoint, tensorPoint, h, h', Category.assoc, Category.assoc,
    associator_naturality]
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A tensor product followed by a morphism on the second factor. -/
theorem tensorPoint_comp_whiskerLeft {V W W' : C} (a : 𝟙_ C ⟶ V) (b : 𝟙_ C ⟶ W) (h : W ⟶ W') :
    tensorPoint a b ≫ V ◁ h = tensorPoint a (b ≫ h) := by
  rw [tensorPoint, tensorPoint, Category.assoc, tensorHom_comp_whiskerLeft]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A tensor product followed by a tensor product of morphisms. -/
theorem tensorPoint_comp_tensorHom {V W V' W' : C} (a : 𝟙_ C ⟶ V) (b : 𝟙_ C ⟶ W) (g : V ⟶ V')
    (h : W ⟶ W') : tensorPoint a b ≫ (g ⊗ₘ h) = tensorPoint (a ≫ g) (b ≫ h) := by
  rw [tensorPoint, tensorPoint, Category.assoc, tensorHom_comp_tensorHom]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The tensor product with the identity of the unit object. -/
theorem tensorPoint_id_left {W : C} (b : 𝟙_ C ⟶ W) :
    tensorPoint (𝟙 (𝟙_ C)) b = b ≫ (λ_ W).inv := by
  rw [tensorPoint, id_tensorHom, leftUnitor_inv_naturality]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The unit morphism carried from the first place to the second. -/
theorem tensorPoint_id_comp {X : C} (a : 𝟙_ C ⟶ X) :
    tensorPoint (𝟙 (𝟙_ C)) a ≫ (λ_ X).hom ≫ (ρ_ X).inv = tensorPoint a (𝟙 (𝟙_ C)) := by
  have h : (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
    rw [unitors_equal, Iso.inv_hom_id]
  simp [tensorPoint, unitors_inv_equal, reassoc_of% h]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The rotation of a triple tensor product. -/
theorem rotation_three {X : C} (a b c : 𝟙_ C ⟶ X) :
    rotation k X 3 (tensorPoint a (tensorPoint b (tensorPoint c (𝟙 (𝟙_ C))))) =
      tensorPoint b (tensorPoint c (tensorPoint a (𝟙 (𝟙_ C)))) := by
  have h : rotate (tensorPoint a (tensorPoint b (tensorPoint c (𝟙 (𝟙_ C))))) ≫
      (α_ X (X ⊗ 𝟙_ C) X).hom ≫ X ◁ ((α_ X (𝟙_ C) X).hom ≫ X ◁ ((λ_ X).hom ≫ (ρ_ X).inv)) =
      tensorPoint b (tensorPoint c (tensorPoint a (𝟙 (𝟙_ C)))) := by
    rw [rotate_tensorPoint, ← Category.assoc, tensorPoint_comp_associator,
      tensorPoint_comp_whiskerLeft, ← Category.assoc, tensorPoint_comp_associator,
      tensorPoint_comp_whiskerLeft, tensorPoint_id_comp]
  exact h

end Published3.Links.Rotation
