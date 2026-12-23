/-
Rotation of a morphism `𝟙 ⟶ W ⊗ V` of a pivotal category to a morphism `𝟙 ⟶ V ⊗ W`.
-/
import Canon.Lemmas.TensorCat.ExactPairing
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Carrying the last tensor factor to the front

In a pivotal category a morphism `φ : 𝟙 ⟶ W ⊗ V` gives a morphism `𝟙 ⟶ V ⊗ W`, the rotation
`TensorCat.rotateLast W V φ`: the composite

`𝟙 ⟶ V ⊗ Vᘁ ⟶ V ⊗ ((W ⊗ V) ⊗ Vᘁ) ⟶ V ⊗ W`

of the coevaluation of `V`, the morphism `φ` between the two new strands, and the evaluation
`V ⊗ Vᘁ ⟶ 𝟙` of the pivotal structure.

Every `φ : 𝟙 ⟶ W ⊗ V` is `η_ W Wᘁ ≫ W ◁ g` for a morphism `g : Wᘁ ⟶ V`
(`ExactPairing.exists_coevaluation_comp_whiskerLeft_eq`), and the rotation sends it to
`η_ V Vᘁ ≫ V ◁ (gᘁ ≫ a⁻¹)`, with `a : W ≅ Wᘁᘁ` the pivotal isomorphism
(`rotateLast_coevaluation_comp`): in terms of `g`, the rotation is the passage to the dual
morphism. Since the pivotal isomorphism of `Wᘁ` is the dual of the inverse of that of `W`
(`pivotalIso_rightDual_hom_eq`), rotating twice gives `φ` back (`rotateLast_rotateLast`), and
the rotation is a bijection.

Further results:

* `rotateLast_naturality_left`, `rotateLast_naturality_right`: the rotation is natural in `W`
  and in `V`;
* `rotateLast_unit`: for `W = 𝟙` it is the identity, up to the unit isomorphisms;
* `rotateLast_coevaluation`, `rotateLast_coevaluation_comp_evaluation`: the rotation of the
  coevaluation of `V` is the coevaluation of the pairing that makes `Vᘁ` a left dual of `V`,
  and closing it with the evaluation of `V` gives the dimension of `V`;
* `rotateLast_tensor`, `rotateLast_rotateLast_rotateLast`: rotating a tensor product `U ⊗ V` to
  the front is rotating `V` and then `U`, so that rotating the three factors of
  `V₁ ⊗ (V₂ ⊗ V₃)` one after the other gives the morphism back;
* `rotateLast_single`, `rotateLast_pair`, `rotateLast_triple`: the rotation for products of one,
  two and three objects that are bracketed to the right and end with the unit object, the form
  in which the cyclic isomorphism `TensorCat.cyclicIso` of the multiplicity spaces uses it.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every morphism `𝟙 ⟶ W ⊗ V` is the coevaluation of `W` followed by a morphism from a right
dual of `W` to `V` on the second factor. -/
theorem ExactPairing.exists_coevaluation_comp_whiskerLeft_eq {W W' V : C} [ExactPairing W W']
    (φ : 𝟙_ C ⟶ W ⊗ V) : ∃ g : W' ⟶ V, η_ W W' ≫ W ◁ g = φ := by
  refine ⟨(ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ C) W W' V).symm φ, ?_⟩
  apply (tensorLeftHomEquiv (𝟙_ C) W W' V).symm.injective
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
  simp

namespace PivotalCategoryB

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The pivotal isomorphism of a dual object is the dual of the inverse of the pivotal
isomorphism of the object. -/
theorem pivotalIso_rightDual_hom_eq (W : C) :
    (pivotalIso (Wᘁ : C)).hom = ((pivotalIso W).inv)ᘁ := by
  have h2 : ((pivotalIso W).hom)ᘁ ≫ ((pivotalIso W).inv)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  calc (pivotalIso (Wᘁ : C)).hom
      = (pivotalIso (Wᘁ : C)).hom ≫ ((pivotalIso W).hom)ᘁ ≫ ((pivotalIso W).inv)ᘁ := by
        rw [h2, Category.comp_id]
    _ = _ := by rw [← Category.assoc, pivotalIso_rightDual_hom_comp, Category.id_comp]

/-- A morphism `g : Wᘁ ⟶ V` followed by the evaluation `V ⊗ Vᘁ ⟶ 𝟙` of the pivotal structure
is the dual of `g`, followed by the inverse pivotal isomorphism of `W` and the evaluation
`Wᘁ ⊗ W ⟶ 𝟙`. -/
theorem whiskerRight_comp_pivotalEvaluation {W V : C} (g : (Wᘁ : C) ⟶ V) :
    g ▷ (Vᘁ : C) ≫ (pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) =
      (Wᘁ : C) ◁ (gᘁ ≫ (pivotalIso W).inv) ≫ ε_ W (Wᘁ : C) := by
  rw [← comp_whiskerRight_assoc, pivotalIso_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, pivotalIso_rightDual_hom_eq,
    rightAdjointMate_comp_evaluation, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The inner part of the rotation of `η_ W Wᘁ ≫ W ◁ g`: the morphism `Vᘁ ⟶ W` obtained from
`g : Wᘁ ⟶ V` by the coevaluation of `W` and the evaluation of the pivotal structure at `V` is
the dual of `g` followed by the inverse pivotal isomorphism of `W`. -/
theorem coevaluation_comp_whiskerLeft_rotation_aux {W V : C} (g : (Wᘁ : C) ⟶ V) :
    (λ_ (Vᘁ : C)).inv ≫ (η_ W (Wᘁ : C) ≫ W ◁ g) ▷ (Vᘁ : C) ≫ (α_ W V (Vᘁ : C)).hom ≫
        W ◁ ((pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫ (ρ_ W).hom =
      gᘁ ≫ (pivotalIso W).inv := by
  calc
    _ = 𝟙 _ ⊗≫ η_ W (Wᘁ : C) ▷ (Vᘁ : C) ⊗≫ W ◁ (g ▷ (Vᘁ : C) ≫
          (pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ W (Wᘁ : C) ▷ (Vᘁ : C) ≫ (W ⊗ (Wᘁ : C)) ◁ (gᘁ ≫ (pivotalIso W).inv)) ⊗≫
          W ◁ ε_ W (Wᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whiskerRight_comp_pivotalEvaluation]; monoidal
    _ = (gᘁ ≫ (pivotalIso W).inv) ⊗≫ (η_ W (Wᘁ : C) ▷ W ⊗≫ W ◁ ε_ W (Wᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The rotation of `η_ W Wᘁ ≫ W ◁ g`, for a morphism `g : Wᘁ ⟶ V`, is
`η_ V Vᘁ ≫ V ◁ (gᘁ ≫ a⁻¹)`, with `a` the pivotal isomorphism of `W`. -/
theorem coevaluation_comp_whiskerLeft_rotation {W V : C} (g : (Wᘁ : C) ⟶ V) :
    η_ V (Vᘁ : C) ≫ V ◁ ((λ_ (Vᘁ : C)).inv ≫ (η_ W (Wᘁ : C) ≫ W ◁ g) ▷ (Vᘁ : C) ≫
        (α_ W V (Vᘁ : C)).hom ≫
        W ◁ ((pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫ (ρ_ W).hom) =
      η_ V (Vᘁ : C) ≫ V ◁ (gᘁ ≫ (pivotalIso W).inv) := by
  rw [coevaluation_comp_whiskerLeft_rotation_aux]

/-- Passing twice to the dual morphism and to the inverse pivotal isomorphism gives the
morphism back. -/
theorem rightAdjointMate_comp_pivotalIso_inv_rightAdjointMate {W V : C} (g : (Wᘁ : C) ⟶ V) :
    (gᘁ ≫ (pivotalIso W).inv)ᘁ ≫ (pivotalIso V).inv = g := by
  rw [comp_rightAdjointMate, ← pivotalIso_rightDual_hom_eq, Category.assoc,
    ← Category.assoc, ← pivotalIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- The coevaluation of a tensor product, through the canonical isomorphism
`(U ⊗ V)ᘁ ≅ Vᘁ ⊗ Uᘁ`, is the coevaluation of `V` nested in the coevaluation of `U`. -/
theorem coevaluation_tensor_eq (U V : C) :
    η_ (U ⊗ V) ((U ⊗ V)ᘁ : C) =
      (η_ U (Uᘁ : C) ⊗≫ (U ◁ η_ V (Vᘁ : C)) ▷ (Uᘁ : C) ⊗≫ 𝟙 _) ≫
        (U ⊗ V) ◁ (rightDualTensorIso U V).inv := by
  rw [← ExactPairing.tensor_coevaluation]
  exact (coevaluation_comp_whiskerLeft_rightDualIso_inv _ _).symm

/-- The evaluation `(U ⊗ V) ⊗ (U ⊗ V)ᘁ ⟶ 𝟙` of the pivotal structure at a tensor product,
through the canonical isomorphism `(U ⊗ V)ᘁ ≅ Vᘁ ⊗ Uᘁ`, is the evaluation at `V` nested in the
evaluation at `U`. -/
theorem pivotalEvaluation_tensor_eq (U V : C) :
    (U ⊗ V) ◁ (rightDualTensorIso U V).inv ≫ (pivotalIso (U ⊗ V)).hom ▷ ((U ⊗ V)ᘁ : C) ≫
        ε_ ((U ⊗ V)ᘁ : C) (((U ⊗ V)ᘁ : C)ᘁ : C) =
      𝟙 _ ⊗≫ U ◁ (((pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ▷ (Uᘁ : C)) ⊗≫
        ((pivotalIso U).hom ▷ (Uᘁ : C) ≫ ε_ (Uᘁ : C) ((Uᘁ : C)ᘁ : C)) :=
  leftDualPairing_tensor_evaluation U V

end PivotalCategoryB

end CategoryTheory

namespace TensorCat

open PivotalCategoryB

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The rotation of the last tensor factor to the front, in a pivotal category: for
`φ : 𝟙 ⟶ W ⊗ V` the composite `𝟙 ⟶ V ⊗ Vᘁ ⟶ V ⊗ ((W ⊗ V) ⊗ Vᘁ) ⟶ V ⊗ W` of the coevaluation
of `V`, the morphism `φ` between the two new strands, and the evaluation `V ⊗ Vᘁ ⟶ 𝟙` of the
pivotal structure (the pivotal isomorphism `V ≅ Vᘁᘁ` followed by the evaluation of `Vᘁ`) on the
last two strands. -/
def rotateLast (W V : C) (φ : 𝟙_ C ⟶ W ⊗ V) : 𝟙_ C ⟶ V ⊗ W :=
  η_ V (Vᘁ : C) ≫ V ◁ ((λ_ (Vᘁ : C)).inv ≫ φ ▷ (Vᘁ : C) ≫ (α_ W V (Vᘁ : C)).hom ≫
    W ◁ ((pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫ (ρ_ W).hom)

/-- Rotating the last factor to the front twice gives the morphism back. -/
theorem rotateLast_rotateLast (W V : C) (φ : 𝟙_ C ⟶ W ⊗ V) :
    rotateLast V W (rotateLast W V φ) = φ := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Wᘁ : C)) φ
  unfold rotateLast
  rw [coevaluation_comp_whiskerLeft_rotation, coevaluation_comp_whiskerLeft_rotation_aux,
    rightAdjointMate_comp_pivotalIso_inv_rightAdjointMate]

/-- The rotation of `η_ W Wᘁ ≫ W ◁ g`, for a morphism `g : Wᘁ ⟶ V`, is
`η_ V Vᘁ ≫ V ◁ (gᘁ ≫ a⁻¹)`, with `a` the pivotal isomorphism of `W`. -/
theorem rotateLast_coevaluation_comp {W V : C} (g : (Wᘁ : C) ⟶ V) :
    rotateLast W V (η_ W (Wᘁ : C) ≫ W ◁ g) =
      η_ V (Vᘁ : C) ≫ V ◁ (gᘁ ≫ (pivotalIso W).inv) :=
  coevaluation_comp_whiskerLeft_rotation g

/-- The rotation is natural in the first factor. -/
theorem rotateLast_naturality_left {W W' V : C} (f : W ⟶ W') (φ : 𝟙_ C ⟶ W ⊗ V) :
    rotateLast W' V (φ ≫ f ▷ V) = rotateLast W V φ ≫ V ◁ f := by
  unfold rotateLast
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  congr 2
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The rotation is natural in the last factor. -/
theorem rotateLast_naturality_right {W V V' : C} (g : V ⟶ V') (φ : 𝟙_ C ⟶ W ⊗ V) :
    rotateLast W V' (φ ≫ W ◁ g) = rotateLast W V φ ≫ g ▷ W := by
  obtain ⟨h, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Wᘁ : C)) φ
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, rotateLast_coevaluation_comp,
    rotateLast_coevaluation_comp, comp_rightAdjointMate, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc, Category.assoc,
    whisker_exchange]

/-- The rotation along an isomorphism of the first factors. -/
theorem rotateLast_eq_of_iso_left {W W' V : C} (e : W ≅ W') (φ : 𝟙_ C ⟶ W ⊗ V) :
    rotateLast W V φ = rotateLast W' V (φ ≫ e.hom ▷ V) ≫ V ◁ e.inv := by
  rw [rotateLast_naturality_left, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The coevaluation of the pairing that makes the dual of the unit object a left dual of the
unit object is the coevaluation of the unit object, up to the unit isomorphisms. -/
@[reassoc]
theorem coevaluation_rightDual_unit_comp_whiskerLeft_pivotalIso_inv :
    η_ ((𝟙_ C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C) ≫ ((𝟙_ C)ᘁ : C) ◁ (pivotalIso (𝟙_ C)).inv =
      η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (λ_ ((𝟙_ C)ᘁ : C)).hom ≫ (ρ_ ((𝟙_ C)ᘁ : C)).inv := by
  have := ExactPairing.isIso_evaluation_unit_left ((𝟙_ C)ᘁ : C)
  rw [← cancel_mono (ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C))]
  have h1 := dim_unit (C := C)
  dsimp only [dim, leftTrace] at h1
  rw [Category.comp_id] at h1
  have h2 := (ExactPairing.unitRightDualIso ((𝟙_ C)ᘁ : C)).inv_hom_id
  dsimp only [ExactPairing.unitRightDualIso] at h2
  simp only [Category.assoc] at h1 h2 ⊢
  rw [h1, h2]

/-- For the unit object as first factor the rotation is the identity, up to the unit
isomorphisms. -/
theorem rotateLast_unit (V : C) (φ : 𝟙_ C ⟶ 𝟙_ C ⊗ V) :
    rotateLast (𝟙_ C) V φ = φ ≫ (λ_ V).hom ≫ (ρ_ V).inv := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := ((𝟙_ C)ᘁ : C)) φ
  rw [rotateLast_coevaluation_comp, MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange,
    coevaluation_rightDual_unit_comp_whiskerLeft_pivotalIso_inv_assoc]
  simp only [Category.assoc]
  rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality]

/-- The rotation of the coevaluation of `V` is the coevaluation of the pairing that makes `Vᘁ`
a left dual of `V`. -/
theorem rotateLast_coevaluation (V : C) :
    rotateLast V (Vᘁ : C) (η_ V (Vᘁ : C)) =
      η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (pivotalIso V).inv := by
  have h := rotateLast_coevaluation_comp (𝟙 (Vᘁ : C))
  rwa [MonoidalCategory.whiskerLeft_id, Category.comp_id, rightAdjointMate_id,
    Category.id_comp] at h

/-- Closing the rotation of the coevaluation of `V` with the evaluation of `V` gives the
dimension of `V`. -/
theorem rotateLast_coevaluation_comp_evaluation (V : C) :
    rotateLast V (Vᘁ : C) (η_ V (Vᘁ : C)) ≫ ε_ V (Vᘁ : C) = dim V := by
  rw [rotateLast_coevaluation, dim, leftTrace, Category.comp_id, Category.assoc]

/-- Rotating a tensor product `U ⊗ V` to the front is rotating `V` and then `U`. -/
theorem rotateLast_tensor (W U V : C) (φ : 𝟙_ C ⟶ W ⊗ (U ⊗ V)) :
    rotateLast W (U ⊗ V) φ ≫ (α_ U V W).hom =
      rotateLast (V ⊗ W) U
        (rotateLast (W ⊗ U) V (φ ≫ (α_ W U V).inv) ≫ (α_ V W U).inv) := by
  have key : (rightDualTensorIso U V).inv ≫ (λ_ ((U ⊗ V)ᘁ : C)).inv ≫ φ ▷ ((U ⊗ V)ᘁ : C) ≫
      (α_ W (U ⊗ V) ((U ⊗ V)ᘁ : C)).hom ≫
      W ◁ ((pivotalIso (U ⊗ V)).hom ▷ ((U ⊗ V)ᘁ : C) ≫
        ε_ ((U ⊗ V)ᘁ : C) (((U ⊗ V)ᘁ : C)ᘁ : C)) ≫ (ρ_ W).hom =
      (λ_ ((Vᘁ : C) ⊗ (Uᘁ : C))).inv ≫ φ ▷ ((Vᘁ : C) ⊗ (Uᘁ : C)) ≫
      (α_ W (U ⊗ V) ((Vᘁ : C) ⊗ (Uᘁ : C))).hom ≫
      W ◁ (𝟙 _ ⊗≫ U ◁ (((pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ▷
          (Uᘁ : C)) ⊗≫ ((pivotalIso U).hom ▷ (Uᘁ : C) ≫ ε_ (Uᘁ : C) ((Uᘁ : C)ᘁ : C))) ≫
      (ρ_ W).hom := by
    rw [← pivotalEvaluation_tensor_eq, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  unfold rotateLast
  rw [coevaluation_tensor_eq, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, key]
  monoidal

/-- Rotating the three factors of a morphism `𝟙 ⟶ V₁ ⊗ (V₂ ⊗ V₃)` to the front one after the
other gives the morphism back. -/
theorem rotateLast_rotateLast_rotateLast (V₁ V₂ V₃ : C) (φ : 𝟙_ C ⟶ V₁ ⊗ (V₂ ⊗ V₃)) :
    rotateLast (V₂ ⊗ V₃) V₁ (rotateLast (V₃ ⊗ V₁) V₂
      (rotateLast (V₁ ⊗ V₂) V₃ (φ ≫ (α_ V₁ V₂ V₃).inv) ≫ (α_ V₃ V₁ V₂).inv) ≫
        (α_ V₂ V₃ V₁).inv) = φ := by
  rw [← rotateLast_tensor, rotateLast_rotateLast, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The rotation of a morphism into a product `W ⊗ (V ⊗ 𝟙)` of two objects bracketed to the
right and ending with the unit object, in terms of the rotation for `W ⊗ V`. -/
theorem rotateLast_pair (W V : C) (φ : 𝟙_ C ⟶ W ⊗ (V ⊗ 𝟙_ C)) :
    rotateLast (W ⊗ 𝟙_ C) V (φ ≫ (W ◁ (λ_ (V ⊗ 𝟙_ C)).inv ≫
        (α_ W (𝟙_ C) (V ⊗ 𝟙_ C)).inv) ≫ (W ⊗ 𝟙_ C) ◁ (ρ_ V).hom) =
      rotateLast W V (φ ≫ W ◁ (ρ_ V).hom) ≫ V ◁ (ρ_ W).inv := by
  rw [rotateLast_eq_of_iso_left (ρ_ W)]
  congr 2
  simp only [Category.assoc]
  congr 1
  monoidal

/-- The rotation of a morphism into a product `V ⊗ 𝟙` of one object ending with the unit
object, read as a morphism into `𝟙 ⊗ V`, is the morphism itself. -/
theorem rotateLast_single (V : C) (φ : 𝟙_ C ⟶ V ⊗ 𝟙_ C) :
    rotateLast (𝟙_ C) V (φ ≫ (λ_ (V ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ V).hom) = φ := by
  rw [rotateLast_unit]
  have h : (λ_ (V ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ V).hom ≫ (λ_ V).hom ≫ (ρ_ V).inv = 𝟙 _ := by
    monoidal
  simp only [Category.assoc]
  rw [h, Category.comp_id]

/-- The rotation of a morphism into a product `A ⊗ (B ⊗ (V ⊗ 𝟙))` of three objects bracketed
to the right and ending with the unit object, in terms of the rotation for `(A ⊗ B) ⊗ V`. -/
theorem rotateLast_triple (A B V : C) (φ : 𝟙_ C ⟶ A ⊗ (B ⊗ (V ⊗ 𝟙_ C))) :
    rotateLast (A ⊗ (B ⊗ 𝟙_ C)) V (φ ≫ (A ◁ (B ◁ (λ_ (V ⊗ 𝟙_ C)).inv ≫
        (α_ B (𝟙_ C) (V ⊗ 𝟙_ C)).inv) ≫ (α_ A (B ⊗ 𝟙_ C) (V ⊗ 𝟙_ C)).inv) ≫
        (A ⊗ (B ⊗ 𝟙_ C)) ◁ (ρ_ V).hom) =
      rotateLast (A ⊗ B) V (φ ≫ A ◁ B ◁ (ρ_ V).hom ≫ (α_ A B V).inv) ≫
        V ◁ (A ◁ (ρ_ B).inv) := by
  rw [rotateLast_eq_of_iso_left (whiskerLeftIso A (ρ_ B))]
  change rotateLast (A ⊗ B) V (_ ≫ (A ◁ (ρ_ B).hom) ▷ V) ≫ V ◁ (A ◁ (ρ_ B).inv) = _
  congr 2
  simp only [Category.assoc]
  congr 1
  monoidal

end TensorCat
