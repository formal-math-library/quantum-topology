import Canon.RibbonDiagram.Basic
import Canon.TensorCat.Ribbon

/-!
# The Reshetikhin–Turaev evaluation of ribbon diagrams is an isotopy invariant

Unfolding lemmas for `RibbonDiagramB.obj` and `RibbonDiagramB.eval`, and the theorem
`RibbonDiagramB.eval_eq_of_isotopic`: for a ribbon structure `θ`, isotopic diagrams have the same
evaluation.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object attached to a positive colour is the colour. -/
@[simp]
theorem obj_of_true (V : C) : obj (FreeMonoidalCategory.of (V, true)) = V := rfl

/-- The object attached to a negative colour is the dual of the colour. -/
@[simp]
theorem obj_of_false (V : C) : obj (FreeMonoidalCategory.of (V, false)) = Vᘁ := rfl

/-- The object attached to the empty row is the unit object. -/
@[simp]
theorem obj_unit : obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) = 𝟙_ C := rfl

/-- The object attached to a juxtaposition of rows is the tensor product. -/
@[simp]
theorem obj_tensor (X Y : FreeMonoidalCategory (C × Bool)) :
    obj (X.tensor Y) = obj X ⊗ obj Y := rfl

/-- The image of an associator of the free monoidal category under the projection to `C`. -/
theorem project_map_associator_hom (X Y Z : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project signedObj).map (α_ X Y Z).hom =
      (α_ (obj X) (obj Y) (obj Z)).hom := rfl

/-- The image of an inverse associator of the free monoidal category. -/
theorem project_map_associator_inv (X Y Z : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project signedObj).map (α_ X Y Z).inv =
      (α_ (obj X) (obj Y) (obj Z)).inv := rfl

/-- The image of a left unitor of the free monoidal category. -/
theorem project_map_leftUnitor_hom (X : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project signedObj).map (λ_ X).hom = (λ_ (obj X)).hom := rfl

/-- The image of an inverse left unitor of the free monoidal category. -/
theorem project_map_leftUnitor_inv (X : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project signedObj).map (λ_ X).inv = (λ_ (obj X)).inv := rfl

/-- The image of a right unitor of the free monoidal category. -/
theorem project_map_rightUnitor_hom (X : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project signedObj).map (ρ_ X).hom = (ρ_ (obj X)).hom := rfl

/-- The image of an inverse right unitor of the free monoidal category. -/
theorem project_map_rightUnitor_inv (X : FreeMonoidalCategory (C × Bool)) :
    (FreeMonoidalCategory.project signedObj).map (ρ_ X).inv = (ρ_ (obj X)).inv := rfl

/-- The projection to `C` sends a tensor product of rebracketings to the tensor product. -/
theorem project_map_tensorHom {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (s : X₁ ⟶ Y₁)
    (s' : X₂ ⟶ Y₂) :
    (FreeMonoidalCategory.project signedObj).map (s ⊗ₘ s') =
      ((FreeMonoidalCategory.project signedObj).map s ⊗ₘ
        (FreeMonoidalCategory.project signedObj).map s' : obj X₁ ⊗ obj X₂ ⟶ obj Y₁ ⊗ obj Y₂) := by
  induction s using Quotient.inductionOn
  induction s' using Quotient.inductionOn
  rfl

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

@[simp]
theorem eval_id (X : FreeMonoidalCategory (C × Bool)) :
    eval θ (RibbonDiagramB.id X) = 𝟙 (obj X) := rfl

@[simp]
theorem eval_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C Y Z) : eval θ (f.comp g) = eval θ f ≫ eval θ g := rfl

@[simp]
theorem eval_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
    eval θ (f.tensor g) = (eval θ f ⊗ₘ eval θ g : obj X₁ ⊗ obj X₂ ⟶ obj Y₁ ⊗ obj Y₂) := rfl

@[simp]
theorem eval_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    eval θ (RibbonDiagramB.struct s) = (FreeMonoidalCategory.project signedObj).map s := rfl

@[simp]
theorem eval_crossing (X Y : FreeMonoidalCategory (C × Bool)) :
    eval θ (RibbonDiagramB.crossing X Y) = (β_ (obj X) (obj Y)).hom := rfl

@[simp]
theorem eval_crossingInv (X Y : FreeMonoidalCategory (C × Bool)) :
    eval θ (RibbonDiagramB.crossingInv X Y) = (β_ (obj X) (obj Y)).inv := rfl

@[simp]
theorem eval_twist (X : FreeMonoidalCategory (C × Bool)) :
    eval θ (RibbonDiagramB.twist X) = θ.hom.app (obj X) := rfl

@[simp]
theorem eval_twistInv (X : FreeMonoidalCategory (C × Bool)) :
    eval θ (RibbonDiagramB.twistInv X) = θ.inv.app (obj X) := rfl

@[simp]
theorem eval_cup (V : C) : eval θ (RibbonDiagramB.cup V) = η_ V Vᘁ := rfl

@[simp]
theorem eval_cap (V : C) : eval θ (RibbonDiagramB.cap V) = ε_ V Vᘁ := rfl

@[simp]
theorem eval_coupon (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    eval θ (RibbonDiagramB.coupon X Y f) = f := rfl

/-- The evaluation of the closure of a diagram: the coevaluation, then the evaluation of the
diagram followed by the twist on the first factor, the braiding and the evaluation. -/
theorem eval_closure {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))) :
    eval θ (closure T) =
      η_ V Vᘁ ≫ (eval θ T ≫ θ.hom.app V) ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ := by
  simp only [closure, eval_comp, eval_tensor, eval_crossing, eval_twist,
    eval_id]
  rw [tensorHom_id]
  rfl

variable {θ}

/-- For a ribbon structure `θ`, isotopic diagrams have the same Reshetikhin–Turaev
evaluation. -/
theorem eval_eq_of_isotopic (hθ : TensorCat.IsRibbon θ) {X Y : FreeMonoidalCategory (C × Bool)}
    {D D' : RibbonDiagramB C X Y} (h : IsotopicB D D') : eval θ D = eval θ D' := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id X Y => exact id_tensorHom_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id X => exact (FreeMonoidalCategory.project signedObj).map_id X
  | struct_comp s s' => exact (FreeMonoidalCategory.project signedObj).map_comp s s'
  | struct_tensor s s' => exact project_map_tensorHom s s'
  | alpha_naturality f g h => exact associator_naturality _ _ _
  | lambda_naturality f =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality f =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | coupon_struct s f s' => rfl
  | crossing_crossingInv X Y => exact Iso.hom_inv_id _
  | crossingInv_crossing X Y => exact Iso.inv_hom_id _
  | crossing_naturality f g => exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    have h := BraidedCategory.hexagon_forward (obj X) (obj Y) (obj Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    have h := BraidedCategory.hexagon_reverse (obj X) (obj Y) (obj Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv X => exact Iso.hom_inv_id_app θ _
  | twistInv_twist X => exact Iso.inv_hom_id_app θ _
  | twist_naturality f => exact θ.hom.naturality (eval θ f)
  | twist_tensor X Y => exact hθ.1 _ _
  | cup_cap V =>
    have h := ExactPairing.evaluation_coevaluation V Vᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | cap_cup V =>
    have h := ExactPairing.coevaluation_evaluation V Vᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_cup V =>
    have h2 := coevaluation_comp_rightAdjointMate (θ.hom.app V)
    rw [hθ.2 V, ← tensorHom_id, ← id_tensorHom] at h2
    exact h2.symm

end RibbonDiagramB
