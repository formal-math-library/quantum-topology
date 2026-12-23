import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.Fusion.Component
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Subcategory
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Component categories as fusion categories

The component category `C_ii` is monoidal linear and rigid if the ambient category is, and a fusion
category when the ambient category is multifusion over an algebraically closed field.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory ObjectProperty

namespace UnitComponent

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] (U V : UnitComponent C)

instance [MonoidalPreadditive C] : MonoidalPreadditive U.prop.FullSubcategory where
  whiskerLeft_zero := hom_ext _ (MonoidalPreadditive.whiskerLeft_zero (C := C))
  zero_whiskerRight := hom_ext _ (MonoidalPreadditive.zero_whiskerRight (C := C))
  whiskerLeft_add _ _ := hom_ext _ (MonoidalPreadditive.whiskerLeft_add (C := C) _ _)
  add_whiskerRight _ _ := hom_ext _ (MonoidalPreadditive.add_whiskerRight (C := C) _ _)

instance (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    MonoidalLinear k U.prop.FullSubcategory where
  whiskerLeft_smul _ _ _ _ _ := hom_ext _ (MonoidalLinear.whiskerLeft_smul (C := C) ..)
  smul_whiskerRight _ _ _ _ _ := hom_ext _ (MonoidalLinear.smul_whiskerRight (C := C) ..)

section Rigid

variable [RigidCategory C]

omit [RigidCategory C] in
/-- The right dual of an object of `C_ij` lies in `C_ji`. -/
theorem component_exactPairing {X Y : C} [ExactPairing X Y] (hX : U.component V X) :
    V.component U Y := by
  obtain ⟨e₁, e₂⟩ := (U.component_iff V X).1 hX
  have hε : ε_ X Y ≫ (V.retraction ≫ V.ι) = ε_ X Y := by
    calc ε_ X Y ≫ (V.retraction ≫ V.ι)
        = (ρ_ (Y ⊗ X)).inv ≫ (Y ⊗ X) ◁ (V.retraction ≫ V.ι) ≫ ε_ X Y ▷ 𝟙_ C ≫
            (ρ_ (𝟙_ C)).hom := by
          rw [whisker_exchange_assoc, ← unitors_equal, leftUnitor_naturality, unitors_equal,
            rightUnitor_naturality_assoc]
          simp
      _ = ε_ X Y := by rw [tensor_whiskerLeft, e₂]; simp
  have hη : (U.retraction ≫ U.ι) ≫ η_ X Y = η_ X Y := by
    calc (U.retraction ≫ U.ι) ≫ η_ X Y
        = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ X Y ≫ (U.retraction ≫ U.ι) ▷ (X ⊗ Y) ≫
            (λ_ (X ⊗ Y)).hom := by
          rw [whisker_exchange_assoc, leftUnitor_naturality, unitors_equal,
            rightUnitor_naturality_assoc]
          simp [unitors_inv_equal]
      _ = η_ X Y := by rw [whiskerRight_tensor, e₁]; simp
  have hzig : (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y = (λ_ Y).inv := by
    rw [ExactPairing.coevaluation_evaluation]
    simp
  refine (V.component_iff U Y).2 ⟨?_, ?_⟩
  · rw [← cancel_epi (λ_ Y).inv, Category.comp_id]
    conv_lhs => rw [← hzig]
    simp only [Category.assoc, ← comp_whiskerRight, hε]
    exact hzig
  · rw [← cancel_mono (ρ_ Y).hom, Category.id_comp]
    have : (ρ_ Y).hom = Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom := by
      simp [ExactPairing.coevaluation_evaluation_assoc]
    rw [this, ← whiskerLeft_comp_assoc, hη]

/-- The exact pairing in the component category given by one in the ambient category. -/
@[instance_reducible]
noncomputable def exactPairing {X Y : U.prop.FullSubcategory} [ExactPairing X.obj Y.obj] :
    ExactPairing X Y where
  evaluation' := homMk (ε_ X.obj Y.obj ≫ U.retraction)
  coevaluation' := homMk (U.ι ≫ η_ X.obj Y.obj)
  coevaluation_evaluation' := by
    ext
    change Y.obj ◁ (U.ι ≫ η_ X.obj Y.obj) ≫ (α_ _ _ _).inv ≫
        (ε_ X.obj Y.obj ≫ U.retraction) ▷ Y.obj =
      (U.rightUnitorIso Y).hom ≫ (U.leftUnitorIso Y).inv
    rw [U.rightUnitorIso_hom_leftUnitorIso_inv Y]
    simp
  evaluation_coevaluation' := by
    ext
    change (U.ι ≫ η_ X.obj Y.obj) ▷ X.obj ≫ (α_ _ _ _).hom ≫
        X.obj ◁ (ε_ X.obj Y.obj ≫ U.retraction) =
      (U.leftUnitorIso X).hom ≫ (U.rightUnitorIso X).inv
    rw [U.leftUnitorIso_hom_rightUnitorIso_inv X]
    simp

omit [RigidCategory C] in
/-- The left dual of an object of `C_ij` lies in `C_ji`. -/
theorem component_leftDual_of_exactPairing {X Y : C} [ExactPairing Y X] (hX : U.component V X) :
    V.component U Y := by
  obtain ⟨e₁, e₂⟩ := (U.component_iff V X).1 hX
  have hε : ε_ Y X ≫ (U.retraction ≫ U.ι) = ε_ Y X := by
    calc ε_ Y X ≫ (U.retraction ≫ U.ι)
        = (λ_ (X ⊗ Y)).inv ≫ (U.retraction ≫ U.ι) ▷ (X ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y X ≫
            (λ_ (𝟙_ C)).hom := by
          rw [← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality, ← unitors_equal,
            leftUnitor_naturality_assoc]
          simp
      _ = ε_ Y X := by rw [whiskerRight_tensor, e₁]; simp
  have hη : (V.retraction ≫ V.ι) ≫ η_ Y X = η_ Y X := by
    calc (V.retraction ≫ V.ι) ≫ η_ Y X
        = (ρ_ (𝟙_ C)).inv ≫ η_ Y X ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ (V.retraction ≫ V.ι) ≫
            (ρ_ (Y ⊗ X)).hom := by
          rw [← whisker_exchange_assoc, rightUnitor_naturality, ← unitors_equal,
            leftUnitor_naturality_assoc]
          simp [unitors_equal]
      _ = η_ Y X := by rw [tensor_whiskerLeft, e₂]; simp
  have hzig : (λ_ Y).inv ≫ η_ Y X ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ε_ Y X = (ρ_ Y).inv := by
    rw [ExactPairing.evaluation_coevaluation]
    simp
  refine (V.component_iff U Y).2 ⟨?_, ?_⟩
  · rw [← cancel_mono (λ_ Y).hom, Category.id_comp]
    have : (λ_ Y).hom = η_ Y X ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ε_ Y X ≫ (ρ_ Y).hom := by
      simp [ExactPairing.evaluation_coevaluation_assoc]
    rw [this, ← comp_whiskerRight_assoc, hη]
  · rw [← cancel_epi (ρ_ Y).inv, Category.comp_id]
    conv_lhs => rw [← hzig]
    simp only [Category.assoc, ← whiskerLeft_comp, hε]
    exact hzig

noncomputable instance : RigidCategory U.prop.FullSubcategory where
  rightDual X :=
    letI : ExactPairing X (⟨X.objᘁ, U.component_exactPairing U X.property⟩ : U.prop.FullSubcategory) :=
      haveI : ExactPairing X.obj
          ((⟨X.objᘁ, U.component_exactPairing U X.property⟩ : U.prop.FullSubcategory)).obj :=
        HasRightDual.exact
      U.exactPairing
    ⟨⟨X.objᘁ, U.component_exactPairing U X.property⟩⟩
  leftDual X :=
    letI : ExactPairing
        (⟨ᘁX.obj, U.component_leftDual_of_exactPairing U X.property⟩ : U.prop.FullSubcategory) X :=
      haveI : ExactPairing
          ((⟨ᘁX.obj, U.component_leftDual_of_exactPairing U X.property⟩ : U.prop.FullSubcategory)).obj
          X.obj :=
        HasLeftDual.exact
      U.exactPairing
    ⟨⟨ᘁX.obj, U.component_leftDual_of_exactPairing U X.property⟩⟩

end Rigid

instance [IsSemisimpleCategory C] : IsSemisimpleCategory U.prop.FullSubcategory :=
  isSemisimpleCategory_fullSubcategory U.prop

/-- Over an algebraically closed field the component category of a multifusion category is a
fusion category. -/
theorem isFusionCategory (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C] :
    IsFusionCategory k U.prop.FullSubcategory where
  finiteDimensional_hom := fun X Y => finite_hom_fullSubcategory U.prop k X Y
  finite_simpleClass :=
    haveI := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
    finite_simpleClass_fullSubcategory U.prop
  finrank_end_unit :=
    ((InducedCategory.homLinearEquiv (R := k)).finrank_eq).trans
      (finrank_endomorphism_simple_eq_one k U.obj)

end UnitComponent

end Canon
