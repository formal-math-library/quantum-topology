import Canon.TensorCat.ComponentCategory
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Diagonal components of multifusion categories

Remark 4.3.4 (3) of Etingof–Gelaki–Nikshych–Ostrik for multifusion categories: the diagonal
component of a direct summand `U` of the unit object, with the monoidal structure
`TensorCat.componentMonoidalCategory`, is rigid and is a multifusion category; it is a fusion
category when `U` is simple and the ground field is algebraically closed. Exact pairings in
the component and in the ambient category of objects of the component correspond, and `U` is
its own dual (Exercise 4.3.3).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- Duals in `C` are duals in a diagonal component: an exact pairing in `C` of two objects of
the component is an exact pairing in the component, with coevaluation `U ⟶ 𝟙_ C ⟶ X ⊗ Y` and
evaluation `Y ⊗ X ⟶ 𝟙_ C ⟶ U`. -/
@[instance_reducible]
def componentExactPairing (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [ExactPairing X.obj Y.obj] : ExactPairing X Y where
  coevaluation' := ObjectProperty.homMk (R.i ≫ η_ X.obj Y.obj)
  evaluation' := ObjectProperty.homMk (ε_ X.obj Y.obj ≫ R.r)
  coevaluation_evaluation' := by
    apply ObjectProperty.hom_ext
    change Y.obj ◁ (R.i ≫ η_ X.obj Y.obj) ≫ (α_ Y.obj X.obj Y.obj).inv ≫
        (ε_ X.obj Y.obj ≫ R.r) ▷ Y.obj =
      (Y.obj ◁ R.i ≫ (ρ_ Y.obj).hom) ≫ (λ_ Y.obj).inv ≫ R.r ▷ Y.obj
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
      ExactPairing.coevaluation_evaluation_assoc]
  evaluation_coevaluation' := by
    apply ObjectProperty.hom_ext
    change (R.i ≫ η_ X.obj Y.obj) ▷ X.obj ≫ (α_ X.obj Y.obj X.obj).hom ≫
        X.obj ◁ (ε_ X.obj Y.obj ≫ R.r) =
      (R.i ▷ X.obj ≫ (λ_ X.obj).hom) ≫ (ρ_ X.obj).inv ≫ X.obj ◁ R.r
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ExactPairing.evaluation_coevaluation_assoc]

/-- A diagonal component of a rigid monoidal category is rigid: the duals of an object of the
component, taken in `C`, lie in the component and are its duals there. -/
@[instance_reducible]
def componentRigidCategory [RigidCategory C] :
    RigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩
      exact := componentExactPairing R X
        ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩ }
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, componentSubcategory_of_exactPairing_right (ᘁX.obj) X.obj X.property⟩
      exact := componentExactPairing R
        ⟨ᘁX.obj, componentSubcategory_of_exactPairing_right (ᘁX.obj) X.obj X.property⟩ X }

/-- Duals in a diagonal component are duals in `C`: an exact pairing in the component is an
exact pairing in `C`, with coevaluation `𝟙_ C ⟶ U ⟶ X ⊗ Y` and evaluation
`Y ⊗ X ⟶ U ⟶ 𝟙_ C`. -/
@[instance_reducible]
def exactPairingOfComponent
    (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [ExactPairing X Y] : ExactPairing X.obj Y.obj where
  coevaluation' := R.r ≫ (η_ X Y).hom
  evaluation' := (ε_ X Y).hom ≫ R.i
  coevaluation_evaluation' := by
    have h := congrArg InducedCategory.Hom.hom (ExactPairing.coevaluation_evaluation X Y)
    change Y.obj ◁ (η_ X Y).hom ≫ (α_ Y.obj X.obj Y.obj).inv ≫ (ε_ X Y).hom ▷ Y.obj =
      (Y.obj ◁ R.i ≫ (ρ_ Y.obj).hom) ≫ (λ_ Y.obj).inv ≫ R.r ▷ Y.obj at h
    have hl := Y.property.1
    have hr := Y.property.2
    rw [comp_whiskerRight] at hl
    rw [MonoidalCategory.whiskerLeft_comp] at hr
    calc Y.obj ◁ (R.r ≫ (η_ X Y).hom) ≫ (α_ Y.obj X.obj Y.obj).inv ≫
          ((ε_ X Y).hom ≫ R.i) ▷ Y.obj
        = Y.obj ◁ R.r ≫ (Y.obj ◁ (η_ X Y).hom ≫ (α_ Y.obj X.obj Y.obj).inv ≫
            (ε_ X Y).hom ▷ Y.obj) ≫ R.i ▷ Y.obj := by
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (Y.obj ◁ R.r ≫ Y.obj ◁ R.i) ≫ (ρ_ Y.obj).hom ≫ (λ_ Y.obj).inv ≫
            (R.r ▷ Y.obj ≫ R.i ▷ Y.obj) := by
          rw [h]; simp only [Category.assoc]
      _ = (ρ_ Y.obj).hom ≫ (λ_ Y.obj).inv := by
          rw [hl, hr, Category.id_comp, Category.comp_id]
  evaluation_coevaluation' := by
    have h := congrArg InducedCategory.Hom.hom (ExactPairing.evaluation_coevaluation X Y)
    change (η_ X Y).hom ▷ X.obj ≫ (α_ X.obj Y.obj X.obj).hom ≫ X.obj ◁ (ε_ X Y).hom =
      (R.i ▷ X.obj ≫ (λ_ X.obj).hom) ≫ (ρ_ X.obj).inv ≫ X.obj ◁ R.r at h
    have hl := X.property.1
    have hr := X.property.2
    rw [comp_whiskerRight] at hl
    rw [MonoidalCategory.whiskerLeft_comp] at hr
    calc (R.r ≫ (η_ X Y).hom) ▷ X.obj ≫ (α_ X.obj Y.obj X.obj).hom ≫
          X.obj ◁ ((ε_ X Y).hom ≫ R.i)
        = R.r ▷ X.obj ≫ ((η_ X Y).hom ▷ X.obj ≫ (α_ X.obj Y.obj X.obj).hom ≫
            X.obj ◁ (ε_ X Y).hom) ≫ X.obj ◁ R.i := by
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (R.r ▷ X.obj ≫ R.i ▷ X.obj) ≫ (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫
            (X.obj ◁ R.r ≫ X.obj ◁ R.i) := by
          rw [h]; simp only [Category.assoc]
      _ = (λ_ X.obj).hom ≫ (ρ_ X.obj).inv := by
          rw [hl, hr, Category.id_comp, Category.comp_id]

/-- A direct summand of the unit object is its own dual (Exercise 4.3.3 of
Etingof–Gelaki–Nikshych–Ostrik): it is the unit object of its diagonal component. -/
@[instance_reducible]
def retractExactPairing : ExactPairing U U :=
  exactPairingOfComponent R (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)

end Rigid

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {U : C} (R : Retract U (𝟙_ C))

/-- The tensor product of a diagonal component is additive in each variable when that of the
ambient category is. -/
instance component_monoidalPreadditive [MonoidalPreadditive C] :
    MonoidalPreadditive (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  whiskerLeft_zero := ObjectProperty.hom_ext _ MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := ObjectProperty.hom_ext _ MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g :=
    ObjectProperty.hom_ext _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom)
  add_whiskerRight f g :=
    ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

/-- The tensor product of a diagonal component is linear in each variable when that of the
ambient category is. -/
instance component_monoidalLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] :
    MonoidalLinear k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  whiskerLeft_smul X _ _ r f :=
    ObjectProperty.hom_ext _ (MonoidalLinear.whiskerLeft_smul X.obj r f.hom)
  smul_whiskerRight r _ _ f X :=
    ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight r f.hom X.obj)

end Linear

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- A diagonal component of a multifusion category is a multifusion category. -/
theorem isMultifusion_component [h : IsMultifusion k C] :
    IsMultifusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := by
  have h1 := SemisimpleAbelian.isFiniteAbelian_fullSubcategory k
    (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i))
  have h2 := SemisimpleAbelian.isSemisimple_fullSubcategory k
    (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i))
  have hadd : MonoidalPreadditive C := h.monoidalPreadditiveB
  have hlin : MonoidalLinear k C := h.monoidalLinear
  obtain ⟨hr⟩ := h.rigid
  exact
    { toIsLocallyFinite := h1.toIsLocallyFinite
      rigid := ⟨componentRigidCategory R⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      enoughProjectives := h1.enoughProjectives
      finite_simples := h1.finite_simples
      isSemisimpleObject := h2.isSemisimpleObject }

/-- The diagonal component of a simple direct summand of the unit object of a multifusion
category over an algebraically closed field is a fusion category. -/
theorem isFusion_component [IsAlgClosed k] [IsMultifusion k C] (hU : Simple U) :
    IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  { toIsMultifusion := isMultifusion_component k R
    unit_end := SemisimpleAbelian.bijective_algebraMap_end_fullSubcategory k _
      (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      (IsLocallyFinite.bijective_algebraMap_end k U) }

end Fusion

end TensorCat
