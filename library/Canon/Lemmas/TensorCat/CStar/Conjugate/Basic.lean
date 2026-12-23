import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.EndScalar
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The two traces of an exact pairing in a C*-fusion category

In a fusion category with a positive dagger, an exact pairing of `a` with `b`, with coevaluation
`η : 𝟙 ⟶ a ⊗ b` and evaluation `ε : b ⊗ a ⟶ 𝟙`, is the same thing as a solution
`R = ε†`, `R̄ = η` of the conjugate equations for `a` and `b`. It gives two positive linear
functionals on the endomorphisms of `a`:

* `TensorCat.leftTr p`: the left trace, `x ↦ ε† ≫ (b ◁ x) ≫ ε`;
* `TensorCat.rightTr p`: the right trace, `x ↦ η ≫ (x ▷ b) ≫ η†`;

both read as scalars through the endomorphisms of the unit object. The file proves that they
are positive and commute with the adjoint.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory IsUnitaryFusion

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The left trace of an exact pairing of `a` with `b`: the scalar of
`ε† ≫ (b ◁ x) ≫ ε : 𝟙 ⟶ 𝟙`, as a linear functional of the endomorphism `x` of `a`. -/
noncomputable def leftTr {a b : C} (p : ExactPairing a b) : End a →ₗ[ℂ] ℂ where
  toFun x := endScalar ℂ (dagger p.evaluation' ≫ b ◁ (show a ⟶ a from x) ≫ p.evaluation')
  map_add' x y := by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    rw [← endScalar_add (IsFusion.unit_end (k := ℂ) (C := C))]
    congr 1
    change _ ≫ b ◁ ((show a ⟶ a from x) + (show a ⟶ a from y)) ≫ _ = _
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c x := by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    rw [RingHom.id_apply, smul_eq_mul, ← endScalar_smul (IsFusion.unit_end (k := ℂ) (C := C))]
    congr 1
    change _ ≫ b ◁ (c • (show a ⟶ a from x)) ≫ _ = _
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- The right trace of an exact pairing of `a` with `b`: the scalar of
`η ≫ (x ▷ b) ≫ η† : 𝟙 ⟶ 𝟙`, as a linear functional of the endomorphism `x` of `a`. -/
noncomputable def rightTr {a b : C} (p : ExactPairing a b) : End a →ₗ[ℂ] ℂ where
  toFun x := endScalar ℂ (p.coevaluation' ≫ (show a ⟶ a from x) ▷ b ≫ dagger p.coevaluation')
  map_add' x y := by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    rw [← endScalar_add (IsFusion.unit_end (k := ℂ) (C := C))]
    congr 1
    change _ ≫ ((show a ⟶ a from x) + (show a ⟶ a from y)) ▷ b ≫ _ = _
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c x := by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    rw [RingHom.id_apply, smul_eq_mul, ← endScalar_smul (IsFusion.unit_end (k := ℂ) (C := C))]
    congr 1
    change _ ≫ (c • (show a ⟶ a from x)) ▷ b ≫ _ = _
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

omit [IsCStarFusion C] in
/-- The left trace of an exact pairing is the scalar of `ε† ≫ (b ◁ x) ≫ ε`. -/
theorem leftTr_smul_id {a b : C} (p : ExactPairing a b) (x : a ⟶ a) :
    leftTr p x • 𝟙 (𝟙_ C) = dagger p.evaluation' ≫ b ◁ x ≫ p.evaluation' :=
  endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) _

omit [IsCStarFusion C] in
/-- The right trace of an exact pairing is the scalar of `η ≫ (x ▷ b) ≫ η†`. -/
theorem rightTr_smul_id {a b : C} (p : ExactPairing a b) (x : a ⟶ a) :
    rightTr p x • 𝟙 (𝟙_ C) = p.coevaluation' ≫ x ▷ b ≫ dagger p.coevaluation' :=
  endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) _

omit [IsCStarFusion C] in
/-- The scalar of the adjoint of an endomorphism of the unit object is the conjugate of its
scalar. -/
theorem endScalar_dagger_unit (f : 𝟙_ C ⟶ 𝟙_ C) :
    endScalar ℂ (dagger f) = starRingEnd ℂ (endScalar ℂ f) := by
  have hX := IsFusion.unit_end (k := ℂ) (C := C)
  conv_lhs => rw [← endScalar_smul_id_eq hX f, dagger_smul, dagger_id]
  exact endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap hX) _

/-- The left trace of an exact pairing is positive. -/
theorem leftTr_comp_dagger_nonneg {a b : C} (p : ExactPairing a b) {c : C} (m : a ⟶ c) :
    0 ≤ leftTr p (m ≫ dagger m) := by
  have := IsFusion.simple_unit ℂ C
  have h : dagger p.evaluation' ≫ b ◁ (m ≫ dagger m) ≫ p.evaluation' =
      (dagger p.evaluation' ≫ b ◁ m) ≫ dagger (dagger p.evaluation' ≫ b ◁ m) := by
    rw [dagger_comp, dagger_dagger, dagger_whiskerLeft, whiskerLeft_comp, Category.assoc,
      Category.assoc]
  change 0 ≤ endScalar ℂ (dagger p.evaluation' ≫ b ◁ (m ≫ dagger m) ≫ p.evaluation')
  rw [h]
  exact daggerInner_self_nonneg _

/-- The right trace of an exact pairing is positive. -/
theorem rightTr_comp_dagger_nonneg {a b : C} (p : ExactPairing a b) {c : C} (m : a ⟶ c) :
    0 ≤ rightTr p (m ≫ dagger m) := by
  have := IsFusion.simple_unit ℂ C
  have h : p.coevaluation' ≫ (m ≫ dagger m) ▷ b ≫ dagger p.coevaluation' =
      (p.coevaluation' ≫ m ▷ b) ≫ dagger (p.coevaluation' ≫ m ▷ b) := by
    rw [dagger_comp, dagger_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  change 0 ≤ endScalar ℂ (p.coevaluation' ≫ (m ≫ dagger m) ▷ b ≫ dagger p.coevaluation')
  rw [h]
  exact daggerInner_self_nonneg _

/-- The left trace of the adjoint is the conjugate of the left trace. -/
theorem leftTr_star {a b : C} (p : ExactPairing a b) (x : End a) :
    leftTr p (star x) = starRingEnd ℂ (leftTr p x) := by
  change endScalar ℂ (dagger p.evaluation' ≫ b ◁ dagger (show a ⟶ a from x) ≫ p.evaluation') =
    starRingEnd ℂ (endScalar ℂ (dagger p.evaluation' ≫ b ◁ (show a ⟶ a from x) ≫ p.evaluation'))
  rw [← endScalar_dagger_unit, dagger_comp, dagger_comp, dagger_dagger, dagger_whiskerLeft,
    Category.assoc]

/-- The right trace of the adjoint is the conjugate of the right trace. -/
theorem rightTr_star {a b : C} (p : ExactPairing a b) (x : End a) :
    rightTr p (star x) = starRingEnd ℂ (rightTr p x) := by
  change endScalar ℂ (p.coevaluation' ≫ dagger (show a ⟶ a from x) ▷ b ≫ dagger p.coevaluation') =
    starRingEnd ℂ (endScalar ℂ (p.coevaluation' ≫ (show a ⟶ a from x) ▷ b ≫
      dagger p.coevaluation'))
  rw [← endScalar_dagger_unit, dagger_comp, dagger_comp, dagger_dagger, dagger_whiskerRight,
    Category.assoc]

end TensorCat
