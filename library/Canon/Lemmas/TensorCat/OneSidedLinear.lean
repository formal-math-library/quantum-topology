/-
Linear structures for which the tensor product is linear in one variable only.
-/
import Canon.Lemmas.TensorCat.ParityLinear

/-!
# Scalars acting through the unit object

Every endomorphism of the unit object of a monoidal category acts on all objects, from the left and
from the right.  Let `e` be an involution of the unit object of a monoidal category that is linear
over the complex numbers.  Letting a complex number `a` act on morphisms as `a` on the part where
`e` acts from the right by `1`, and as the complex conjugate of `a` on the part where it acts by
`-1`, gives a second linear structure.  For it `X ◁ f` is linear in `f`.  But `f ▷ X` is not, unless
`e` acts on every object in the same way from both sides.

* `TensorCat.unitLinear`: the linear structure.
* `TensorCat.whiskerLeft_unitLinear`: tensoring from the left is linear.
* `TensorCat.leftUnitAction_eq_of_smul_whiskerRight`: tensoring from the right is linear only if
  `e` acts on both sides in the same way.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of an endomorphism of the unit object on all objects from the right, as an element of
the centre of the category. -/
def rightUnitAction (e : 𝟙_ C ⟶ 𝟙_ C) : CatCenter C where
  app X := (ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom
  naturality X Y f := by
    change f ≫ (ρ_ Y).inv ≫ Y ◁ e ≫ (ρ_ Y).hom = ((ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom) ≫ f
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
      Category.assoc, Category.assoc]

/-- The component of the right action of an endomorphism of the unit object. -/
theorem rightUnitAction_app (e : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (rightUnitAction e).app X = (ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom := rfl

/-- On a tensor product an endomorphism of the unit object acts from the right as on the second
factor. -/
theorem rightUnitAction_tensor (e : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    (rightUnitAction e).app (X ⊗ Y) = X ◁ (rightUnitAction e).app Y := by
  simp only [rightUnitAction_app, rightUnitor_tensor_inv, tensor_whiskerLeft,
    rightUnitor_tensor_hom]
  simp

/-- On the unit object an endomorphism of it acts from the right as itself. -/
theorem rightUnitAction_unit (e : 𝟙_ C ⟶ 𝟙_ C) : (rightUnitAction e).app (𝟙_ C) = e := by
  rw [rightUnitAction_app, ← unitors_equal, ← unitors_inv_equal]
  simp

/-- An involution of the unit object acts by involutions. -/
theorem rightUnitAction_mul_self {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = 𝟙 _) :
    rightUnitAction e * rightUnitAction e = 1 := by
  refine CatCenter.ext _ _ fun X => ?_
  rw [CatCenter.mul_app, rightUnitAction_app, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, he, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  rfl

variable [Preadditive C] [Linear ℂ C] {e : 𝟙_ C ⟶ 𝟙_ C}

/-- The linear structure in which a complex number `a` acts on morphisms as itself where the
involution `e` of the unit object acts from the right by `1`, and as its conjugate where `e` acts by
`-1`. -/
@[instance_reducible]
noncomputable def unitLinear (he : e ≫ e = 𝟙 _) : Linear ℂ C :=
  Linear.ofRingMorphism (involutionTwist (Linear.toCatCenter ℂ C) (rightUnitAction e)
    (rightUnitAction_mul_self he))

/-- The action of a complex number in `TensorCat.unitLinear`. -/
theorem unitLinear_smul (he : e ≫ e = 𝟙 _) (a : ℂ) {X Y : C} (f : X ⟶ Y) :
    (letI := (unitLinear he).homModule X Y; a • f) =
      (a.re : ℂ) • f + (a.im * Complex.I) • ((rightUnitAction e).app X ≫ f) := by
  change ((a.re : ℂ) • 𝟙 X + (rightUnitAction e).app X ≫ ((a.im * Complex.I) • 𝟙 X)) ≫ f = _
  rw [Preadditive.add_comp, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Linear.smul_comp,
    Category.id_comp]

/-- The morphism spaces are finite dimensional for `TensorCat.unitLinear` when they are so for the
given linear structure. -/
theorem unitLinear_finite_hom (he : e ≫ e = 𝟙 _) (X Y : C) [Module.Finite ℂ (X ⟶ Y)] :
    @Module.Finite ℂ (X ⟶ Y) _ _ ((unitLinear he).homModule X Y) :=
  finite_of_real_smul_eq inferInstance _ (fun r f => by simp [unitLinear_smul]) inferInstance

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Tensoring from the left is linear for `TensorCat.unitLinear`. -/
theorem whiskerLeft_unitLinear (he : e ≫ e = 𝟙 _) (a : ℂ) (X : C) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ (letI := (unitLinear he).homModule Y Z; a • f) =
      (letI := (unitLinear he).homModule (X ⊗ Y) (X ⊗ Z); a • (X ◁ f)) := by
  rw [unitLinear_smul, unitLinear_smul, rightUnitAction_tensor, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp]

/-- Tensoring from the right is linear for `TensorCat.unitLinear` only if the involution `e` acts on
every object in the same way from both sides. -/
theorem leftUnitAction_eq_of_smul_whiskerRight (he : e ≫ e = 𝟙 _)
    (h : ∀ (a : ℂ) {Y Z : C} (f : Y ⟶ Z) (X : C),
      (letI := (unitLinear he).homModule Y Z; a • f) ▷ X =
        (letI := (unitLinear he).homModule (Y ⊗ X) (Z ⊗ X); a • (f ▷ X))) (X : C) :
    (λ_ X).inv ≫ e ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom := by
  have h1 := h Complex.I (𝟙 (𝟙_ C)) X
  rw [unitLinear_smul, unitLinear_smul, rightUnitAction_tensor, rightUnitAction_unit] at h1
  simp only [Complex.I_re, Complex.ofReal_zero, zero_smul, zero_add, Complex.I_im,
    Complex.ofReal_one, one_mul, Category.comp_id, id_whiskerRight,
    MonoidalLinear.smul_whiskerRight] at h1
  rw [smul_right_injective _ Complex.I_ne_zero h1, id_whiskerLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, rightUnitAction_app]

end TensorCat
