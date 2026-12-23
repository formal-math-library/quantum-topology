/-
A linear ribbon category with two isomorphic objects, and a family of linear forms on it that
is compatible with partial traces without being cyclic.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Tactic.Ring

/-!
# The unit object in two colours

For a commutative ring `R`, the category `ModifiedTrace.ColoredUnit R` has two objects, one for
each colour in `Bool`, and every morphism set is `R`, with composition the product.  It is the
one-object linear category `R` with its object doubled.  The tensor product of two objects is
the left one, the tensor product of two morphisms is their product, the unit object is the
colour `false`, every structure morphism is the scalar `1`, the braiding and the duality maps
are the scalar `1`, and each object is its own dual.  So this is a symmetric monoidal
`R`-linear category with duals in which the two objects are distinct and isomorphic.

The point of the example: the family of linear forms `ColoredUnit.form c`, the scalar of an
endomorphism of the object of colour `ε` multiplied by `c ε`, is compatible with the right
partial trace for the trivial twist (`ColoredUnit.form_rightPartialTrace`) and is cyclic on
the endomorphisms of each object, but for `c false ≠ c true` it is not cyclic across the two
objects (`ColoredUnit.form_comp_ne`).  Cyclicity of a trace on an ideal between different
objects is therefore not a consequence of the other conditions.
-/

universe v

namespace ModifiedTrace

open CategoryTheory

/-- The objects of the doubled one-object category: the two colours. -/
structure ColoredUnit (R : Type v) where
  /-- The colour of the object. -/
  color : Bool

namespace ColoredUnit

variable {R : Type v} [CommRing R]

/-- Morphisms between two colours: the scalars. -/
def Hom (_ _ : ColoredUnit R) : Type v := R

/-- The scalar of a morphism. -/
def Hom.val {x y : ColoredUnit R} (f : Hom x y) : R := f

/-- The morphism with a given scalar. -/
def Hom.mk' {x y : ColoredUnit R} (c : R) : Hom x y := c

instance : Category.{v} (ColoredUnit R) where
  Hom := Hom
  id _ := Hom.mk' 1
  comp f g := Hom.mk' (f.val * g.val)
  id_comp f := one_mul f.val
  comp_id f := mul_one f.val
  assoc f g h := mul_assoc f.val g.val h.val

/-- The scalar of a morphism. -/
def scalar {x y : ColoredUnit R} (f : x ⟶ y) : R := Hom.val f

/-- The morphism with a given scalar. -/
def ofScalar {x y : ColoredUnit R} (c : R) : x ⟶ y := Hom.mk' c

/-- Two morphisms with the same scalar are equal. -/
@[ext] theorem hom_ext {x y : ColoredUnit R} {f g : x ⟶ y} (h : scalar f = scalar g) : f = g := h

/-- The scalar of an identity is `1`. -/
@[simp] theorem scalar_id (x : ColoredUnit R) : scalar (𝟙 x) = 1 := rfl

/-- The scalar of a composite is the product of the scalars. -/
@[simp] theorem scalar_comp {x y z : ColoredUnit R} (f : x ⟶ y) (g : y ⟶ z) :
    scalar (f ≫ g) = scalar f * scalar g := rfl

/-- The scalar of the morphism made from a scalar. -/
@[simp] theorem scalar_ofScalar {x y : ColoredUnit R} (c : R) :
    scalar (ofScalar c : x ⟶ y) = c := rfl

/-- The isomorphism between any two objects with a given unit scalar. -/
def isoOfUnit {x y : ColoredUnit R} (c : Rˣ) : x ≅ y where
  hom := ofScalar c
  inv := ofScalar (↑c⁻¹)
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

/-- The scalar of `isoOfUnit`. -/
@[simp] theorem scalar_isoOfUnit_hom {x y : ColoredUnit R} (c : Rˣ) :
    scalar (isoOfUnit c : x ≅ y).hom = c := rfl

/-- The scalar of the inverse of `isoOfUnit`. -/
@[simp] theorem scalar_isoOfUnit_inv {x y : ColoredUnit R} (c : Rˣ) :
    scalar (isoOfUnit c : x ≅ y).inv = ↑c⁻¹ := rfl

instance : MonoidalCategoryStruct (ColoredUnit R) where
  tensorObj x _ := x
  whiskerLeft _ _ _ f := ofScalar (scalar f)
  whiskerRight f _ := ofScalar (scalar f)
  tensorHom f g := ofScalar (scalar f * scalar g)
  tensorUnit := ⟨false⟩
  associator _ _ _ := isoOfUnit 1
  leftUnitor _ := isoOfUnit 1
  rightUnitor _ := isoOfUnit 1

open MonoidalCategory

/-- The tensor product of two objects is the left one. -/
theorem tensorObj_eq (x y : ColoredUnit R) : x ⊗ y = x := rfl

/-- The unit object has the colour `false`. -/
@[simp] theorem color_tensorUnit : (𝟙_ (ColoredUnit R)).color = false := rfl

/-- The scalar of a left whiskering. -/
@[simp] theorem scalar_whiskerLeft (x : ColoredUnit R) {y₁ y₂ : ColoredUnit R} (f : y₁ ⟶ y₂) :
    scalar (x ◁ f) = scalar f := rfl

/-- The scalar of a right whiskering. -/
@[simp] theorem scalar_whiskerRight {x₁ x₂ : ColoredUnit R} (f : x₁ ⟶ x₂) (y : ColoredUnit R) :
    scalar (f ▷ y) = scalar f := rfl

/-- The scalar of a tensor product of morphisms. -/
@[simp] theorem scalar_tensorHom {x₁ y₁ x₂ y₂ : ColoredUnit R} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    scalar (f ⊗ₘ g) = scalar f * scalar g := rfl

/-- The scalar of the associator. -/
@[simp] theorem scalar_associator_hom (x y z : ColoredUnit R) : scalar (α_ x y z).hom = 1 := rfl

/-- The scalar of the inverse associator. -/
@[simp] theorem scalar_associator_inv (x y z : ColoredUnit R) : scalar (α_ x y z).inv = 1 := by
  show ((1 : Rˣ)⁻¹ : Rˣ) = (1 : R)
  simp

/-- The scalar of the left unitor. -/
@[simp] theorem scalar_leftUnitor_hom (x : ColoredUnit R) : scalar (λ_ x).hom = 1 := rfl

/-- The scalar of the inverse left unitor. -/
@[simp] theorem scalar_leftUnitor_inv (x : ColoredUnit R) : scalar (λ_ x).inv = 1 := by
  show ((1 : Rˣ)⁻¹ : Rˣ) = (1 : R)
  simp

/-- The scalar of the right unitor. -/
@[simp] theorem scalar_rightUnitor_hom (x : ColoredUnit R) : scalar (ρ_ x).hom = 1 := rfl

/-- The scalar of the inverse right unitor. -/
@[simp] theorem scalar_rightUnitor_inv (x : ColoredUnit R) : scalar (ρ_ x).inv = 1 := by
  show ((1 : Rˣ)⁻¹ : Rˣ) = (1 : R)
  simp

instance : MonoidalCategory (ColoredUnit R) where
  tensorHom_def f g := hom_ext (by simp)
  id_tensorHom_id x y := hom_ext (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by simp; ring)
  whiskerLeft_id x y := hom_ext (by simp)
  id_whiskerRight x y := hom_ext (by simp)
  associator_naturality f₁ f₂ f₃ := hom_ext (by simp; ring)
  leftUnitor_naturality f := hom_ext (by simp)
  rightUnitor_naturality f := hom_ext (by simp)
  pentagon w x y z := hom_ext (by simp)
  triangle x y := hom_ext (by simp)

instance : BraidedCategory (ColoredUnit R) where
  braiding _ _ := isoOfUnit 1
  braiding_naturality_right x {y z} f := hom_ext (by simp)
  braiding_naturality_left {x y} f z := hom_ext (by simp)
  hexagon_forward x y z := hom_ext (by simp)
  hexagon_reverse x y z := hom_ext (by simp)

/-- The scalar of the braiding. -/
@[simp] theorem scalar_braiding_hom (x y : ColoredUnit R) : scalar (β_ x y).hom = 1 := rfl

/-- The scalar of the inverse braiding. -/
@[simp] theorem scalar_braiding_inv (x y : ColoredUnit R) : scalar (β_ x y).inv = 1 := by
  show ((1 : Rˣ)⁻¹ : Rˣ) = (1 : R)
  simp

instance (x : ColoredUnit R) : ExactPairing x x where
  coevaluation' := ofScalar 1
  evaluation' := ofScalar 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

instance : RightRigidCategory (ColoredUnit R) where
  rightDual x := { rightDual := x }

/-- Every object is its own dual. -/
theorem rightDual_eq (x : ColoredUnit R) : (xᘁ : ColoredUnit R) = x := rfl

/-- The scalar of the coevaluation. -/
@[simp] theorem scalar_coevaluation (x : ColoredUnit R) : scalar (η_ x xᘁ) = 1 := rfl

/-- The scalar of the evaluation. -/
@[simp] theorem scalar_evaluation (x : ColoredUnit R) : scalar (ε_ x xᘁ) = 1 := rfl

/-! ### The linear structure -/

/-- The morphisms between two objects form an abelian group, that of the scalars. -/
instance homAddCommGroup (x y : ColoredUnit R) : AddCommGroup (x ⟶ y) :=
  inferInstanceAs (AddCommGroup R)

/-- The morphisms between two objects form a module over the scalars. -/
instance homModule (x y : ColoredUnit R) : Module R (x ⟶ y) :=
  inferInstanceAs (Module R R)

/-- The scalar of a sum. -/
@[simp] theorem scalar_add {x y : ColoredUnit R} (f g : x ⟶ y) :
    scalar (f + g) = scalar f + scalar g := rfl

/-- The scalar of the zero morphism. -/
@[simp] theorem scalar_zero (x y : ColoredUnit R) : scalar (0 : x ⟶ y) = 0 := rfl

/-- The scalar of a scalar multiple. -/
@[simp] theorem scalar_smul {x y : ColoredUnit R} (r : R) (f : x ⟶ y) :
    scalar (r • f) = r * scalar f := rfl

instance preadditive : Preadditive (ColoredUnit R) where
  homGroup x y := homAddCommGroup x y
  add_comp x y z f g h := hom_ext (by simp [add_mul])
  comp_add x y z f g h := hom_ext (by simp [mul_add])

instance linear : Linear R (ColoredUnit R) where
  homModule x y := homModule x y
  smul_comp x y z r f g := hom_ext (by simp [mul_assoc])
  comp_smul x y z f r g := hom_ext (by simp [mul_left_comm])

instance : MonoidalPreadditive (ColoredUnit R) where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add f g := hom_ext (by simp)
  add_whiskerRight f g := hom_ext (by simp)

instance : MonoidalLinear R (ColoredUnit R) where
  whiskerLeft_smul X _ _ r f := hom_ext (by simp)
  smul_whiskerRight r _ _ f X := hom_ext (by simp)

/-- The scalar of a morphism, as a linear form. -/
def scalarLinear (x y : ColoredUnit R) : (x ⟶ y) →ₗ[R] R where
  toFun := scalar
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `scalarLinear`. -/
@[simp] theorem scalarLinear_apply {x y : ColoredUnit R} (f : x ⟶ y) :
    scalarLinear x y f = scalar f := rfl

/-- Every endomorphism is its scalar times the identity. -/
theorem eq_scalar_smul_id {x : ColoredUnit R} (f : x ⟶ x) : f = scalar f • 𝟙 x :=
  hom_ext (by simp)

omit [CommRing R] in
/-- The two objects are distinct. -/
theorem mk_false_ne_mk_true : (⟨false⟩ : ColoredUnit R) ≠ ⟨true⟩ := by
  intro h
  exact Bool.false_ne_true (congrArg ColoredUnit.color h)

/-- Any two objects are isomorphic. -/
theorem nonempty_iso (x y : ColoredUnit R) : Nonempty (x ≅ y) := ⟨isoOfUnit 1⟩

/-! ### The trivial twist and its partial traces -/

/-- The identity is a twist of this symmetric category. -/
theorem isTwist_refl : TensorCat.IsTwist (Iso.refl (𝟭 (ColoredUnit R))) := by
  intro x y
  apply hom_ext
  simp

/-- The identity is a ribbon structure of this category. -/
theorem isRibbon_refl : TensorCat.IsRibbon (Iso.refl (𝟭 (ColoredUnit R))) :=
  ⟨isTwist_refl, fun x => by
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
    exact rightAdjointMate_id⟩

/-- For the trivial twist, the right partial trace of the trace calculus for two-sided duals
does not change the scalar of a morphism. -/
theorem scalar_rightPartialTrace {v v' : ColoredUnit R} (w : ColoredUnit R)
    (f : v ⊗ w ⟶ v' ⊗ w) :
    scalar (@Pivotal.rightPartialTrace _ _ _ w wᘁ _
      (TensorCat.twistedPairing (Iso.refl _) w) v v' f) = scalar f := by
  dsimp only [Pivotal.rightPartialTrace]
  rw [Pivotal.twistedSwap_evaluation]
  simp [Pivotal.swapEvaluation]

/-! ### A family of linear forms that is not cyclic -/

/-- The linear form on the endomorphisms of an object `x`: the scalar of the endomorphism
times the weight `c` of the colour of `x`. -/
def form (c : Bool → R) (x : ColoredUnit R) : (x ⟶ x) →ₗ[R] R :=
  c x.color • scalarLinear x x

/-- The value of `form`. -/
@[simp] theorem form_apply (c : Bool → R) (x : ColoredUnit R) (f : x ⟶ x) :
    form c x f = c x.color * scalar f := rfl

/-- The forms are cyclic on the endomorphisms of each object. -/
theorem form_comp_comm (c : Bool → R) (x : ColoredUnit R) (f g : x ⟶ x) :
    form c x (f ≫ g) = form c x (g ≫ f) := by
  simp [mul_comm]

/-- The forms take the same value on an endomorphism of `v ⊗ w` and on its right partial trace
over `w`, for the trivial twist. -/
theorem form_rightPartialTrace (c : Bool → R) (v w : ColoredUnit R) (f : v ⊗ w ⟶ v ⊗ w) :
    form c (v ⊗ w) f = form c v (@Pivotal.rightPartialTrace _ _ _ w wᘁ _
      (TensorCat.twistedPairing (Iso.refl _) w) v v f) := by
  rw [form_apply, form_apply, scalar_rightPartialTrace]
  rfl

/-- If the two colours have the same weight, the forms are cyclic across objects. -/
theorem form_comp_comm_of_eq (c : Bool → R) (h : c false = c true) {x y : ColoredUnit R}
    (f : x ⟶ y) (g : y ⟶ x) : form c x (f ≫ g) = form c y (g ≫ f) := by
  have hc : c x.color = c y.color := by
    cases hx : x.color <;> cases hy : y.color <;> simp [h]
  simp [hc, mul_comm]

/-- If the two colours have different weights, the forms are not cyclic across the two
objects: the two composites of the isomorphisms with scalar `1` between them have different
values. -/
theorem form_comp_ne (c : Bool → R) (h : c false ≠ c true) :
    form c ⟨false⟩ ((ofScalar 1 : (⟨false⟩ : ColoredUnit R) ⟶ ⟨true⟩) ≫ ofScalar 1) ≠
      form c ⟨true⟩ ((ofScalar 1 : (⟨true⟩ : ColoredUnit R) ⟶ ⟨false⟩) ≫ ofScalar 1) := by
  simpa using h

end ColoredUnit

end ModifiedTrace
