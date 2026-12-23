import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The pointed braided category of a bicharacter

For an abelian group `G`, a commutative ring `R` and a bicharacter `b : G × G → Rˣ`, the
category `Pointed b` has the elements of `G` as objects, morphisms `x ⟶ y` the scalars in `R`
(only `0` unless `x = y`), tensor product the group law with trivial associator, braiding
`c_{x,y} = b(x,y)` and duals `x^* = -x`.  It is the full subcategory of simple objects of the
pointed braided fusion category attached to `b`, small enough for every structure morphism
to be an explicit scalar, and serves as a test object for notions on braided categories with
duals.
-/

universe v u

namespace TensorCat

open CategoryTheory

/-- A bicharacter on an additive abelian group with values in the units of a commutative
ring: a map multiplicative in each variable. -/
structure Bicharacter (G : Type u) (R : Type v) [AddCommGroup G] [CommRing R] where
  /-- The pairing. -/
  toFun : G → G → Rˣ
  /-- Multiplicativity in the first variable. -/
  map_add_left : ∀ x y z, toFun (x + y) z = toFun x z * toFun y z
  /-- Multiplicativity in the second variable. -/
  map_add_right : ∀ x y z, toFun x (y + z) = toFun x y * toFun x z

/-- The objects of the pointed category of a bicharacter on `G`: the elements of `G`. -/
structure Pointed {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) where
  /-- The group element. -/
  deg : G

namespace Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- Morphisms of the pointed category: scalars, zero unless source and target agree. -/
def Hom (x y : Pointed b) : Type v := {c : R // x.deg ≠ y.deg → c = 0}

/-- The scalar of a morphism. -/
def Hom.val {x y : Pointed b} (f : Hom x y) : R := Subtype.val f

/-- A morphism from a scalar, between objects of equal degree. -/
def Hom.mk' {x y : Pointed b} (c : R) (h : x.deg = y.deg) : Hom x y := ⟨c, fun h' => absurd h h'⟩

theorem Hom.ext' {x y : Pointed b} {f g : Hom x y} (h : f.val = g.val) : f = g := Subtype.ext h

theorem Hom.eq_zero_of_ne {x y : Pointed b} (f : Hom x y) (h : x.deg ≠ y.deg) : f.val = 0 :=
  f.2 h

instance : Category.{v} (Pointed b) where
  Hom := Hom
  id x := Hom.mk' 1 rfl
  comp {x y z} f g := ⟨f.val * g.val, fun h => by
    by_cases hxy : x.deg = y.deg
    · rw [g.eq_zero_of_ne (hxy ▸ h), mul_zero]
    · rw [f.eq_zero_of_ne hxy, zero_mul]⟩
  id_comp f := Hom.ext' (one_mul _)
  comp_id f := Hom.ext' (mul_one _)
  assoc f g h := Hom.ext' (mul_assoc _ _ _)

/-- The scalar of a morphism of the pointed category. -/
def scalar {x y : Pointed b} (f : x ⟶ y) : R := Hom.val f

@[ext] theorem hom_ext {x y : Pointed b} {f g : x ⟶ y} (h : scalar f = scalar g) : f = g :=
  Hom.ext' h

@[simp] theorem scalar_id (x : Pointed b) : scalar (𝟙 x) = 1 := rfl

@[simp] theorem scalar_comp {x y z : Pointed b} (f : x ⟶ y) (g : y ⟶ z) :
    scalar (f ≫ g) = scalar f * scalar g := rfl

theorem scalar_eq_zero {x y : Pointed b} (f : x ⟶ y) (h : x.deg ≠ y.deg) : scalar f = 0 :=
  Hom.eq_zero_of_ne f h

/-- The morphism with a given scalar between objects of equal degree. -/
def ofScalar {x y : Pointed b} (c : R) (h : x.deg = y.deg) : x ⟶ y := Hom.mk' c h

@[simp] theorem scalar_ofScalar {x y : Pointed b} (c : R) (h : x.deg = y.deg) :
    scalar (ofScalar c h : x ⟶ y) = c := rfl

/-- The isomorphism with a given unit scalar between objects of equal degree. -/
def isoOfUnit {x y : Pointed b} (c : Rˣ) (h : x.deg = y.deg) : x ≅ y where
  hom := ofScalar c h
  inv := ofScalar (↑c⁻¹) h.symm
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

@[simp] theorem scalar_isoOfUnit_hom {x y : Pointed b} (c : Rˣ) (h : x.deg = y.deg) :
    scalar (isoOfUnit c h : x ≅ y).hom = c := rfl

@[simp] theorem scalar_isoOfUnit_inv {x y : Pointed b} (c : Rˣ) (h : x.deg = y.deg) :
    scalar (isoOfUnit c h : x ≅ y).inv = ↑c⁻¹ := rfl

instance : MonoidalCategoryStruct (Pointed b) where
  tensorObj x y := ⟨x.deg + y.deg⟩
  whiskerLeft x {y₁ y₂} f := ⟨scalar f, fun h => scalar_eq_zero f fun h' => h (by
    show x.deg + y₁.deg = x.deg + y₂.deg
    rw [h'])⟩
  whiskerRight {x₁ x₂} f y := ⟨scalar f, fun h => scalar_eq_zero f fun h' => h (by
    show x₁.deg + y.deg = x₂.deg + y.deg
    rw [h'])⟩
  tensorHom {x₁ y₁ x₂ y₂} f g := ⟨scalar f * scalar g, fun h => by
    by_cases h₁ : x₁.deg = y₁.deg
    · by_cases h₂ : x₂.deg = y₂.deg
      · exact absurd (show x₁.deg + x₂.deg = y₁.deg + y₂.deg by rw [h₁, h₂]) h
      · rw [scalar_eq_zero g h₂, mul_zero]
    · rw [scalar_eq_zero f h₁, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator x y z := isoOfUnit 1 (add_assoc _ _ _)
  leftUnitor x := isoOfUnit 1 (zero_add _)
  rightUnitor x := isoOfUnit 1 (add_zero _)

open MonoidalCategory

@[simp] theorem deg_tensorObj (x y : Pointed b) : (x ⊗ y).deg = x.deg + y.deg := rfl

@[simp] theorem deg_tensorUnit : (𝟙_ (Pointed b)).deg = 0 := rfl

@[simp] theorem scalar_whiskerLeft (x : Pointed b) {y₁ y₂ : Pointed b} (f : y₁ ⟶ y₂) :
    scalar (x ◁ f) = scalar f := rfl

@[simp] theorem scalar_whiskerRight {x₁ x₂ : Pointed b} (f : x₁ ⟶ x₂) (y : Pointed b) :
    scalar (f ▷ y) = scalar f := rfl

@[simp] theorem scalar_tensorHom {x₁ y₁ x₂ y₂ : Pointed b} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    scalar (f ⊗ₘ g) = scalar f * scalar g := rfl

@[simp] theorem scalar_associator_hom (x y z : Pointed b) : scalar (α_ x y z).hom = 1 := rfl

@[simp] theorem scalar_associator_inv (x y z : Pointed b) : scalar (α_ x y z).inv = 1 := by
  show ((1 : Rˣ)⁻¹ : Rˣ) = (1 : R)
  simp

@[simp] theorem scalar_leftUnitor_hom (x : Pointed b) : scalar (λ_ x).hom = 1 := rfl

@[simp] theorem scalar_leftUnitor_inv (x : Pointed b) : scalar (λ_ x).inv = 1 := by
  show ((1 : Rˣ)⁻¹ : Rˣ) = (1 : R)
  simp

@[simp] theorem scalar_rightUnitor_hom (x : Pointed b) : scalar (ρ_ x).hom = 1 := rfl

@[simp] theorem scalar_rightUnitor_inv (x : Pointed b) : scalar (ρ_ x).inv = 1 := by
  show ((1 : Rˣ)⁻¹ : Rˣ) = (1 : R)
  simp

instance : MonoidalCategory (Pointed b) where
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

theorem Bicharacter.zero_left (b : Bicharacter G R) (y : G) : b.toFun 0 y = 1 := by
  have h := b.map_add_left 0 0 y
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

theorem Bicharacter.zero_right (b : Bicharacter G R) (x : G) : b.toFun x 0 = 1 := by
  have h := b.map_add_right x 0 0
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

instance : BraidedCategory (Pointed b) where
  braiding x y := isoOfUnit (b.toFun x.deg y.deg) (add_comm _ _)
  braiding_naturality_right x {y z} f := hom_ext (by
    by_cases h : y.deg = z.deg
    · simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_isoOfUnit_hom]
      rw [h, mul_comm]
    · simp [scalar_eq_zero f h])
  braiding_naturality_left {x y} f z := hom_ext (by
    by_cases h : x.deg = y.deg
    · simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_isoOfUnit_hom]
      rw [h, mul_comm]
    · simp [scalar_eq_zero f h])
  hexagon_forward x y z := hom_ext (by
    simp only [scalar_comp, scalar_associator_hom, scalar_isoOfUnit_hom, scalar_whiskerLeft,
      scalar_whiskerRight, deg_tensorObj, b.map_add_right, Units.val_mul]
    ring)
  hexagon_reverse x y z := hom_ext (by
    simp only [scalar_comp, scalar_associator_inv, scalar_isoOfUnit_hom, scalar_whiskerLeft,
      scalar_whiskerRight, deg_tensorObj, b.map_add_left, Units.val_mul]
    ring)

@[simp] theorem scalar_braiding_hom (x y : Pointed b) :
    scalar (β_ x y).hom = b.toFun x.deg y.deg := rfl

@[simp] theorem scalar_braiding_inv (x y : Pointed b) :
    scalar (β_ x y).inv = ↑(b.toFun x.deg y.deg)⁻¹ := rfl

instance (x : Pointed b) : ExactPairing x (⟨-x.deg⟩ : Pointed b) where
  coevaluation' := ofScalar 1 (by simp)
  evaluation' := ofScalar 1 (by simp)
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

instance : RightRigidCategory (Pointed b) where
  rightDual x := { rightDual := ⟨-x.deg⟩ }

@[simp] theorem deg_rightDual (x : Pointed b) : (xᘁ : Pointed b).deg = -x.deg := rfl

@[simp] theorem scalar_coevaluation (x : Pointed b) : scalar (η_ x xᘁ) = 1 := rfl

@[simp] theorem scalar_evaluation (x : Pointed b) : scalar (ε_ x xᘁ) = 1 := rfl

/-- The natural automorphism of the identity functor of the pointed category whose component
at the object `x` is the unit scalar `t x`. -/
def autOfUnits (t : G → Rˣ) : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b) :=
  NatIso.ofComponents (fun x => isoOfUnit (t x.deg) rfl) (fun {x y} f => hom_ext (by
    by_cases h : x.deg = y.deg
    · simp only [Functor.id_map, scalar_comp, scalar_isoOfUnit_hom]
      rw [h, mul_comm]
    · simp [scalar_eq_zero f h]))

@[simp] theorem scalar_autOfUnits_hom_app (t : G → Rˣ) (x : Pointed b) :
    scalar ((autOfUnits t).hom.app x) = t x.deg := rfl

@[simp] theorem scalar_autOfUnits_inv_app (t : G → Rˣ) (x : Pointed b) :
    scalar ((autOfUnits t).inv.app x) = ↑(t x.deg)⁻¹ := rfl

/-! ### Examples on `ℤ/3` and `ℤ/2` over `ℤ/7`

The bicharacter `b(x, y) = 2^(xy)` on `ℤ/3` with values in `(ℤ/7)ˣ`: `2` is a primitive cube
root of unity modulo `7`.  Its pointed category is not symmetric, `b(1, 1)^2 = 4`, and every
equation between its morphisms is decided by evaluation. -/

section Examples

/-- The number `7` is prime, so that `ℤ/7` is a field. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

/-- The unit `2` of `ℤ/7`, a primitive cube root of unity. -/
def cubeRootSeven : (ZMod 7)ˣ :=
  ⟨2, 4, by decide, by decide⟩

/-- The bicharacter `b(x, y) = 2 ^ (x y)` on `ℤ/3` with values in `(ℤ/7)ˣ`. -/
def bicharThree : Bicharacter (ZMod 3) (ZMod 7) where
  toFun x y := cubeRootSeven ^ (x.val * y.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The twist of the quadratic form of `bicharThree`: `θ_x = b(x, x)`. -/
def twistThree : 𝟭 (Pointed bicharThree) ≅ 𝟭 (Pointed bicharThree) :=
  autOfUnits fun x => bicharThree.toFun x x

/-- The trivial bicharacter on `ℤ/3` with values in `(ℤ/7)ˣ`. -/
def bicharOne : Bicharacter (ZMod 3) (ZMod 7) where
  toFun _ _ := 1
  map_add_left := by decide
  map_add_right := by decide

/-- The twist of the quadratic form of `bicharThree` multiplied by the character `2 ^ x`:
`θ_x = b(x, x) 2 ^ x`. -/
def charTwistThree : 𝟭 (Pointed bicharThree) ≅ 𝟭 (Pointed bicharThree) :=
  autOfUnits fun x => bicharThree.toFun x x * cubeRootSeven ^ x.val

/-- The trivial bicharacter on `ℤ/2` with values in `(ℤ/7)ˣ`. -/
def bicharTwo : Bicharacter (ZMod 2) (ZMod 7) where
  toFun _ _ := 1
  map_add_left := by decide
  map_add_right := by decide

/-- The twist by the sign on the pointed category of `bicharTwo`: `θ_0 = 1`, `θ_1 = -1`. -/
def signTwistTwo : 𝟭 (Pointed bicharTwo) ≅ 𝟭 (Pointed bicharTwo) :=
  autOfUnits fun x => (-1) ^ x.val

end Examples

end Pointed

end TensorCat
