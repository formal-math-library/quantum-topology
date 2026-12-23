import Canon.Lemmas.TensorCat.DoubleDualUnit
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.TensorCat.AdditiveSpherical

/-!
# Pointed categories with a pivotal structure of signs, and the pivotal isomorphism of the unit

Two supports for tests of notions on additive spherical categories.

* `TensorCat.SignedPointed c κ hκ h2`: the pointed category `TensorCat.Pointed c` of a
  bicharacter `c` on an abelian group `G` over a field `k`, as an additive spherical category for
  the pivotal structure of a character `κ` of `G` with values `±1`.  Its objects are the elements
  of `G`, the morphisms between two objects of the same degree are the scalars, and there is only
  the zero morphism between objects of different degrees; the dual of the object of degree `g`
  has degree `-g`, the dual of a morphism is the same scalar, and the pivotal isomorphism of an
  object of degree `g` is the scalar `κ g`.
* `CategoryTheory.PivotalCategoryB.pivotalIso_unit_hom_comp`: in every pivotal category the
  pivotal isomorphism of the unit object is the canonical comparison of the unit object with its
  double dual.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The pointed category of the bicharacter `c` over the field `k` that carries the pivotal
structure of the character `κ` with values `±1`: a copy of `TensorCat.Pointed c`. -/
def SignedPointed {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
    (κ : G → kˣ) (_hκ : ∀ u v, κ (u + v) = κ u * κ v) (_h2 : ∀ g, κ g * κ g = 1) : Type u :=
  Pointed c

namespace SignedPointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}
  {κ : G → kˣ} {hκ : ∀ u v, κ (u + v) = κ u * κ v} {h2 : ∀ g, κ g * κ g = 1}

/-- `SignedPointed c κ hκ h2` is a category, with the structure of `Pointed c`. -/
instance : Category (SignedPointed c κ hκ h2) :=
  inferInstanceAs (Category (Pointed c))

/-- `SignedPointed c κ hκ h2` is a monoidal category, with the structure of `Pointed c`. -/
instance : MonoidalCategory (SignedPointed c κ hκ h2) :=
  inferInstanceAs (MonoidalCategory (Pointed c))

/-- Every object of `SignedPointed c κ hκ h2` has a right dual, as in `Pointed c`. -/
instance : RightRigidCategory (SignedPointed c κ hκ h2) :=
  inferInstanceAs (RightRigidCategory (Pointed c))

/-- `SignedPointed c κ hκ h2` is preadditive, with the structure of `Pointed c`. -/
instance : Preadditive (SignedPointed c κ hκ h2) :=
  inferInstanceAs (Preadditive (Pointed c))

/-- `SignedPointed c κ hκ h2` is `k`-linear, with the structure of `Pointed c`. -/
instance : Linear k (SignedPointed c κ hκ h2) :=
  inferInstanceAs (Linear k (Pointed c))

/-- The tensor product of `SignedPointed c κ hκ h2` is additive in each variable. -/
instance : MonoidalPreadditive (SignedPointed c κ hκ h2) :=
  inferInstanceAs (MonoidalPreadditive (Pointed c))

/-- The tensor product of `SignedPointed c κ hκ h2` is `k`-linear in each variable. -/
instance : MonoidalLinear k (SignedPointed c κ hκ h2) :=
  inferInstanceAs (MonoidalLinear k (Pointed c))

/-- The pivotal structure of the character: the pivotal isomorphism of an object of degree `g`
is the scalar `κ g`. -/
instance : PivotalCategoryB (SignedPointed c κ hκ h2) :=
  Pointed.pivotalOfCharacter κ hκ

/-- The pointed category with the pivotal structure of a character with values `±1` is an
additive spherical category. -/
instance : IsAdditiveSpherical k (SignedPointed c κ hκ h2) :=
  { Pointed.isSpherical_pivotalOfCharacter κ hκ h2 with
    algebraMap_bijective := Pointed.bijective_algebraMap_end _
    finite_hom := Pointed.finite_hom }

/-- The object of degree `g`. -/
def obj (g : G) : SignedPointed c κ hκ h2 :=
  (⟨g⟩ : Pointed c)

/-- The degree of an object. -/
def deg (x : SignedPointed c κ hκ h2) : G :=
  Pointed.deg x

/-- The scalar of a morphism. -/
def scalar {x y : SignedPointed c κ hκ h2} (f : x ⟶ y) : k :=
  Pointed.scalar f

/-- The degree of the object of degree `g`. -/
@[simp] theorem deg_obj (g : G) : deg (obj g : SignedPointed c κ hκ h2) = g :=
  rfl

/-- Morphisms agree when their scalars agree. -/
theorem hom_ext {x y : SignedPointed c κ hκ h2} {f g : x ⟶ y} (h : scalar f = scalar g) :
    f = g :=
  Pointed.hom_ext h

/-- The scalar of an identity is one. -/
@[simp] theorem scalar_id (x : SignedPointed c κ hκ h2) : scalar (𝟙 x) = 1 :=
  rfl

/-- The scalar of a composite is the product of the scalars. -/
@[simp] theorem scalar_comp {x y z : SignedPointed c κ hκ h2} (f : x ⟶ y) (g : y ⟶ z) :
    scalar (f ≫ g) = scalar f * scalar g :=
  rfl

/-- The scalar of the opposite of a morphism. -/
@[simp] theorem scalar_neg {x y : SignedPointed c κ hκ h2} (f : x ⟶ y) :
    scalar (-f) = -scalar f :=
  rfl

/-- A morphism between objects of different degrees has scalar zero. -/
theorem scalar_eq_zero {x y : SignedPointed c κ hκ h2} (f : x ⟶ y) (h : deg x ≠ deg y) :
    scalar f = 0 :=
  Pointed.scalar_eq_zero f h

/-- The dual of an object of degree `g` has degree `-g`. -/
@[simp] theorem deg_rightDual (x : SignedPointed c κ hκ h2) :
    deg (xᘁ : SignedPointed c κ hκ h2) = -deg x :=
  rfl

/-- The dual of a morphism has the same scalar. -/
@[simp] theorem scalar_rightAdjointMate {x y : SignedPointed c κ hκ h2} (f : x ⟶ y) :
    scalar (fᘁ) = scalar f :=
  Pointed.scalar_rightAdjointMate f

/-- The pivotal isomorphism of an object of degree `g` is the scalar `κ g`. -/
@[simp] theorem scalar_pivotalIso_hom (x : SignedPointed c κ hκ h2) :
    scalar (PivotalCategoryB.pivotalIso x).hom = κ (deg x) :=
  rfl

/-- The isomorphism with a given non-zero scalar between two objects of the same degree. -/
def isoOfUnit {x y : SignedPointed c κ hκ h2} (a : kˣ) (h : deg x = deg y) : x ≅ y :=
  Pointed.isoOfUnit a h

/-- The scalar of the isomorphism with a given non-zero scalar. -/
@[simp] theorem scalar_isoOfUnit_hom {x y : SignedPointed c κ hκ h2} (a : kˣ)
    (h : deg x = deg y) : scalar (isoOfUnit a h).hom = a :=
  rfl

/-- Isomorphic objects have the same degree. -/
theorem deg_eq_of_iso {x y : SignedPointed c κ hκ h2} (e : x ≅ y) : deg x = deg y :=
  Pointed.deg_eq_of_iso e

/-- The endomorphisms of every object are the scalars. -/
theorem bijective_algebraMap_end (x : SignedPointed c κ hκ h2) :
    Function.Bijective (algebraMap k (End x)) :=
  Pointed.bijective_algebraMap_end _

end SignedPointed

/-- The pointed category of `ℤ/2` over `ℚ` with the pivotal structure of the sign character:
the pivotal isomorphism of the object of degree `1` is `-1`. -/
abbrev SignPoints : Type :=
  SignedPointed (Pointed.trivialBicharacter ℚ (ZMod 2)) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self

/-- The pointed category of an abelian group `G` over `ℚ` with the pivotal structure of the
trivial character: every pivotal isomorphism is the scalar `1`. -/
abbrev PlainPoints (G : Type) [AddCommGroup G] : Type :=
  SignedPointed (Pointed.trivialBicharacter ℚ G) (fun _ => 1) (fun _ _ => (one_mul 1).symm)
    (fun _ => one_mul 1)

end TensorCat

namespace CategoryTheory

namespace PivotalCategoryB

open MonoidalCategory TensorCat

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pivotal isomorphism of the unit object is inverse to the comparison of the double dual
of the unit object with the unit object. -/
theorem pivotalIso_unit_hom_comp :
    (pivotalIso (𝟙_ C)).hom ≫ (doubleDualUnitIso C).hom = 𝟙 (𝟙_ C) := by
  have hl := doubleDualTensorHom_left_unitality (C := C) (e := unitIsoRightDual) rfl (𝟙_ C)
  have h6 := pivotalIso_naturality (λ_ (𝟙_ C)).hom
  have h5 : ((pivotalIso (𝟙_ C)).hom ≫ (doubleDualUnitIso C).hom) ▷ 𝟙_ C = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [hl, ← Category.assoc, pivotalIso_tensor, tensorHom_def, Category.assoc,
      ← Category.assoc (_ ◁ _), whisker_exchange, Category.assoc, leftUnitor_naturality,
      ← Category.assoc, ← Category.assoc, cancel_mono, ← comp_whiskerRight] at h6
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, Category.id_comp]
    exact h6.symm
  rw [← cancel_epi (ρ_ (𝟙_ C)).hom, ← rightUnitor_naturality, h5, Category.id_comp,
    Category.comp_id]

/-- The pivotal isomorphism of the unit object, followed by the dual of the comparison of the
unit object with its dual, is this comparison. -/
theorem pivotalIso_unit_hom_comp_rightAdjointMate :
    (pivotalIso (𝟙_ C)).hom ≫ (unitIsoRightDual (C := C)).homᘁ =
      (unitIsoRightDual (C := C)).hom := by
  have h2 : (pivotalIso (𝟙_ C)).hom = (doubleDualUnitIso C).inv := by
    rw [← cancel_mono (doubleDualUnitIso C).hom, pivotalIso_unit_hom_comp, Iso.inv_hom_id]
  rw [h2]
  show ((unitIsoRightDual (C := C)).hom ≫ (unitIsoRightDual (C := C)).invᘁ) ≫ _ = _
  rw [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
    Category.comp_id]

end PivotalCategoryB

end CategoryTheory
