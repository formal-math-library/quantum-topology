import Canon.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Pivotal structures on the pointed category of a group

A pivotal structure on the skeletal pointed category `TensorCat.PointedSkel k A` of a group `A`
is given by the scalars `t(a)` of the pivotal isomorphisms of its objects, which form a character
of `A`. This file gives the pivotal structure of a character and, for an arbitrary pivotal
structure, the rules for these scalars and the dimension of an object, `t(a)⁻¹`.

## Main definitions and results

* `TensorCat.PointedSkel.charPivotal χ`: the pivotal structure of the character `χ`.
* `TensorCat.PointedSkel.pivotalIso_hom_val_tensor`: the scalars are multiplicative;
  `TensorCat.PointedSkel.pivotalChar`: the scalars as a multiplicative map on the labels.
* `TensorCat.PointedSkel.isSpherical_iff`: the structure is spherical exactly when the scalars
  square to `1`.
* `TensorCat.PointedSkel.scalarDim_eq`: the dimension of an object is the scalar of the inverse
  of its pivotal isomorphism.
-/

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory PivotalCategoryB

universe w u

section Ring

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- The pivotal structure of the pointed category of a group `A` given by a character
`χ : A →* kˣ`: the pivotal isomorphism of the object `a` is the scalar `χ a`. -/
@[reducible] def charPivotal (χ : A →* kˣ) : PivotalCategoryB (PointedSkel k A) where
  pivotalIso X := scalarIso (inv_inv X.as).symm (χ X.as)
  pivotalIso_naturality {X Y} f := hom_ext (by
    by_cases h : X.as = Y.as
    · simp [h, mul_comm]
    · simp [val_eq_zero f h])
  pivotalIso_tensor X Y := hom_ext (by simp [doubleDualTensorHom])

/-- The scalar of the pivotal isomorphism of an object, for the pivotal structure of a
character, is the value of the character at its label. -/
theorem charPivotal_hom_val (χ : A →* kˣ) (X : PointedSkel k A) :
    ((charPivotal χ).pivotalIso X).hom.1 = χ X.as :=
  rfl

/-- The scalar of the inverse of the pivotal isomorphism of an object, for the pivotal
structure of a character, is the inverse of the value of the character at its label. -/
theorem charPivotal_inv_val (χ : A →* kˣ) (X : PointedSkel k A) :
    ((charPivotal χ).pivotalIso X).inv.1 = ((χ X.as)⁻¹ : kˣ) :=
  rfl

variable [PivotalCategoryB (PointedSkel k A)]

/-- The scalars of the pivotal isomorphism of an object and of its inverse are inverse to each
other. -/
theorem pivotalIso_hom_val_mul_inv_val (X : PointedSkel k A) :
    (pivotalIso X).hom.1 * (pivotalIso X).inv.1 = 1 :=
  congrArg Subtype.val (pivotalIso X).hom_inv_id

/-- The scalars of the pivotal isomorphisms are multiplicative. -/
theorem pivotalIso_hom_val_tensor (X Y : PointedSkel k A) :
    (pivotalIso (X ⊗ Y)).hom.1 = (pivotalIso X).hom.1 * (pivotalIso Y).hom.1 := by
  have h := congrArg Subtype.val (pivotalIso_tensor X Y)
  simpa [doubleDualTensorHom] using h

/-- The scalars of the inverses of the pivotal isomorphisms are multiplicative. -/
theorem pivotalIso_inv_val_tensor (X Y : PointedSkel k A) :
    (pivotalIso (X ⊗ Y)).inv.1 = (pivotalIso X).inv.1 * (pivotalIso Y).inv.1 := by
  have h1 := pivotalIso_hom_val_mul_inv_val (X ⊗ Y)
  have h2 := pivotalIso_hom_val_mul_inv_val X
  have h3 := pivotalIso_hom_val_mul_inv_val Y
  rw [pivotalIso_hom_val_tensor] at h1
  calc (pivotalIso (X ⊗ Y)).inv.1
      = ((pivotalIso X).hom.1 * (pivotalIso X).inv.1) *
          ((pivotalIso Y).hom.1 * (pivotalIso Y).inv.1) * (pivotalIso (X ⊗ Y)).inv.1 := by
        rw [h2, h3, one_mul, one_mul]
    _ = ((pivotalIso X).hom.1 * (pivotalIso Y).hom.1 * (pivotalIso (X ⊗ Y)).inv.1) *
          ((pivotalIso X).inv.1 * (pivotalIso Y).inv.1) := by ring
    _ = (pivotalIso X).inv.1 * (pivotalIso Y).inv.1 := by rw [h1, one_mul]

/-- Objects with the same label have pivotal isomorphisms with the same scalar. -/
theorem pivotalIso_hom_val_congr {X Y : PointedSkel k A} (h : X.as = Y.as) :
    (pivotalIso X).hom.1 = (pivotalIso Y).hom.1 := by
  have h' := congrArg Subtype.val (pivotalIso_naturality (ofScalar h (1 : k)))
  simpa using h'.symm

/-- The pivotal isomorphism of the unit object has scalar `1`. -/
theorem pivotalIso_hom_val_unit : (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 = 1 := by
  have h1 := pivotalIso_hom_val_tensor (𝟙_ (PointedSkel k A)) (𝟙_ (PointedSkel k A))
  rw [pivotalIso_hom_val_congr (X := 𝟙_ (PointedSkel k A) ⊗ 𝟙_ (PointedSkel k A))
    (Y := 𝟙_ (PointedSkel k A)) (mul_one _)] at h1
  have h2 := pivotalIso_hom_val_mul_inv_val (𝟙_ (PointedSkel k A))
  calc (pivotalIso (𝟙_ (PointedSkel k A))).hom.1
      = (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 * (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 *
          (pivotalIso (𝟙_ (PointedSkel k A))).inv.1 := by rw [mul_assoc, h2, mul_one]
    _ = 1 := by rw [← h1, h2]

/-- The inverse of the pivotal isomorphism of the unit object has scalar `1`. -/
theorem pivotalIso_inv_val_unit : (pivotalIso (𝟙_ (PointedSkel k A))).inv.1 = 1 := by
  have h := pivotalIso_hom_val_mul_inv_val (𝟙_ (PointedSkel k A))
  rwa [pivotalIso_hom_val_unit, one_mul] at h

/-- The left trace of a scalar `f` at an object of the pointed category is `f` times the scalar
of the inverse of the pivotal isomorphism. -/
theorem leftTrace_val {X : PointedSkel k A} (f : X ⟶ X) :
    (leftTrace f).1 = (pivotalIso X).inv.1 * f.1 := by
  simp [leftTrace]

/-- The right trace of a scalar `f` at an object of the pointed category is `f` times the
scalar of the pivotal isomorphism. -/
theorem rightTrace_val {X : PointedSkel k A} (f : X ⟶ X) :
    (rightTrace f).1 = (pivotalIso X).hom.1 * f.1 := by
  simp [rightTrace, mul_comm]

/-- A pivotal structure on the pointed category is spherical exactly when the scalar of every
pivotal isomorphism squares to `1`. -/
theorem isSpherical_iff :
    IsSpherical (PointedSkel k A) ↔
      ∀ X : PointedSkel k A, (pivotalIso X).hom.1 * (pivotalIso X).hom.1 = 1 := by
  constructor
  · intro h X
    have h' := congrArg Subtype.val (h.leftTrace_eq_rightTrace (𝟙 X))
    rw [leftTrace_val, rightTrace_val, id_val, mul_one, mul_one] at h'
    have h'' := pivotalIso_hom_val_mul_inv_val X
    rwa [h'] at h''
  · intro h
    refine ⟨fun {X} f => hom_ext ?_⟩
    rw [leftTrace_val, rightTrace_val]
    have h' : (pivotalIso X).inv.1 = (pivotalIso X).hom.1 := by
      calc (pivotalIso X).inv.1
          = (pivotalIso X).hom.1 * (pivotalIso X).hom.1 * (pivotalIso X).inv.1 := by
            rw [h X, one_mul]
        _ = (pivotalIso X).hom.1 := by rw [mul_assoc, pivotalIso_hom_val_mul_inv_val, mul_one]
    rw [h']

variable (k A) in
/-- The scalars of the pivotal isomorphisms of the objects of the pointed category, as a
multiplicative map on the group of labels. -/
def pivotalChar : A →* k where
  toFun g := (pivotalIso (⟨g⟩ : PointedSkel k A)).hom.1
  map_one' := pivotalIso_hom_val_unit
  map_mul' g h := pivotalIso_hom_val_tensor ⟨g⟩ ⟨h⟩

/-- The scalar of the pivotal isomorphism of an object is the value of the character of the
pivotal structure at its label. -/
theorem pivotalIso_hom_val_eq (X : PointedSkel k A) :
    (pivotalIso X).hom.1 = pivotalChar k A X.as :=
  rfl

/-- For a spherical pivotal structure the character of the pivotal structure squares to `1`. -/
theorem pivotalChar_mul_self [IsSpherical (PointedSkel k A)] (g : A) :
    pivotalChar k A g * pivotalChar k A g = 1 :=
  isSpherical_iff.1 inferInstance ⟨g⟩

end Ring

section Field

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- Over a field, the dimension of an object of the pointed category is the scalar of the
inverse of its pivotal isomorphism. -/
theorem scalarDim_eq (X : PointedSkel k A) : scalarDim k X = (pivotalIso X).inv.1 := by
  have h : dim X = (pivotalIso X).inv.1 • 𝟙 (𝟙_ (PointedSkel k A)) :=
    hom_ext (by simp [dim, leftTrace])
  unfold scalarDim
  rw [h]
  exact endScalar_smul_id k (id_ne_zero _) _

/-- Over a field, the dimension of an object of the pointed category is the inverse of the
value of the character of the pivotal structure at its label. -/
theorem scalarDim_eq_inv (X : PointedSkel k A) : scalarDim k X = (pivotalChar k A X.as)⁻¹ := by
  rw [scalarDim_eq]
  exact eq_inv_of_mul_eq_one_right (pivotalIso_hom_val_mul_inv_val X)

/-- Over a field, the character of the pivotal structure does not vanish. -/
theorem pivotalChar_ne_zero (g : A) : pivotalChar k A g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (pivotalIso_hom_val_mul_inv_val (⟨g⟩ : PointedSkel k A))

end Field

end PointedSkel

end TensorCat
