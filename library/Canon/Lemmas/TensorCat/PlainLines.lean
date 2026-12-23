import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.SphericalExamples

/-!
# Graded lines over the rationals with the identity pivotal structure

`TensorCat.PlainLines G` has the elements of an additive abelian group `G` as objects, the
rational numbers as morphisms from `g` to `g` and only the zero morphism between different
elements; the tensor product is the sum in `G`.  It is a copy of the pointed category
`TensorCat.Pointed` of the trivial bicharacter of `G` over `ℚ`, with the pivotal structure of the
trivial character: the pivotal isomorphism of every object is the scalar `1`.  Every object is
simple and has dimension `1`, and the category is spherical.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The category of `G`-graded `ℚ`-lines that carries the identity pivotal structure: a copy of
the pointed category of the trivial bicharacter of `G` over `ℚ`. -/
def PlainLines (G : Type) [AddCommGroup G] : Type :=
  Pointed (Pointed.trivialBicharacter ℚ G)

namespace PlainLines

variable {G : Type} [AddCommGroup G]

/-- The category structure of the pointed category of the trivial bicharacter. -/
instance : Category (PlainLines G) :=
  inferInstanceAs (Category (Pointed (Pointed.trivialBicharacter ℚ G)))

/-- The monoidal structure of the pointed category of the trivial bicharacter. -/
instance : MonoidalCategory (PlainLines G) :=
  inferInstanceAs (MonoidalCategory (Pointed (Pointed.trivialBicharacter ℚ G)))

/-- The right duals of the pointed category of the trivial bicharacter. -/
instance : RightRigidCategory (PlainLines G) :=
  inferInstanceAs (RightRigidCategory (Pointed (Pointed.trivialBicharacter ℚ G)))

/-- The addition of morphisms of the pointed category of the trivial bicharacter. -/
instance : Preadditive (PlainLines G) :=
  inferInstanceAs (Preadditive (Pointed (Pointed.trivialBicharacter ℚ G)))

/-- The `ℚ`-linear structure of the pointed category of the trivial bicharacter. -/
instance : Linear ℚ (PlainLines G) :=
  inferInstanceAs (Linear ℚ (Pointed (Pointed.trivialBicharacter ℚ G)))

/-- The tensor product of morphisms is additive in each variable. -/
instance : MonoidalPreadditive (PlainLines G) :=
  inferInstanceAs (MonoidalPreadditive (Pointed (Pointed.trivialBicharacter ℚ G)))

/-- The tensor product of morphisms is `ℚ`-linear in each variable. -/
instance : MonoidalLinear ℚ (PlainLines G) :=
  inferInstanceAs (MonoidalLinear ℚ (Pointed (Pointed.trivialBicharacter ℚ G)))

/-- The identity pivotal structure: the pivotal isomorphism of every object is the scalar `1`. -/
instance : PivotalCategoryB (PlainLines G) :=
  Pointed.pivotalOfCharacter (fun _ => 1) (fun _ _ => (one_mul 1).symm)

/-- The object of degree `g`. -/
def obj (g : G) : PlainLines G :=
  (⟨g⟩ : Pointed (Pointed.trivialBicharacter ℚ G))

/-- The degree of an object. -/
def deg (x : PlainLines G) : G :=
  Pointed.deg x

/-- The degree of the object of degree `g` is `g`. -/
@[simp] theorem deg_obj (g : G) : deg (obj g) = g :=
  rfl

/-- An object is the object of its degree. -/
theorem obj_deg (x : PlainLines G) : obj (deg x) = x :=
  rfl

/-- Objects of the same degree are equal. -/
theorem ext {x y : PlainLines G} (h : deg x = deg y) : x = y := by
  rw [← obj_deg x, ← obj_deg y, h]

/-- The unit object has degree `0`. -/
theorem deg_tensorUnit : deg (𝟙_ (PlainLines G)) = 0 :=
  rfl

/-- The degree of a tensor product is the sum of the degrees. -/
theorem deg_tensorObj (x y : PlainLines G) : deg (x ⊗ y) = deg x + deg y :=
  rfl

/-- The dual of a line of degree `g` has degree `-g`. -/
theorem deg_rightDual (x : PlainLines G) : deg (xᘁ : PlainLines G) = -deg x :=
  rfl

/-- Isomorphic graded lines have the same degree. -/
theorem deg_eq_of_iso {x y : PlainLines G} (e : x ≅ y) : deg x = deg y :=
  Pointed.deg_eq_of_iso (b := Pointed.trivialBicharacter ℚ G) e

/-- A dual of a line of degree `g`, with any exact pairing, has degree `-g`. -/
theorem deg_eq_neg_of_exactPairing (x y : PlainLines G) [ExactPairing x y] : deg y = -deg x := by
  rw [← deg_rightDual x]
  exact deg_eq_of_iso
    (rightDualIso (X := x) (Y₁ := y) (Y₂ := (xᘁ : PlainLines G)) inferInstance inferInstance)

/-- Every graded line is a simple object. -/
instance simple (x : PlainLines G) : Simple x :=
  Pointed.simple (b := Pointed.trivialBicharacter ℚ G) x

/-- The graded lines with the identity pivotal structure form a spherical category. -/
theorem isSpherical : IsSpherical (PlainLines G) :=
  Pointed.isSpherical_pivotalOfCharacter (fun _ => 1) (fun _ _ => (one_mul 1).symm)
    (fun _ => one_mul 1)

/-- The dimension of every graded line is `1`. -/
theorem scalarDim_eq (x : PlainLines G) : PivotalCategoryB.scalarDim ℚ x = 1 := by
  have h := Pointed.scalarDim_pivotalOfCharacter (c := Pointed.trivialBicharacter ℚ G)
    (fun _ => 1) (fun _ _ => (one_mul 1).symm) x
  rw [inv_one, Units.val_one] at h
  exact h

end PlainLines

end TensorCat
