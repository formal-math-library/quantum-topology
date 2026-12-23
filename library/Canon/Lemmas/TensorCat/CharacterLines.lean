import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.TensorCat.AdditiveSpherical

/-!
# Graded lines over the rationals with the pivotal structure of a character

Two pivotal categories used as examples.  Both have the integers as objects, the rational
numbers as morphisms from `n` to `n` and only the zero morphism between different integers; the
tensor product is the sum of integers.  They are copies of the pointed category
`TensorCat.Pointed` of the trivial bicharacter of `ℤ` over `ℚ`, each with one fixed pivotal
structure.

* `TensorCat.SignLines`: the pivotal isomorphism of the object `n` is the scalar `(-1) ^ n`.
  The category is spherical, and the trace of a scalar `f` at the object `n` is `(-1) ^ n * f`.
* `TensorCat.TwoPowLines`: the pivotal isomorphism of the object `n` is the scalar `2 ^ n`.
  The left trace of a scalar `f` at `n` is `f / 2 ^ n` and the right trace is `2 ^ n * f`, so
  the category is not spherical.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace Pointed

/-- The sign character of `ℤ` with values in the units of `ℚ`: `n ↦ (-1) ^ n`. -/
def intSignCharacter (n : ℤ) : ℚˣ :=
  (-1) ^ n

/-- The sign character of `ℤ` is multiplicative. -/
theorem intSignCharacter_add (m n : ℤ) :
    intSignCharacter (m + n) = intSignCharacter m * intSignCharacter n :=
  zpow_add _ m n

/-- The sign character of `ℤ` has square one. -/
theorem intSignCharacter_mul_self (n : ℤ) : intSignCharacter n * intSignCharacter n = 1 := by
  rw [intSignCharacter, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]

/-- The sign character of `ℤ` is its own inverse. -/
theorem intSignCharacter_inv (n : ℤ) : (intSignCharacter n)⁻¹ = intSignCharacter n :=
  inv_eq_of_mul_eq_one_left (intSignCharacter_mul_self n)

/-- The value of the sign character of `ℤ` as a rational number. -/
theorem coe_intSignCharacter (n : ℤ) : ((intSignCharacter n : ℚˣ) : ℚ) = (-1) ^ n := by
  rw [intSignCharacter, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]

/-- The value of the character `n ↦ 2 ^ n` of `ℤ` as a rational number. -/
theorem coe_twoPowCharacter (n : ℤ) : ((twoPowCharacter n : ℚˣ) : ℚ) = 2 ^ n := by
  rw [twoPowCharacter, Units.val_zpow_eq_zpow_val, Units.val_mk0]

section Trace

variable {G : Type*} {k : Type*} [AddCommGroup G] [Field k] {c : Bicharacter G k}
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The left trace of an endomorphism `f` of an object of degree `g`, for the pivotal structure
of the character `κ`, as an element of the ground field: the scalar `(κ g)⁻¹ f`. -/
theorem scalarTrace_pivotalOfCharacter {x : Pointed c} (f : x ⟶ x) :
    @PivotalCategoryB.scalarTrace _ _ _ _ k _ _ _ (pivotalOfCharacter κ hκ) x f =
      ↑(κ x.deg)⁻¹ * scalar f := by
  have h : @PivotalCategoryB.leftTrace _ _ _ _ (pivotalOfCharacter κ hκ) x f =
      ((↑(κ x.deg)⁻¹ : k) * scalar f) • 𝟙 (𝟙_ (Pointed c)) :=
    hom_ext (by rw [scalar_leftTrace]; simp)
  unfold PivotalCategoryB.scalarTrace
  rw [h]
  exact endScalar_smul_id k (id_ne_zero _) _

/-- The right trace of an endomorphism `f` of an object of degree `g`, for the pivotal
structure of the character `κ`, is the multiple of the identity of the unit object by the
scalar `f (κ g)`. -/
theorem rightTrace_pivotalOfCharacter {x : Pointed c} (f : x ⟶ x) :
    @PivotalCategoryB.rightTrace _ _ _ _ (pivotalOfCharacter κ hκ) x f =
      (scalar f * (κ x.deg : k)) • 𝟙 (𝟙_ (Pointed c)) :=
  hom_ext (by rw [scalar_rightTrace]; simp)

/-- The left trace of an endomorphism `f` of an object of degree `g`, for the pivotal structure
of the character `κ`, is the multiple of the identity of the unit object by the scalar
`(κ g)⁻¹ f`. -/
theorem leftTrace_pivotalOfCharacter {x : Pointed c} (f : x ⟶ x) :
    @PivotalCategoryB.leftTrace _ _ _ _ (pivotalOfCharacter κ hκ) x f =
      ((↑(κ x.deg)⁻¹ : k) * scalar f) • 𝟙 (𝟙_ (Pointed c)) :=
  hom_ext (by rw [scalar_leftTrace]; simp)

end Trace

end Pointed

/-- The category of `ℤ`-graded `ℚ`-lines that carries the sign pivotal structure: a copy of the
pointed category of the trivial bicharacter of `ℤ` over `ℚ`. -/
def SignLines : Type :=
  Pointed (Pointed.trivialBicharacter ℚ ℤ)

namespace SignLines

/-- `SignLines` is a category, with the structure of the pointed category of the trivial bicharacter
of `ℤ` over `ℚ`. -/
instance : Category SignLines :=
  inferInstanceAs (Category (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- `SignLines` is a monoidal category, with the structure of the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : MonoidalCategory SignLines :=
  inferInstanceAs (MonoidalCategory (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- Every object of `SignLines` has a right dual, as in the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : RightRigidCategory SignLines :=
  inferInstanceAs (RightRigidCategory (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- `SignLines` is preadditive, with the structure of the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : Preadditive SignLines :=
  inferInstanceAs (Preadditive (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- `SignLines` is `ℚ`-linear, with the structure of the pointed category of the trivial bicharacter
of `ℤ` over `ℚ`. -/
instance : Linear ℚ SignLines :=
  inferInstanceAs (Linear ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- The tensor product of `SignLines` is additive in each variable. -/
instance : MonoidalPreadditive SignLines :=
  inferInstanceAs (MonoidalPreadditive (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- The tensor product of `SignLines` is `ℚ`-linear in each variable. -/
instance : MonoidalLinear ℚ SignLines :=
  inferInstanceAs (MonoidalLinear ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- The sign pivotal structure: the pivotal isomorphism of the object `n` is `(-1) ^ n`. -/
instance : PivotalCategoryB SignLines :=
  Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add

/-- The object of degree `n`. -/
def obj (n : ℤ) : SignLines :=
  (⟨n⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))

/-- The degree of an object. -/
def deg (x : SignLines) : ℤ :=
  Pointed.deg x

/-- The rational number of a morphism. -/
def scalar {x y : SignLines} (f : x ⟶ y) : ℚ :=
  Pointed.scalar f

/-- Morphisms of graded lines agree when their rational numbers agree. -/
theorem hom_ext {x y : SignLines} {f g : x ⟶ y} (h : scalar f = scalar g) : f = g :=
  Pointed.hom_ext h

/-- The number of an identity is `1`. -/
theorem scalar_id (x : SignLines) : scalar (𝟙 x) = 1 :=
  rfl

/-- The number of a composite is the product of the numbers. -/
theorem scalar_comp {x y z : SignLines} (f : x ⟶ y) (g : y ⟶ z) :
    scalar (f ≫ g) = scalar f * scalar g :=
  rfl

/-- A morphism between lines of different degrees is zero. -/
theorem eq_zero_of_deg_ne {x y : SignLines} (f : x ⟶ y) (h : deg x ≠ deg y) : f = 0 :=
  Pointed.eq_zero_of_deg_ne f h

/-- The degree of a tensor product is the sum of the degrees. -/
theorem deg_tensorObj (x y : SignLines) : deg (x ⊗ y) = deg x + deg y :=
  rfl

/-- The unit object has degree `0`. -/
theorem deg_tensorUnit : deg (𝟙_ SignLines) = 0 :=
  rfl

/-- The dual of a line of degree `n` has degree `-n`. -/
theorem deg_rightDual (x : SignLines) : deg (xᘁ : SignLines) = -deg x :=
  rfl

/-- The pivotal isomorphism of the line of degree `n` is the scalar `(-1) ^ n`. -/
theorem scalar_pivotalIso_hom (x : SignLines) :
    scalar (PivotalCategoryB.pivotalIso x).hom = (-1) ^ deg x :=
  Pointed.coe_intSignCharacter _

/-- Every endomorphism ring of the graded lines is the field of rational numbers. -/
theorem bijective_algebraMap_end (x : SignLines) : Function.Bijective (algebraMap ℚ (End x)) :=
  Pointed.bijective_algebraMap_end _

/-- The morphism spaces of the graded lines are finite-dimensional. -/
theorem finite_hom (x y : SignLines) : Module.Finite ℚ (x ⟶ y) :=
  Pointed.finite_hom _ _

/-- The graded lines with the sign pivotal structure form a spherical category. -/
theorem isSpherical : IsSpherical SignLines :=
  Pointed.isSpherical_pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
    Pointed.intSignCharacter_mul_self

/-- The graded lines with the sign pivotal structure form an additive spherical category over
the rational numbers. -/
theorem isAdditiveSpherical : IsAdditiveSpherical ℚ SignLines :=
  { isSpherical with
    algebraMap_bijective := bijective_algebraMap_end _
    finite_hom := finite_hom }

/-- The trace pairing of the graded lines with the sign pivotal structure is non-degenerate. -/
theorem isNonDegenerate : IsNonDegenerate SignLines :=
  fun _ _ => ⟨fun f hf => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero
      Pointed.intSignCharacter Pointed.intSignCharacter_add f hf,
    fun g hg => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero'
      Pointed.intSignCharacter Pointed.intSignCharacter_add g hg⟩

/-- The left trace of an endomorphism `f` of the line of degree `n` is `(-1) ^ n * f`. -/
theorem leftTrace_eq {x : SignLines} (f : x ⟶ x) :
    PivotalCategoryB.leftTrace f = ((-1) ^ deg x * scalar f) • 𝟙 (𝟙_ SignLines) := by
  have h := Pointed.leftTrace_pivotalOfCharacter (c := Pointed.trivialBicharacter ℚ ℤ)
    Pointed.intSignCharacter Pointed.intSignCharacter_add f
  rw [Pointed.intSignCharacter_inv, Pointed.coe_intSignCharacter] at h
  exact h

/-- The right trace of an endomorphism `f` of the line of degree `n` is `(-1) ^ n * f`. -/
theorem rightTrace_eq {x : SignLines} (f : x ⟶ x) :
    PivotalCategoryB.rightTrace f = ((-1) ^ deg x * scalar f) • 𝟙 (𝟙_ SignLines) := by
  rw [← leftTrace_eq]
  exact (isSpherical.leftTrace_eq_rightTrace f).symm

/-- The trace of an endomorphism `f` of the line of degree `n`, as a rational number, is
`(-1) ^ n * f`. -/
theorem scalarTrace_eq {x : SignLines} (f : x ⟶ x) :
    PivotalCategoryB.scalarTrace ℚ f = (-1) ^ deg x * scalar f := by
  have h := Pointed.scalarTrace_pivotalOfCharacter (c := Pointed.trivialBicharacter ℚ ℤ)
    Pointed.intSignCharacter Pointed.intSignCharacter_add f
  rw [Pointed.intSignCharacter_inv, Pointed.coe_intSignCharacter] at h
  exact h

/-- The dimension of the line of degree `n` is `(-1) ^ n`. -/
theorem scalarDim_eq (x : SignLines) : PivotalCategoryB.scalarDim ℚ x = (-1) ^ deg x := by
  have h := Pointed.scalarDim_pivotalOfCharacter (c := Pointed.trivialBicharacter ℚ ℤ)
    Pointed.intSignCharacter Pointed.intSignCharacter_add x
  rw [Pointed.intSignCharacter_inv, Pointed.coe_intSignCharacter] at h
  exact h

end SignLines

/-- The category of `ℤ`-graded `ℚ`-lines that carries the pivotal structure of the character
`n ↦ 2 ^ n`: a copy of the pointed category of the trivial bicharacter of `ℤ` over `ℚ`. -/
def TwoPowLines : Type :=
  Pointed (Pointed.trivialBicharacter ℚ ℤ)

namespace TwoPowLines

/-- `TwoPowLines` is a category, with the structure of the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : Category TwoPowLines :=
  inferInstanceAs (Category (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- `TwoPowLines` is a monoidal category, with the structure of the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : MonoidalCategory TwoPowLines :=
  inferInstanceAs (MonoidalCategory (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- Every object of `TwoPowLines` has a right dual, as in the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : RightRigidCategory TwoPowLines :=
  inferInstanceAs (RightRigidCategory (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- `TwoPowLines` is preadditive, with the structure of the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : Preadditive TwoPowLines :=
  inferInstanceAs (Preadditive (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- `TwoPowLines` is `ℚ`-linear, with the structure of the pointed category of the trivial
bicharacter of `ℤ` over `ℚ`. -/
instance : Linear ℚ TwoPowLines :=
  inferInstanceAs (Linear ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- The tensor product of `TwoPowLines` is additive in each variable. -/
instance : MonoidalPreadditive TwoPowLines :=
  inferInstanceAs (MonoidalPreadditive (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- The tensor product of `TwoPowLines` is `ℚ`-linear in each variable. -/
instance : MonoidalLinear ℚ TwoPowLines :=
  inferInstanceAs (MonoidalLinear ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)))

/-- The pivotal structure whose pivotal isomorphism at the object `n` is `2 ^ n`. -/
instance : PivotalCategoryB TwoPowLines :=
  Pointed.pivotalOfCharacter Pointed.twoPowCharacter Pointed.twoPowCharacter_add

/-- The object of degree `n`. -/
def obj (n : ℤ) : TwoPowLines :=
  (⟨n⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))

/-- The degree of an object. -/
def deg (x : TwoPowLines) : ℤ :=
  Pointed.deg x

/-- The rational number of a morphism. -/
def scalar {x y : TwoPowLines} (f : x ⟶ y) : ℚ :=
  Pointed.scalar f

/-- Morphisms of graded lines agree when their rational numbers agree. -/
theorem hom_ext {x y : TwoPowLines} {f g : x ⟶ y} (h : scalar f = scalar g) : f = g :=
  Pointed.hom_ext h

/-- The number of an identity is `1`. -/
theorem scalar_id (x : TwoPowLines) : scalar (𝟙 x) = 1 :=
  rfl

/-- The number of a composite is the product of the numbers. -/
theorem scalar_comp {x y z : TwoPowLines} (f : x ⟶ y) (g : y ⟶ z) :
    scalar (f ≫ g) = scalar f * scalar g :=
  rfl

/-- The pivotal isomorphism of the line of degree `n` is the scalar `2 ^ n`. -/
theorem scalar_pivotalIso_hom (x : TwoPowLines) :
    scalar (PivotalCategoryB.pivotalIso x).hom = 2 ^ deg x :=
  Pointed.coe_twoPowCharacter _

/-- Every endomorphism ring of the graded lines is the field of rational numbers. -/
theorem bijective_algebraMap_end (x : TwoPowLines) :
    Function.Bijective (algebraMap ℚ (End x)) :=
  Pointed.bijective_algebraMap_end _

/-- The morphism spaces of the graded lines are finite-dimensional. -/
theorem finite_hom (x y : TwoPowLines) : Module.Finite ℚ (x ⟶ y) :=
  Pointed.finite_hom _ _

/-- The left trace of an endomorphism `f` of the line of degree `n` is `(2 ^ n)⁻¹ * f`. -/
theorem leftTrace_eq {x : TwoPowLines} (f : x ⟶ x) :
    PivotalCategoryB.leftTrace f = ((2 ^ deg x)⁻¹ * scalar f) • 𝟙 (𝟙_ TwoPowLines) := by
  have h := Pointed.leftTrace_pivotalOfCharacter (c := Pointed.trivialBicharacter ℚ ℤ)
    Pointed.twoPowCharacter Pointed.twoPowCharacter_add f
  rw [Units.val_inv_eq_inv_val, Pointed.coe_twoPowCharacter] at h
  exact h

/-- The right trace of an endomorphism `f` of the line of degree `n` is `f * 2 ^ n`. -/
theorem rightTrace_eq {x : TwoPowLines} (f : x ⟶ x) :
    PivotalCategoryB.rightTrace f = (scalar f * 2 ^ deg x) • 𝟙 (𝟙_ TwoPowLines) := by
  have h := Pointed.rightTrace_pivotalOfCharacter (c := Pointed.trivialBicharacter ℚ ℤ)
    Pointed.twoPowCharacter Pointed.twoPowCharacter_add f
  rw [Pointed.coe_twoPowCharacter] at h
  exact h

/-- The graded lines with the pivotal structure of the character `n ↦ 2 ^ n` are not
spherical. -/
theorem not_isSpherical : ¬ IsSpherical TwoPowLines := fun h =>
  Pointed.twoPowCharacter_one_mul_self
    (Pointed.mul_self_eq_one_of_isSpherical Pointed.twoPowCharacter Pointed.twoPowCharacter_add h 1)

/-- The trace pairing of the graded lines with the pivotal structure of the character
`n ↦ 2 ^ n` is non-degenerate. -/
theorem isNonDegenerate : IsNonDegenerate TwoPowLines :=
  fun _ _ => ⟨fun f hf => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add f hf,
    fun g hg => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero'
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add g hg⟩

/-- The dimension of the line of degree `n`, the left trace of its identity, is `(2 ^ n)⁻¹`. -/
theorem scalarDim_eq (x : TwoPowLines) : PivotalCategoryB.scalarDim ℚ x = (2 ^ deg x)⁻¹ := by
  have h := Pointed.scalarDim_pivotalOfCharacter (c := Pointed.trivialBicharacter ℚ ℤ)
    Pointed.twoPowCharacter Pointed.twoPowCharacter_add x
  rw [Units.val_inv_eq_inv_val, Pointed.coe_twoPowCharacter] at h
  exact h

end TwoPowLines

end TensorCat
