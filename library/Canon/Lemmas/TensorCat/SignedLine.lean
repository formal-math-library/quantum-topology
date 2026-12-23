import Canon.TensorCat.Unitary
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two lines with a sign-twisted adjoint

The category `TensorCat.SignedLine` has two objects, a positive and a negative line; every
morphism space is `ℂ` and composition is multiplication, so the two objects are isomorphic. Its
dagger is complex conjugation, multiplied by `-1` on the morphisms between the two different
objects. It is the smallest dagger category in which some `f† ∘ f` is a negative multiple of an
identity: the dagger is not positive in the sense of C*-categories, although `f† ∘ f = 0` only
for `f = 0`.

## Main definitions

* `TensorCat.SignedLine`: the category of the two lines, with its dagger.

## Main results

* `TensorCat.SignedLine.comp_dagger_self`: `f† ∘ f` is `|f|²` times the product of the signs.
* `TensorCat.SignedLine.exists_comp_self_eq`: every morphism is the square of an endomorphism.
-/

namespace TensorCat

open CategoryTheory

/-- The objects of the category of two lines: the positive line (`neg = false`) and the negative
line (`neg = true`). -/
structure SignedLine where
  /-- Whether the line is the negative one. -/
  neg : Bool

namespace SignedLine

/-- Every morphism space of the two lines is `ℂ`, and composition is multiplication. -/
instance : Category SignedLine where
  Hom _ _ := ℂ
  id _ := 1
  comp f g := f * g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

instance : Preadditive SignedLine where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℂ)
  add_comp _ _ _ f f' g := @add_mul ℂ _ _ _ f f' g
  comp_add _ _ _ f g g' := @mul_add ℂ _ _ _ f g g'

instance : Linear ℂ SignedLine where
  homModule _ _ := inferInstanceAs (Module ℂ ℂ)
  smul_comp _ _ _ r f g := @smul_mul_assoc ℂ ℂ _ _ _ r f g
  comp_smul _ _ _ f r g := @mul_smul_comm ℂ ℂ _ _ _ r f g

/-- A morphism of the two lines, as the complex number it is. -/
def toComplex {a b : SignedLine} (f : a ⟶ b) : ℂ := f

/-- The complex number `c` as a morphism between two of the lines. -/
def ofComplex (a b : SignedLine) (c : ℂ) : a ⟶ b := c

/-- The sign of a line: `-1` for the negative line and `1` for the positive one. -/
def sign (a : SignedLine) : ℂ := if a.neg then -1 else 1

/-- The sign squares to one. -/
theorem sign_mul_self (a : SignedLine) : sign a * sign a = 1 := by
  unfold sign
  split <;> norm_num

/-- The sign is real. -/
theorem conj_sign (a : SignedLine) : starRingEnd ℂ (sign a) = sign a := by
  unfold sign
  split <;> simp

/-- The dagger of the two lines: complex conjugation multiplied by the signs of source and
target, so by `-1` between the two different lines. -/
instance : DaggerCategory SignedLine where
  dagger {a b} :=
    { toFun := fun c : ℂ => sign a * sign b * starRingEnd ℂ c
      map_add' := fun c d => by rw [map_add, mul_add]
      map_smul' := fun r c => by
        change sign a * sign b * starRingEnd ℂ (r * c) =
          starRingEnd ℂ r * (sign a * sign b * starRingEnd ℂ c)
        rw [map_mul]
        ring }
  dagger_comp {a b c} f g := by
    change sign a * sign c * starRingEnd ℂ (toComplex f * toComplex g) =
      sign b * sign c * starRingEnd ℂ (toComplex g) *
        (sign a * sign b * starRingEnd ℂ (toComplex f))
    rw [map_mul]
    calc sign a * sign c * (starRingEnd ℂ (toComplex f) * starRingEnd ℂ (toComplex g))
        = sign a * sign c * (starRingEnd ℂ (toComplex f) * starRingEnd ℂ (toComplex g)) *
          (sign b * sign b) := by rw [sign_mul_self, mul_one]
      _ = _ := by ring
  dagger_dagger {a b} f := by
    change sign b * sign a * starRingEnd ℂ (sign a * sign b * starRingEnd ℂ (toComplex f)) =
      toComplex f
    rw [map_mul, map_mul, conj_sign, conj_sign, Complex.conj_conj]
    calc sign b * sign a * (sign a * sign b * toComplex f)
        = sign a * sign a * (sign b * sign b) * toComplex f := by ring
      _ = toComplex f := by rw [sign_mul_self, sign_mul_self, mul_one, one_mul]

/-- In the two lines `f† ∘ f` is the squared absolute value of `f` times the signs of source
and target: it is negative for a nonzero morphism between the two different lines. -/
theorem comp_dagger_self {a b : SignedLine} (f : a ⟶ b) :
    toComplex (f ≫ DaggerCategory.dagger f) =
      sign a * sign b * (Complex.normSq (toComplex f) : ℂ) := by
  change toComplex f * (sign a * sign b * starRingEnd ℂ (toComplex f)) = _
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Every morphism of the two lines is the square of an endomorphism of its source: a complex
number has a square root. -/
theorem exists_comp_self_eq {a : SignedLine} (f : a ⟶ a) : ∃ g : a ⟶ a, f = g ≫ g := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (toComplex f) (n := 2) (by norm_num)
  refine ⟨ofComplex a a z, ?_⟩
  change toComplex f = z * z
  rw [← hz, sq]

end SignedLine

end TensorCat
