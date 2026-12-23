import Canon.Lemmas.TensorCat.HomSystem
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A linear category with a monoidal structure whose tensor product is not linear

`TensorCat.TwistedCat` has two objects, labelled by the integers modulo `2`. The endomorphisms
of each object are the complex numbers, there is no non-zero morphism between the two objects,
composition and the tensor product of morphisms are multiplication, and the tensor product of
objects adds labels. A complex number acts on the endomorphisms of the object `0` by
multiplication, and on those of the object `1` by multiplication with its complex conjugate.

With this action composition is bilinear over the complex numbers, and the tensor product of
morphisms is additive in each variable, but it is not linear: tensoring on the left with the
object `1` sends `i` times the identity of the object `1`, which is `-i`, to `-i`, whereas `i`
times the identity of the tensor product, the object `0`, is `i`. So `TwistedCat` has all the
structure of a linear monoidal category except the linearity of its tensor product.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The category with two objects, labelled by the integers modulo `2`, in which the
endomorphisms of each object are the complex numbers and every morphism between the two
objects is zero; the tensor product adds labels and multiplies morphisms. -/
abbrev TwistedCat : Type :=
  (HomSystem.discrete ℤ ℂ (ZMod 2)).Cat

namespace TwistedCat

/-- The ring endomorphism of the complex numbers through which scalars act on the morphisms
out of the object labelled `a`: the identity for `a = 0` and complex conjugation for `a = 1`. -/
def twist (a : ZMod 2) : ℂ →+* ℂ :=
  if a = 0 then RingHom.id ℂ else starRingEnd ℂ

/-- The action of the complex numbers on the morphisms of `TwistedCat`: a scalar multiplies the
value of a morphism out of the object labelled `0`, and its complex conjugate multiplies the
value of a morphism out of the object labelled `1`. -/
instance homModule (X Y : TwistedCat) : Module ℂ (X ⟶ Y) where
  smul r f := HomSystem.homMk (twist X.as r * f.1) (fun h => by rw [f.2 h, mul_zero])
  one_smul f := HomSystem.hom_ext (by
    change twist X.as 1 * f.1 = f.1
    rw [map_one, one_mul])
  mul_smul r s f := HomSystem.hom_ext (by
    change twist X.as (r * s) * f.1 = twist X.as r * (twist X.as s * f.1)
    rw [map_mul, mul_assoc])
  smul_zero r := HomSystem.hom_ext (by
    change twist X.as r * 0 = 0
    rw [mul_zero])
  smul_add r f g := HomSystem.hom_ext (by
    change twist X.as r * (f.1 + g.1) = twist X.as r * f.1 + twist X.as r * g.1
    rw [mul_add])
  add_smul r s f := HomSystem.hom_ext (by
    change twist X.as (r + s) * f.1 = twist X.as r * f.1 + twist X.as s * f.1
    rw [map_add, add_mul])
  zero_smul f := HomSystem.hom_ext (by
    change twist X.as 0 * f.1 = 0
    rw [map_zero, zero_mul])

theorem smul_val (r : ℂ) {X Y : TwistedCat} (f : X ⟶ Y) : (r • f).1 = twist X.as r * f.1 :=
  rfl

/-- Composition in `TwistedCat` is bilinear over the complex numbers. -/
instance linear : Linear ℂ TwistedCat where
  smul_comp X Y Z r f g := HomSystem.hom_ext (by
    change twist X.as r * f.1 * g.1 = twist X.as r * (f.1 * g.1)
    rw [mul_assoc])
  comp_smul X Y Z f r g := by
    by_cases h : X.as = Y.as
    · exact HomSystem.hom_ext (by
        change f.1 * (twist Y.as r * g.1) = twist X.as r * (f.1 * g.1)
        rw [show twist X.as = twist Y.as from congrArg twist h, mul_left_comm])
    · rw [HomSystem.eq_zero_of_ne f h, Limits.zero_comp, Limits.zero_comp, smul_zero]

/-- The object of `TwistedCat` labelled `1`. -/
def odd : TwistedCat :=
  ⟨1⟩

/-- Isomorphic objects of `TwistedCat` have the same label. -/
theorem as_eq_of_iso {X Y : TwistedCat} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : (e.hom ≫ e.inv).1 = (𝟙 X : X ⟶ X).1 := congrArg Subtype.val e.hom_inv_id
  rw [HomSystem.eq_zero_of_ne e.hom h] at h1
  simp at h1

/-- Tensoring on the left with an object labelled `1` is not linear over the complex numbers:
it does not send `i` times the identity to `i` times the identity. -/
theorem whiskerLeft_smul_id_ne {X : TwistedCat} (h : X.as = 1) :
    X ◁ (Complex.I • 𝟙 X) ≠ Complex.I • 𝟙 (X ⊗ X) := by
  intro H
  have H1 : twist X.as Complex.I * 1 = twist (X ⊗ X).as Complex.I * 1 :=
    congrArg Subtype.val H
  have h2 : (X ⊗ X).as = 0 := by
    rw [HomSystem.tensorObj_as, h]
    decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [h, h2] at H1
  simp only [twist, h10, if_false, if_true, mul_one, RingHom.id_apply, Complex.conj_I] at H1
  exact Complex.I_ne_zero (CharZero.neg_eq_self_iff.1 H1)

/-- The tensor product of `TwistedCat` is not linear over the complex numbers. -/
theorem not_whiskerLeft_smul :
    ¬ ∀ (r : ℂ) (X : TwistedCat) {Y Z : TwistedCat} (f : Y ⟶ Z), X ◁ (r • f) = r • (X ◁ f) :=
  fun H => whiskerLeft_smul_id_ne (X := odd) rfl
    ((H Complex.I odd (𝟙 odd)).trans (by rw [MonoidalCategory.whiskerLeft_id]))

end TwistedCat

end TensorCat
