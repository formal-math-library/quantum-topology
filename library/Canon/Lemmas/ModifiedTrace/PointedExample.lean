/-
A pointed braided category with a ribbon structure of dimensions `±1`: example data.
-/
import Canon.Lemmas.TensorCat.PointedLinear
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.ZMod.Basic

/-!
# A ribbon structure on a pointed braided category, in numbers

The bicharacter `b(x, y) = 2^(xy)` on `ℤ/4` with values in `(ℤ/5)ˣ` (`2` is a primitive fourth
root of unity modulo `5`) gives a pointed braided category which is not symmetric. Its twists
are the functions `t(x) = 2^(x²) χ(x)` for a character `χ`:

* `ModifiedTrace.Example.signTwist`, with `χ(x) = (-1)^x`, is a ribbon structure; its values are
  `1, 3, 1, 3` and the dimension of the object of degree `x` is `(-1)^x`;
* `ModifiedTrace.Example.skewTwist`, with `χ(x) = 2^x`, is a twist and not a ribbon structure.

All structure morphisms are explicit scalars of `ℤ/5`, so that equations between them are
decided by computation.
-/

namespace ModifiedTrace

namespace Example

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed

/-- The unit `2` of `ℤ/5`, a primitive fourth root of unity. -/
def two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The bicharacter `b(x, y) = 2^(xy)` on `ℤ/4` with values in `(ℤ/5)ˣ`. -/
def b45 : Bicharacter (ZMod 4) (ZMod 5) where
  toFun x y := two ^ (x.val * y.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The object of degree `x` of the example category. -/
def ob (x : ZMod 4) : Pointed b45 := ⟨x⟩

/-- The twist `t(x) = 2^(x² + 2x)`: the quadratic form of the bicharacter times the character
`x ↦ (-1)^x`. Its values are `1, 3, 1, 3`. -/
def signTwist : 𝟭 (Pointed b45) ≅ 𝟭 (Pointed b45) :=
  autOfUnits fun x => two ^ (x.val * x.val + 2 * x.val)

/-- The twist `t(x) = 2^(x² + x)`: the quadratic form of the bicharacter times the character
`x ↦ 2^x`. Its values are `1, 4, 4, 1`. -/
def skewTwist : 𝟭 (Pointed b45) ≅ 𝟭 (Pointed b45) :=
  autOfUnits fun x => two ^ (x.val * x.val + x.val)

/-- In a pointed category the dual of a morphism has the same scalar. -/
theorem scalar_rightAdjointMate {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} {x y : Pointed b} (f : x ⟶ y) : scalar (fᘁ) = scalar f := by
  simp [rightAdjointMate]

/-- The automorphism with scalars `t` is a twist when
`t (x + y) = b(x, y) b(y, x) t(x) t(y)`. -/
theorem isTwist_autOfUnits {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (t : G → Rˣ)
    (h : ∀ x y : G, t (x + y) = b.toFun x y * b.toFun y x * (t x * t y)) :
    IsTwist (autOfUnits (b := b) t) := by
  intro X Y
  apply hom_ext
  simp [h X.deg Y.deg, mul_assoc]

/-- The sign twist is a twist. -/
theorem isTwist_signTwist : IsTwist signTwist :=
  isTwist_autOfUnits b45 _ (by decide)

/-- The sign twist is a ribbon structure. -/
theorem isRibbon_signTwist : IsRibbon signTwist := by
  refine ⟨isTwist_signTwist, fun X => hom_ext ?_⟩
  rw [scalar_rightAdjointMate]
  obtain ⟨x⟩ := X
  revert x
  decide

/-- The skew twist is a twist. -/
theorem isTwist_skewTwist : IsTwist skewTwist :=
  isTwist_autOfUnits b45 _ (by decide)

/-- The skew twist is not a ribbon structure: its values at the degrees `1` and `-1` differ. -/
theorem not_isRibbon_skewTwist : ¬ IsRibbon skewTwist := by
  intro h
  have h1 := congrArg scalar (h.2 (ob 1))
  rw [scalar_rightAdjointMate] at h1
  revert h1
  decide

/-- The `R`-linear form on the endomorphisms of an object of a pointed category that sends an
endomorphism to `a` times its scalar. -/
def scalarForm {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R} (a : R)
    (x : Pointed b) : (x ⟶ x) →ₗ[R] R where
  toFun f := a * scalar f
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp [mul_left_comm]

@[simp] theorem scalarForm_apply {G : Type} {R : Type} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} (a : R) (x : Pointed b) (f : x ⟶ x) :
    scalarForm a x f = a * scalar f := rfl

/-- The sign `(-1)^x` of an element of `ℤ/4`, in `ℤ/5`: the dimension of the object of degree
`x` for the sign twist. -/
def sign (x : ZMod 4) : ZMod 5 := ((two ^ (2 * x.val) : (ZMod 5)ˣ) : ZMod 5)

/-- The family of linear forms `f ↦ (-1)^x · scalar f` on the endomorphisms of the objects of
the example category. -/
def dimFamily (P : (⊤ : ObjectProperty (Pointed b45)).FullSubcategory) :
    (P.obj ⟶ P.obj) →ₗ[ZMod 5] ZMod 5 :=
  scalarForm (sign P.obj.deg) P.obj

/-- The family of linear forms `f ↦ scalar f` on the endomorphisms of the objects of the
example category. -/
def plainFamily (P : (⊤ : ObjectProperty (Pointed b45)).FullSubcategory) :
    (P.obj ⟶ P.obj) →ₗ[ZMod 5] ZMod 5 :=
  scalarForm 1 P.obj

/-- The class of the objects of degree `0` of the example category. -/
def degZeroClass : ObjectProperty (Pointed b45) := fun x => x.deg = 0

/-- The sign is multiplicative, and the dimension `t(w) b(w, -w)` of the object of degree `w`
for the sign twist is the sign of `w`. -/
theorem sign_add_eq (v w : ZMod 4) :
    sign (v + w) = sign v * (((two ^ (w.val * w.val + 2 * w.val) : (ZMod 5)ˣ) : ZMod 5) *
      ((b45.toFun w (-w) : (ZMod 5)ˣ) : ZMod 5)) := by
  revert v w
  decide

end Example

end ModifiedTrace
