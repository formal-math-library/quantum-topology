/-
Braidings of the skeletal pointed category of a commutative monoid.
-/
import Canon.Lemmas.TensorCat.PointedSkelCrossed
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings of the skeletal pointed category

For a commutative monoid `A` and a bimultiplicative map `c : A → A → kˣ`, the skeletal pointed
category of `A` is braided by the isomorphisms `X ⊗ Y ≅ Y ⊗ X` of scalar `c a b`, for `X` of
label `a` and `Y` of label `b`. It is the category of the simple objects of the pointed braided
fusion category of the bicharacter `c`, and both kinds of group actions on the skeletal pointed
category, by automorphisms of `A` and by tensor structures on the identity functor, can be
tested against this braiding.

* `TensorCat.PointedSkel.braidedOfBichar`: the braiding of a bimultiplicative map.
* `TensorCat.PointedSkel.toricBichar`: the bimultiplicative map of the toric code on the
  product of two groups with two elements, `-1` on the pairs `((-1, b), (a', -1))`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w u

namespace PointedSkel

section Braided

variable {k : Type w} [Field k] {A : Type u} [CommMonoid A]

/-- The braiding of the skeletal pointed category of a commutative monoid given by a
bimultiplicative map `c`: the isomorphism `X ⊗ Y ≅ Y ⊗ X` has scalar `c a b` on the objects of
labels `a` and `b`. -/
@[instance_reducible]
def braidedOfBichar (c : A → A → kˣ) (hc₁ : ∀ a b b', c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b, c (a * a') b = c a b * c a' b) : BraidedCategory (PointedSkel k A) where
  braiding X Y := scalarIso (mul_comm X.as Y.as) (c X.as Y.as)
  braiding_naturality_right X {Y Z} f := by
    apply hom_ext
    by_cases h : Y.as = Z.as
    · simp [h, mul_comm]
    · simp [val_eq_zero f h]
  braiding_naturality_left {X Y} f Z := by
    apply hom_ext
    by_cases h : X.as = Y.as
    · simp [h, mul_comm]
    · simp [val_eq_zero f h]
  hexagon_forward X Y Z := hom_ext (by simp [hc₁])
  hexagon_reverse X Y Z := hom_ext (by simp [hc₂, mul_comm])

/-- For the braiding `braidedOfBichar c hc₁ hc₂` of the skeletal pointed category, the scalar of the
braiding of `X` and `Y` is `c X.as Y.as`. -/
theorem braidedOfBichar_hom_val (c : A → A → kˣ)
    (hc₁ : ∀ a b b', c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b, c (a * a') b = c a b * c a' b) (X Y : PointedSkel k A) :
    letI := braidedOfBichar c hc₁ hc₂
    (β_ X Y).hom.1 = c X.as Y.as := rfl

/-- For the braiding `braidedOfBichar c hc₁ hc₂` of the skeletal pointed category, the scalar of the
inverse of the braiding of `X` and `Y` is the inverse of `c X.as Y.as`. -/
theorem braidedOfBichar_inv_val (c : A → A → kˣ)
    (hc₁ : ∀ a b b', c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b, c (a * a') b = c a b * c a' b) (X Y : PointedSkel k A) :
    letI := braidedOfBichar c hc₁ hc₂
    (β_ X Y).inv.1 = ((c X.as Y.as)⁻¹ : kˣ) := rfl

end Braided

section Toric

/-- The sign of the toric code on the product of two groups with two elements: `-1` on a pair
of elements when the first component of the first and the second component of the second are
both `-1`, and `1` otherwise. -/
def toricSignInt (x y : ℤˣ × ℤˣ) : ℤˣ :=
  if x.1 = -1 ∧ y.2 = -1 then -1 else 1

/-- The sign `toricSignInt` of the toric code is multiplicative in its second argument. -/
theorem toricSignInt_mul_right :
    ∀ x y y' : ℤˣ × ℤˣ, toricSignInt x (y * y') = toricSignInt x y * toricSignInt x y' := by
  decide

/-- The sign `toricSignInt` of the toric code is multiplicative in its first argument. -/
theorem toricSignInt_mul_left :
    ∀ x x' y : ℤˣ × ℤˣ, toricSignInt (x * x') y = toricSignInt x y * toricSignInt x' y := by
  decide

/-- The bimultiplicative map of the toric code with values in a field: the sign
`toricSignInt`. -/
def toricBichar (k : Type w) [Field k] (x y : ℤˣ × ℤˣ) : kˣ :=
  Units.map (Int.castRingHom k : ℤ →* k) (toricSignInt x y)

variable (k : Type w) [Field k]

/-- The map `toricBichar k` of the toric code is multiplicative in its second argument. -/
theorem toricBichar_mul_right (x y y' : ℤˣ × ℤˣ) :
    toricBichar k x (y * y') = toricBichar k x y * toricBichar k x y' := by
  rw [toricBichar, toricSignInt_mul_right, map_mul]
  rfl

/-- The map `toricBichar k` of the toric code is multiplicative in its first argument. -/
theorem toricBichar_mul_left (x x' y : ℤˣ × ℤˣ) :
    toricBichar k (x * x') y = toricBichar k x y * toricBichar k x' y := by
  rw [toricBichar, toricSignInt_mul_left, map_mul]
  rfl

/-- The map `toricBichar k` of the toric code takes the value `-1` at the pair `(-1, 1)`, `(1, -1)`.
-/
theorem toricBichar_e_m : ((toricBichar k (-1, 1) (1, -1) : kˣ) : k) = -1 := by
  have h : toricSignInt (-1, 1) (1, -1) = -1 := by decide
  rw [toricBichar, h]
  simp

/-- The map `toricBichar k` of the toric code takes the value `1` at the pair `(1, -1)`, `(-1, 1)`.
-/
theorem toricBichar_m_e : ((toricBichar k (1, -1) (-1, 1) : kˣ) : k) = 1 := by
  have h : toricSignInt (1, -1) (-1, 1) = 1 := by decide
  rw [toricBichar, h]
  simp

/-- The family of tensor structures on the identity functor given by the sign of the toric
code: trivial for the unit of the group with two elements, the sign `toricSignInt` for the
other element. -/
def toricTwist (g : ℤˣ) (x y : ℤˣ × ℤˣ) : kˣ :=
  Units.map (Int.castRingHom k : ℤ →* k) (if g = -1 then toricSignInt x y else 1)

/-- For every `g`, the map `toricTwist k g` is multiplicative in its second argument. -/
theorem toricTwist_mul_right (g : ℤˣ) (x y y' : ℤˣ × ℤˣ) :
    toricTwist k g x (y * y') = toricTwist k g x y * toricTwist k g x y' := by
  have h : ∀ (g : ℤˣ) (x y y' : ℤˣ × ℤˣ), (if g = -1 then toricSignInt x (y * y') else 1) =
      (if g = -1 then toricSignInt x y else 1) * (if g = -1 then toricSignInt x y' else 1) := by
    decide
  rw [toricTwist, h, map_mul]
  rfl

/-- For every `g`, the map `toricTwist k g` is multiplicative in its first argument. -/
theorem toricTwist_mul_left (g : ℤˣ) (x x' y : ℤˣ × ℤˣ) :
    toricTwist k g (x * x') y = toricTwist k g x y * toricTwist k g x' y := by
  have h : ∀ (g : ℤˣ) (x x' y : ℤˣ × ℤˣ), (if g = -1 then toricSignInt (x * x') y else 1) =
      (if g = -1 then toricSignInt x y else 1) * (if g = -1 then toricSignInt x' y else 1) := by
    decide
  rw [toricTwist, h, map_mul]
  rfl

/-- The family `toricTwist k` is multiplicative in the element of the group with two elements:
`toricTwist k (g * h) x y` is the product of `toricTwist k g x y` and `toricTwist k h x y`. -/
theorem toricTwist_mul_group (g h : ℤˣ) (x y : ℤˣ × ℤˣ) :
    toricTwist k (g * h) x y = toricTwist k g x y * toricTwist k h x y := by
  have h' : ∀ (g h : ℤˣ) (x y : ℤˣ × ℤˣ), (if g * h = -1 then toricSignInt x y else 1) =
      (if g = -1 then toricSignInt x y else 1) * (if h = -1 then toricSignInt x y else 1) := by
    decide
  rw [toricTwist, h', map_mul]
  rfl

/-- The map `toricTwist k (-1)` takes the value `-1` at the pair `(-1, 1)`, `(1, -1)`. -/
theorem toricTwist_neg_one_e_m : ((toricTwist k (-1) (-1, 1) (1, -1) : kˣ) : k) = -1 := by
  have h : (if (-1 : ℤˣ) = -1 then toricSignInt (-1, 1) (1, -1) else 1) = -1 := by decide
  rw [toricTwist, h]
  simp

/-- The map `toricTwist k (-1)` takes the value `1` at the pair `(1, -1)`, `(-1, 1)`. -/
theorem toricTwist_neg_one_m_e : ((toricTwist k (-1) (1, -1) (-1, 1) : kˣ) : k) = 1 := by
  have h : (if (-1 : ℤˣ) = -1 then toricSignInt (1, -1) (-1, 1) else 1) = 1 := by decide
  rw [toricTwist, h]
  simp

/-- The map `toricTwist k 1` of the unit of the group with two elements is trivial: its value at
every pair is `1`. -/
theorem toricTwist_one (x y : ℤˣ × ℤˣ) : toricTwist k 1 x y = 1 := by
  have h : ∀ x y : ℤˣ × ℤˣ, (if (1 : ℤˣ) = -1 then toricSignInt x y else 1) = 1 := by decide
  rw [toricTwist, h, map_one]

end Toric

end PointedSkel

end TensorCat
