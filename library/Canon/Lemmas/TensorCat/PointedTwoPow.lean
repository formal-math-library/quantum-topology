import Canon.Lemmas.TensorCat.Pointed
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced

/-!
# The pointed category of the bicharacter `2 ^ (m * n)` on the integers

The bicharacter `(m, n) ↦ 2 ^ (m * n)` on the integers, with rational values, is neither
symmetric nor of finite order.  Its pointed category is balanced, with the twist `2 ^ (n * n)`
on the object of degree `n`, and the braiding of the objects of degrees `m` and `n` is the
scalar `2 ^ (m * n)`: a braiding differs from the inverse of the braiding in the other order,
and a twist from its inverse and from the identity.

* `TensorCat.Bicharacter.twoPow`: the bicharacter.
* `TensorCat.Pointed.twoPowBalanced`: the balanced structure.
* `TensorCat.Pointed.scalar_twoPow_braiding_hom`, `TensorCat.Pointed.scalar_twoPow_twist_hom`:
  the scalars of the braiding and of the twist.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The bicharacter `(m, n) ↦ 2 ^ (m * n)` on the integers, with rational values. -/
def Bicharacter.twoPow : Bicharacter ℤ ℚ where
  toFun m n := Units.mk0 (2 : ℚ) two_ne_zero ^ (m * n)
  map_add_left x y z := by rw [add_mul, zpow_add]
  map_add_right x y z := by rw [mul_add, zpow_add]

/-- The values of the bicharacter `TensorCat.Bicharacter.twoPow`. -/
theorem Bicharacter.twoPow_toFun (m n : ℤ) :
    ((Bicharacter.twoPow.toFun m n : ℚˣ) : ℚ) = 2 ^ (m * n) := by
  simp [Bicharacter.twoPow]

/-- The inverses of the values of the bicharacter `TensorCat.Bicharacter.twoPow`. -/
theorem Bicharacter.twoPow_toFun_inv (m n : ℤ) :
    (((Bicharacter.twoPow.toFun m n)⁻¹ : ℚˣ) : ℚ) = 2 ^ (-(m * n)) := by
  simp [Bicharacter.twoPow]

namespace Pointed

/-- The pointed category of `TensorCat.Bicharacter.twoPow` is balanced, with the twist
`2 ^ (n * n)` on the object of degree `n`. -/
@[instance_reducible]
def twoPowBalanced : BalancedCategory (Pointed Bicharacter.twoPow) where
  twist x := isoOfUnit (Bicharacter.twoPow.toFun x.deg x.deg) rfl
  twist_naturality {x y} f := hom_ext (by
    by_cases h : x.deg = y.deg
    · simp only [scalar_comp, scalar_isoOfUnit_hom]
      rw [h, mul_comm]
    · simp [scalar_eq_zero f h])
  twist_tensor x y := hom_ext (by
    simp only [scalar_comp, scalar_isoOfUnit_hom, scalar_braiding_hom, scalar_tensorHom,
      deg_tensorObj, Bicharacter.twoPow.map_add_left, Bicharacter.twoPow.map_add_right,
      Units.val_mul]
    ring)

attribute [local instance] twoPowBalanced

/-- The scalar of the braiding of two objects of the pointed category of
`TensorCat.Bicharacter.twoPow`. -/
theorem scalar_twoPow_braiding_hom (x y : Pointed Bicharacter.twoPow) :
    scalar (β_ x y).hom = 2 ^ (x.deg * y.deg) := by
  rw [scalar_braiding_hom, Bicharacter.twoPow_toFun]

/-- The scalar of the inverse of the braiding of two objects of the pointed category of
`TensorCat.Bicharacter.twoPow`. -/
theorem scalar_twoPow_braiding_inv (x y : Pointed Bicharacter.twoPow) :
    scalar (β_ x y).inv = 2 ^ (-(x.deg * y.deg)) := by
  rw [scalar_braiding_inv, Bicharacter.twoPow_toFun_inv]

/-- The scalar of the twist of an object of the pointed category of
`TensorCat.Bicharacter.twoPow`. -/
theorem scalar_twoPow_twist_hom (x : Pointed Bicharacter.twoPow) :
    scalar (BalancedCategory.twist x).hom = 2 ^ (x.deg * x.deg) :=
  Bicharacter.twoPow_toFun _ _

/-- The scalar of the inverse of the twist of an object of the pointed category of
`TensorCat.Bicharacter.twoPow`. -/
theorem scalar_twoPow_twist_inv (x : Pointed Bicharacter.twoPow) :
    scalar (BalancedCategory.twist x).inv = 2 ^ (-(x.deg * x.deg)) :=
  Bicharacter.twoPow_toFun_inv _ _

end Pointed

end TensorCat
