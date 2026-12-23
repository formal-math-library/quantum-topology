import Canon.Lemmas.TensorCat.Pointed

/-!
# The quadratic form of a bicharacter as a balance of its pointed braided category

For a bicharacter `b` on an abelian group `G`, the quadratic form `q(g) = b(g, g)` gives the
automorphism `TensorCat.Pointed.autOfUnits fun g => b.toFun g g` of the identity functor of the
pointed braided category `TensorCat.Pointed b`.  It is a balance (a twist): its component at a
tensor product is the tensor product of its components followed by the double braiding, since
`q(g + h) = q(g) q(h) b(g, h) b(h, g)`, and its component at the unit object is the identity.

## Main statements

* `TensorCat.Pointed.autOfUnits_quadratic_tensor`, `TensorCat.Pointed.autOfUnits_quadratic_unit`:
  the two balance equations, for every bicharacter.
* `TensorCat.Pointed.twistThree_tensor`, `TensorCat.Pointed.twistThree_unit`: the same for the
  twist `twistThree` of the bicharacter `2 ^ (x y)` on `ℤ/3` with values in `ℤ/7`.
* `TensorCat.Pointed.doubleBraiding_bicharThree_ne_id`, `TensorCat.Pointed.twistThree_app_ne_id`:
  for this bicharacter the double braiding of the object of degree `1` with itself is not the
  identity (the braiding is not a symmetry), and the twist of this object is not the identity.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- The balance equation for the quadratic form of a bicharacter: the twist of a tensor product
is the tensor product of the twists followed by the double braiding. -/
theorem autOfUnits_quadratic_tensor (x y : Pointed b) :
    (autOfUnits fun g => b.toFun g g : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)).hom.app (x ⊗ y) =
      ((autOfUnits fun g => b.toFun g g : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)).hom.app x ⊗ₘ
        (autOfUnits fun g => b.toFun g g : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)).hom.app y) ≫
        (β_ x y).hom ≫ (β_ y x).hom :=
  hom_ext (by
    simp only [scalar_autOfUnits_hom_app, deg_tensorObj, scalar_comp, scalar_braiding_hom,
      b.map_add_left, b.map_add_right, Units.val_mul]
    erw [scalar_tensorHom, scalar_autOfUnits_hom_app, scalar_autOfUnits_hom_app]
    ring)

/-- The quadratic form of a bicharacter is `1` at `0`: the twist of the unit object is the
identity. -/
theorem autOfUnits_quadratic_unit :
    (autOfUnits fun g => b.toFun g g : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)).hom.app (𝟙_ (Pointed b)) =
      𝟙 (𝟙_ (Pointed b)) :=
  hom_ext (by
    rw [scalar_autOfUnits_hom_app, deg_tensorUnit, Bicharacter.zero_left]
    rfl)

/-- The twist `twistThree` of the bicharacter `2 ^ (x y)` on `ℤ/3` is a balance: its component
at a tensor product is the tensor product of its components followed by the double braiding. -/
theorem twistThree_tensor (x y : Pointed bicharThree) :
    twistThree.hom.app (x ⊗ y) =
      (twistThree.hom.app x ⊗ₘ twistThree.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom :=
  autOfUnits_quadratic_tensor bicharThree x y

/-- The component of the twist `twistThree` at the unit object is the identity. -/
theorem twistThree_unit :
    twistThree.hom.app (𝟙_ (Pointed bicharThree)) = 𝟙 (𝟙_ (Pointed bicharThree)) :=
  autOfUnits_quadratic_unit bicharThree

/-- The braiding of the pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` is not a
symmetry: the double braiding of the object of degree `1` with itself is the scalar `4`. -/
theorem doubleBraiding_bicharThree_ne_id :
    (β_ (⟨1⟩ : Pointed bicharThree) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : Pointed bicharThree) ⟨1⟩).hom ≠
      𝟙 ((⟨1⟩ : Pointed bicharThree) ⊗ ⟨1⟩) := by
  intro h
  have h' := congrArg scalar h
  rw [scalar_comp, scalar_braiding_hom, scalar_id] at h'
  revert h'
  decide

/-- The twist `twistThree` is not the identity: at the object of degree `1` it is the scalar
`2`. -/
theorem twistThree_app_ne_id :
    twistThree.hom.app (⟨1⟩ : Pointed bicharThree) ≠ 𝟙 (⟨1⟩ : Pointed bicharThree) := by
  intro h
  have h' := congrArg scalar h
  rw [twistThree, scalar_autOfUnits_hom_app] at h'
  change ((bicharThree.toFun 1 1 : (ZMod 7)ˣ) : ZMod 7) = 1 at h'
  revert h'
  decide

end Pointed

end TensorCat
