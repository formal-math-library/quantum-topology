import Canon.Lemmas.TensorCat.PointedClasses
import Canon.TensorCat.Modular

/-!
# Twist scalars and S-matrix of the pointed category of a bicharacter

Over a field every object of the category `TensorCat.Pointed b` of a bicharacter `b` on an
abelian group `G` is simple, and the isomorphism classes of simple objects correspond to the
elements of `G` (`Canon.Lemmas.TensorCat.PointedClasses`, which also computes traces,
dimensions and the pairing `s` with respect to an automorphism `θ` of the identity functor).
Here the twist scalars and the entries of the S-matrix are made explicit.

* `TensorCat.Pointed.twistScalar_autOfUnits`: the twist scalars.
* `TensorCat.Pointed.sMatrix_autOfUnits`: the entries of the S-matrix.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

section Field

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- The twist scalar of an object with respect to `θ` is the scalar of `θ_x`. -/
theorem twistScalar_eq_scalar (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (x : Pointed b) :
    twistScalar k θ x = scalar (θ.hom.app x) :=
  endScalar_eq_scalar _

/-- The twist scalar of an object with respect to the automorphism with scalars `t`. -/
theorem twistScalar_autOfUnits (t : G → kˣ) (x : Pointed b) :
    twistScalar k (autOfUnits (b := b) t) x = t x.deg := by
  rw [twistScalar_eq_scalar, scalar_autOfUnits_hom_app]

/-- The entry of the S-matrix at two classes, for the automorphism with scalars `t`. -/
theorem sMatrix_autOfUnits (t : G → kˣ) (a c : SimpleClass (Pointed b)) :
    sMatrix k (autOfUnits (b := b) t) a c =
      b.toFun (simpleClassEquiv a) (simpleClassEquiv c) *
        b.toFun (simpleClassEquiv c) (simpleClassEquiv a) *
        t (simpleClassEquiv a + simpleClassEquiv c) *
        b.toFun (simpleClassEquiv a + simpleClassEquiv c)
          (-(simpleClassEquiv a + simpleClassEquiv c)) := by
  rw [sMatrix, endScalar_eq_scalar, scalar_sPairing, scalar_autOfUnits_hom_app]
  simp only [deg_out, deg_tensorObj]

/-- The pairing `s` of the dual of the representative of a class with the representative of
another class, for the automorphism with scalars `t`. -/
theorem endScalar_sPairing_rightDual_autOfUnits (t : G → kˣ) (a c : SimpleClass (Pointed b)) :
    endScalar k (sPairing (autOfUnits (b := b) t) (a.out)ᘁ c.out) =
      b.toFun (-simpleClassEquiv a) (simpleClassEquiv c) *
        b.toFun (simpleClassEquiv c) (-simpleClassEquiv a) *
        t (-simpleClassEquiv a + simpleClassEquiv c) *
        b.toFun (-simpleClassEquiv a + simpleClassEquiv c)
          (-(-simpleClassEquiv a + simpleClassEquiv c)) := by
  rw [endScalar_eq_scalar, scalar_sPairing, scalar_autOfUnits_hom_app]
  simp only [deg_out, deg_tensorObj, deg_rightDual]

end Field

end Pointed

end TensorCat
