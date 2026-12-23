/-
The pointed modular category of the quadratic form 2^(x^2) on ℤ/3 over ℤ/7.
-/
import Canon.Lemmas.TensorCat.PointedSimples
import Canon.Lemmas.ModularGroup.WeilThree
import Canon.Lemmas.ModularData.ProjectiveRep
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# The pointed category of `ℤ/3` over `ℤ/7`

Over the field `ℤ/7` the element `2` is a primitive cube root of unity, and
`b(x, y) = 2 ^ (x y)` is a bicharacter on `ℤ/3`.  Its pointed braided category, with the twist
`θ_x = b(x, x)` of the quadratic form, has three classes of simple objects, all of dimension
one.  This file computes its matrices: the entry `s_{x^*, y}` is `2 ^ (x y)`, the entry
`s_{x, y}` is `2 ^ (2 x y)`, and the twists are `2 ^ (x ^ 2)`.

* `TensorCat.Pointed.bicharThree`, `TensorCat.Pointed.twistThree`: the bicharacter and twist,
  defined in `Canon.Lemmas.TensorCat.PointedClasses`.
* `TensorCat.Pointed.dualS_twistThree`, `TensorCat.Pointed.diagonal_twistScalar_twistThree`:
  the matrices `(s_{x^*, y})` and `diag θ`, relabelled by `ℤ/3`.
-/

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory Matrix

section

attribute [local instance] fact_prime_seven

/-- The matrix `(s_{x^*, y})` of the example, relabelled by `ℤ/3`, is `(2 ^ (x y))`. -/
theorem dualS_twistThree :
    (fun a c : SimpleClass (Pointed bicharThree) =>
        endScalar (ZMod 7) (sPairing twistThree (a.out)ᘁ c.out)) =
      ModularGroup.weilThreeS.submatrix simpleClassEquiv simpleClassEquiv := by
  funext a c
  rw [twistThree, endScalar_sPairing_rightDual_autOfUnits, Matrix.submatrix_apply,
    ModularGroup.weilThreeS, Matrix.of_apply]
  generalize simpleClassEquiv a = x
  generalize simpleClassEquiv c = y
  revert x y
  decide

/-- The diagonal matrix of the twist scalars of the example, relabelled by `ℤ/3`, is
`diag (2 ^ (x ^ 2))`. -/
theorem diagonal_twistScalar_twistThree :
    (Matrix.diagonal fun a : SimpleClass (Pointed bicharThree) =>
        twistScalar (ZMod 7) twistThree a.out) =
      ModularGroup.weilThreeT.submatrix simpleClassEquiv simpleClassEquiv := by
  rw [ModularGroup.weilThreeT, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext a
  rw [twistThree, twistScalar_autOfUnits, deg_out, Function.comp_apply]
  generalize simpleClassEquiv a = x
  revert x
  decide

/-- The S-matrix `(s_{x, y})` of the example, relabelled by `ℤ/3`, is `(2 ^ (2 x y))`. -/
theorem sMatrix_twistThree :
    sMatrix (ZMod 7) twistThree =
      (Matrix.of fun x y : ZMod 3 => (2 : ZMod 7) ^ (2 * (x * y).val)).submatrix
        simpleClassEquiv simpleClassEquiv := by
  funext a c
  rw [twistThree, sMatrix_autOfUnits, Matrix.submatrix_apply, Matrix.of_apply]
  generalize simpleClassEquiv a = x
  generalize simpleClassEquiv c = y
  revert x y
  decide

/-- The twist scalar of the class of degree `x` is `2 ^ (x ^ 2)`. -/
theorem twistScalar_twistThree (a : SimpleClass (Pointed bicharThree)) :
    twistScalar (ZMod 7) twistThree a.out =
      (2 : ZMod 7) ^ (simpleClassEquiv a * simpleClassEquiv a).val := by
  rw [twistThree, twistScalar_autOfUnits, deg_out]
  generalize simpleClassEquiv a = x
  revert x
  decide

/-- The diagonal matrix of the inverse twist scalars of the example, relabelled by `ℤ/3`, is
`diag (2 ^ (2 x ^ 2))`. -/
theorem diagonal_inv_twistScalar_twistThree :
    (Matrix.diagonal fun a : SimpleClass (Pointed bicharThree) =>
        (twistScalar (ZMod 7) twistThree a.out)⁻¹) =
      (Matrix.diagonal fun x : ZMod 3 => (2 : ZMod 7) ^ (2 * (x * x).val)).submatrix
        simpleClassEquiv simpleClassEquiv := by
  rw [Matrix.submatrix_diagonal_equiv]
  congr 1
  funext a
  rw [twistScalar_twistThree, Function.comp_apply]
  apply inv_eq_of_mul_eq_one_right
  generalize (simpleClassEquiv a * simpleClassEquiv a).val = n
  rw [← pow_add, show n + 2 * n = 3 * n by omega, pow_mul,
    show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow]

/-- No twist scalar of the example vanishes. -/
theorem twistScalar_twistThree_ne_zero (a : SimpleClass (Pointed bicharThree)) :
    twistScalar (ZMod 7) twistThree a.out ≠ 0 := by
  rw [twistScalar_twistThree]
  exact pow_ne_zero _ (by decide)

/-- The first relation of the modular group for the matrices `(s_{x^*, y})` and `diag θ` of the
example: `(S' T)³ = 5 S'²`. -/
theorem dualS_mul_twist_pow_three_twistThree :
    ((Matrix.of fun a c : SimpleClass (Pointed bicharThree) =>
          endScalar (ZMod 7) (sPairing twistThree (a.out)ᘁ c.out)) *
        Matrix.diagonal fun a : SimpleClass (Pointed bicharThree) =>
          twistScalar (ZMod 7) twistThree a.out) ^ 3 =
      (5 : ZMod 7) • (Matrix.of fun a c : SimpleClass (Pointed bicharThree) =>
        endScalar (ZMod 7) (sPairing twistThree (a.out)ᘁ c.out)) ^ 2 := by
  have hS : (Matrix.of fun a c : SimpleClass (Pointed bicharThree) =>
      endScalar (ZMod 7) (sPairing twistThree (a.out)ᘁ c.out)) =
      ModularGroup.weilThreeS.submatrix simpleClassEquiv simpleClassEquiv := dualS_twistThree
  rw [hS, diagonal_twistScalar_twistThree, Matrix.submatrix_mul_equiv,
    ModularData.submatrix_equiv_pow, ModularData.submatrix_equiv_pow,
    ModularGroup.weilThreeS_mul_weilThreeT_pow_three, Matrix.submatrix_smul]
  rfl

/-- The second relation of the modular group for the matrix `(s_{x^*, y})` of the example:
`S'⁴ = 2`. -/
theorem dualS_pow_four_twistThree :
    (Matrix.of fun a c : SimpleClass (Pointed bicharThree) =>
        endScalar (ZMod 7) (sPairing twistThree (a.out)ᘁ c.out)) ^ 4 =
      (2 : ZMod 7) • (1 : Matrix (SimpleClass (Pointed bicharThree))
        (SimpleClass (Pointed bicharThree)) (ZMod 7)) := by
  have hS : (Matrix.of fun a c : SimpleClass (Pointed bicharThree) =>
      endScalar (ZMod 7) (sPairing twistThree (a.out)ᘁ c.out)) =
      ModularGroup.weilThreeS.submatrix simpleClassEquiv simpleClassEquiv := dualS_twistThree
  rw [hS, ModularData.submatrix_equiv_pow, ModularGroup.weilThreeS_pow_four]
  exact (ModularData.submatrix_equiv_eq_smul_one_iff _ _ _).2 rfl

/-- For the trivial bicharacter and the trivial twist every entry `s_{x^*, y}` is `1`. -/
theorem dualS_bicharOne (a c : SimpleClass (Pointed bicharOne)) :
    endScalar (ZMod 7) (sPairing (autOfUnits (b := bicharOne) fun _ => 1) (a.out)ᘁ c.out) = 1 := by
  rw [endScalar_sPairing_rightDual_autOfUnits]
  simp [bicharOne]

end

end Pointed

end TensorCat
