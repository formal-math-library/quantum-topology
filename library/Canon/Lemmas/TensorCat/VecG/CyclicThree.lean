/-
Graded vector spaces of ℤ/3 over ℤ/7 with the cyclic abelian 3-cocycle of 2.
-/
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.Pointed
import Canon.TensorCat.Modular
import Canon.Lemmas.ModularGroup.WeilThree
import Canon.Lemmas.ModularData.ProjectiveRep
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Graded vector spaces of `ℤ/3` over `ℤ/7`

Over the field `ℤ/7` the element `2` is a primitive cube root of unity.  The cyclic abelian
3-cocycle of `2` on `ℤ/3` has braiding scalars `c(x, y) = 2 ^ (x y)`; the braided category of
graded vector spaces it defines, with the twist `θ_x = c(x, x)`, is a modular category with
three classes of simple objects, all of dimension one, and the class of `1` is not self-dual.
This file computes its matrices: the entry `s_{x^*, y}` is `2 ^ (x y)`, the entry `s_{x, y}` is
`2 ^ (2 x y)`, and the twists are `2 ^ (x ^ 2)`.

* `TensorCat.VecG.cyclicThree`: the abelian 3-cocycle.
* `TensorCat.VecG.ClassThree`, `TensorCat.VecG.classEquivThree`: the classes of simple objects,
  relabelled by `ℤ/3`.
* `TensorCat.VecG.isModular_cyclicThree`: the category is modular.
* `TensorCat.VecG.dualS_cyclicThree`, `TensorCat.VecG.diagonal_twistScalar_cyclicThree`:
  the matrices `(s_{x^*, y})` and `diag θ`, relabelled by `ℤ/3`.
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory Matrix groupCohomology groupCohomology.mulAbelianCocycles₃

section

attribute [local instance] Pointed.fact_prime_seven

/-- The cyclic abelian 3-cocycle of `2` on `ℤ/3` with values in the units of `ℤ/7`: its
braiding scalars are `c(x, y) = 2 ^ (x y)`. -/
def cyclicThree : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) (ZMod 7)ˣ :=
  cyclic Pointed.cubeRootSeven (by decide) (by decide)

/-- The type of the classes of simple objects of the example. -/
abbrev ClassThree : Type _ := SimpleClass (VecG (ZMod 7) (toCocycle cyclicThree))

/-- The classes of simple objects of the example are the elements of `ℤ/3`. -/
noncomputable def classEquivThree : ClassThree ≃ ZMod 3 :=
  (simpleClassEquiv (ZMod 7) (toCocycle cyclicThree)).symm.trans Multiplicative.toAdd

/-- The three classes of simple objects of the example, as a finite type. -/
noncomputable abbrev fintypeClassThree : Fintype ClassThree :=
  Fintype.ofEquiv _ classEquivThree.symm

/-- The relabelling sends the class of the object of degree `g` to `g`. -/
theorem classEquivThree_simpleClassEquiv (g : Multiplicative (ZMod 3)) :
    classEquivThree (simpleClassEquiv (ZMod 7) (toCocycle cyclicThree) g) = g.toAdd := by
  rw [classEquivThree, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The example is a modular category. -/
theorem isModular_cyclicThree : IsModular (ZMod 7) (twist cyclicThree) :=
  ⟨⟨inferInstance, isRibbon_twist cyclicThree⟩, inferInstance,
    (nondegenerate_endScalar_sPairing_twist_iff cyclicThree).2 (by decide)⟩

/-- The matrix `(s_{x^*, y})` of the example, relabelled by `ℤ/3`, is `(2 ^ (x y))`. -/
theorem dualS_cyclicThree :
    (fun a c : ClassThree =>
        endScalar (ZMod 7) (sPairing (twist cyclicThree) (a.out)ᘁ c.out)) =
      ModularGroup.weilThreeS.submatrix classEquivThree classEquivThree := by
  funext a c
  obtain ⟨g, rfl⟩ := (simpleClassEquiv (ZMod 7) (toCocycle cyclicThree)).surjective a
  obtain ⟨h, rfl⟩ := (simpleClassEquiv (ZMod 7) (toCocycle cyclicThree)).surjective c
  rw [endScalar_sPairing_twist_rightDual_out, Matrix.submatrix_apply, ModularGroup.weilThreeS,
    Matrix.of_apply, classEquivThree_simpleClassEquiv, classEquivThree_simpleClassEquiv]
  revert g h
  decide

/-- The S-matrix `(s_{x, y})` of the example, relabelled by `ℤ/3`, is `(2 ^ (2 x y))`. -/
theorem sMatrix_cyclicThree :
    sMatrix (ZMod 7) (twist cyclicThree) =
      (Matrix.of fun x y : ZMod 3 => (2 : ZMod 7) ^ (2 * (x * y).val)).submatrix
        classEquivThree classEquivThree := by
  funext a c
  obtain ⟨g, rfl⟩ := (simpleClassEquiv (ZMod 7) (toCocycle cyclicThree)).surjective a
  obtain ⟨h, rfl⟩ := (simpleClassEquiv (ZMod 7) (toCocycle cyclicThree)).surjective c
  rw [sMatrix, endScalar_sPairing_twist_out, Matrix.submatrix_apply, Matrix.of_apply,
    classEquivThree_simpleClassEquiv, classEquivThree_simpleClassEquiv]
  revert g h
  decide

/-- The twist scalar of the class of degree `x` is `2 ^ (x ^ 2)`. -/
theorem twistScalar_cyclicThree (a : ClassThree) :
    twistScalar (ZMod 7) (twist cyclicThree) a.out =
      (2 : ZMod 7) ^ (classEquivThree a * classEquivThree a).val := by
  obtain ⟨g, rfl⟩ := (simpleClassEquiv (ZMod 7) (toCocycle cyclicThree)).surjective a
  rw [twistScalar, endScalar_twist_out, classEquivThree_simpleClassEquiv]
  revert g
  decide

/-- No twist scalar of the example vanishes. -/
theorem twistScalar_cyclicThree_ne_zero (a : ClassThree) :
    twistScalar (ZMod 7) (twist cyclicThree) a.out ≠ 0 := by
  rw [twistScalar_cyclicThree]
  exact pow_ne_zero _ (by decide)

variable [DecidableEq ClassThree]

/-- The diagonal matrix of the twist scalars of the example, relabelled by `ℤ/3`, is
`diag (2 ^ (x ^ 2))`. -/
theorem diagonal_twistScalar_cyclicThree :
    (Matrix.diagonal fun a : ClassThree => twistScalar (ZMod 7) (twist cyclicThree) a.out) =
      ModularGroup.weilThreeT.submatrix classEquivThree classEquivThree := by
  rw [ModularGroup.weilThreeT, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext a
  rw [twistScalar_cyclicThree, Function.comp_apply]

/-- The diagonal matrix of the inverse twist scalars of the example, relabelled by `ℤ/3`, is
`diag (2 ^ (2 x ^ 2))`. -/
theorem diagonal_inv_twistScalar_cyclicThree :
    (Matrix.diagonal fun a : ClassThree =>
        (twistScalar (ZMod 7) (twist cyclicThree) a.out)⁻¹) =
      (Matrix.diagonal fun x : ZMod 3 => (2 : ZMod 7) ^ (2 * (x * x).val)).submatrix
        classEquivThree classEquivThree := by
  rw [Matrix.submatrix_diagonal_equiv]
  congr 1
  funext a
  rw [twistScalar_cyclicThree, Function.comp_apply]
  apply inv_eq_of_mul_eq_one_right
  generalize (classEquivThree a * classEquivThree a).val = n
  rw [← pow_add, show n + 2 * n = 3 * n by omega, pow_mul,
    show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow]

variable [Fintype ClassThree]

/-- The first relation of the modular group for the matrices `(s_{x^*, y})` and `diag θ` of the
example: `(S' T)³ = 5 S'²`. -/
theorem dualS_mul_twist_pow_three_cyclicThree :
    ((Matrix.of fun a c : ClassThree =>
          endScalar (ZMod 7) (sPairing (twist cyclicThree) (a.out)ᘁ c.out)) *
        Matrix.diagonal fun a : ClassThree =>
          twistScalar (ZMod 7) (twist cyclicThree) a.out) ^ 3 =
      (5 : ZMod 7) • (Matrix.of fun a c : ClassThree =>
        endScalar (ZMod 7) (sPairing (twist cyclicThree) (a.out)ᘁ c.out)) ^ 2 := by
  have hS : (Matrix.of fun a c : ClassThree =>
      endScalar (ZMod 7) (sPairing (twist cyclicThree) (a.out)ᘁ c.out)) =
      ModularGroup.weilThreeS.submatrix classEquivThree classEquivThree := dualS_cyclicThree
  rw [hS, diagonal_twistScalar_cyclicThree, Matrix.submatrix_mul_equiv,
    ModularData.submatrix_equiv_pow, ModularData.submatrix_equiv_pow,
    ModularGroup.weilThreeS_mul_weilThreeT_pow_three, Matrix.submatrix_smul]
  rfl

/-- The second relation of the modular group for the matrix `(s_{x^*, y})` of the example:
`S'⁴ = 2`. -/
theorem dualS_pow_four_cyclicThree :
    (Matrix.of fun a c : ClassThree =>
        endScalar (ZMod 7) (sPairing (twist cyclicThree) (a.out)ᘁ c.out)) ^ 4 =
      (2 : ZMod 7) • (1 : Matrix ClassThree ClassThree (ZMod 7)) := by
  have hS : (Matrix.of fun a c : ClassThree =>
      endScalar (ZMod 7) (sPairing (twist cyclicThree) (a.out)ᘁ c.out)) =
      ModularGroup.weilThreeS.submatrix classEquivThree classEquivThree := dualS_cyclicThree
  rw [hS, ModularData.submatrix_equiv_pow, ModularGroup.weilThreeS_pow_four]
  exact (ModularData.submatrix_equiv_eq_smul_one_iff _ _ _).2 rfl

end

end VecG

end TensorCat
