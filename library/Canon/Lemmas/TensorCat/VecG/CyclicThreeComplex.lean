import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.AbelianCocycle.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Graded vector spaces of `ℤ/3` over the complex numbers

Let `ω = exp (2 π i / 3)`.  The cyclic abelian 3-cocycle of `ω` on `ℤ/3` has trivial associator
and braiding scalars `c(x, y) = ω ^ (x y)`; the braided category of graded vector spaces that it
defines, with the twist `θ_x = c(x, x)`, is a modular category over the complex numbers with
three classes of simple objects, all of dimension one.  The class of degree `1` is not its own
dual, and the two S-matrices differ: `(s_{x^*, y}) = (ω ^ (x y))` and
`(s_{x, y}) = (ω ^ (2 x y))`.  The T-matrix is `diag (1, ω, ω)`.

## Main declarations

* `TensorCat.VecG.cyclicThreeComplex`: the abelian 3-cocycle.
* `TensorCat.VecG.isModular_cyclicThreeComplex`: the category is modular.
* `TensorCat.VecG.dualSMatrix_cyclicThreeComplex`, `TensorCat.VecG.sMatrix_cyclicThreeComplex`,
  `TensorCat.VecG.twistMatrix_cyclicThreeComplex`: the entries of the three matrices.
* `TensorCat.VecG.dual_classThreeComplex_ne`: the class of degree `1` is not its own dual.
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory Matrix groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The primitive cube root of unity `exp (2 π i / 3)`, as a unit of the complex numbers. -/
noncomputable def cubeRootUnit : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) (Complex.exp_ne_zero _)

theorem isPrimitiveRoot_cubeRootUnit : IsPrimitiveRoot cubeRootUnit 3 := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  exact Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem cubeRootUnit_pow_three : cubeRootUnit ^ 3 = 1 :=
  isPrimitiveRoot_cubeRootUnit.pow_eq_one

theorem orderOf_cubeRootUnit : orderOf cubeRootUnit = 3 :=
  isPrimitiveRoot_cubeRootUnit.eq_orderOf.symm

/-- Two powers of the cube root of unity agree exactly when the exponents are congruent modulo
three. -/
theorem cubeRootUnit_pow_eq_pow_iff {m n : ℕ} :
    cubeRootUnit ^ m = cubeRootUnit ^ n ↔ m ≡ n [MOD 3] := by
  rw [pow_eq_pow_iff_modEq, orderOf_cubeRootUnit]

/-- The cyclic abelian 3-cocycle of `ω = exp (2 π i / 3)` on `ℤ/3` with values in the units of
the complex numbers: its braiding scalars are `c(x, y) = ω ^ (x y)`. -/
noncomputable def cyclicThreeComplex : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  cyclic cubeRootUnit (by rw [pow_mul', cubeRootUnit_pow_three, one_pow])
    (by rw [pow_mul, cubeRootUnit_pow_three, one_pow])

theorem cyclicThreeComplex_braid (g h : Multiplicative (ZMod 3)) :
    cyclicThreeComplex.1.2 g h = cubeRootUnit ^ (g.toAdd.val * h.toAdd.val) := rfl

/-- The type of the classes of simple objects of the example. -/
abbrev ClassThreeComplex : Type _ := SimpleClass (VecG ℂ (toCocycle cyclicThreeComplex))

/-- The class of the one-dimensional object of degree `g` of the example. -/
noncomputable def classThreeComplex (g : Multiplicative (ZMod 3)) : ClassThreeComplex :=
  simpleClassEquiv ℂ (toCocycle cyclicThreeComplex) g

theorem classThreeComplex_surjective : Function.Surjective classThreeComplex :=
  (simpleClassEquiv ℂ (toCocycle cyclicThreeComplex)).surjective

theorem classThreeComplex_injective : Function.Injective classThreeComplex :=
  (simpleClassEquiv ℂ (toCocycle cyclicThreeComplex)).injective

/-- The three classes of simple objects of the example, as a finite type. -/
noncomputable abbrev fintypeClassThreeComplex : Fintype ClassThreeComplex :=
  Fintype.ofEquiv _ (simpleClassEquiv ℂ (toCocycle cyclicThreeComplex))

/-- The example is a modular category: `ω ^ 2` has order three. -/
theorem isModular_cyclicThreeComplex : IsModular ℂ (twist cyclicThreeComplex) := by
  refine ⟨⟨inferInstance, isRibbon_twist cyclicThreeComplex⟩, inferInstance,
    (nondegenerate_endScalar_sPairing_twist_iff cyclicThreeComplex).2 ?_⟩
  refine (cyclicBraid_radical_trivial_iff cubeRootUnit
    (by rw [pow_mul', cubeRootUnit_pow_three, one_pow])).2 ?_
  rw [Nat.Coprime.orderOf_pow (by rw [orderOf_cubeRootUnit]; decide), orderOf_cubeRootUnit]

/-- The twist of the class of degree `x` is `ω ^ (x ^ 2)`. -/
theorem twistScalar_classThreeComplex (g : Multiplicative (ZMod 3)) :
    twistScalar ℂ (twist cyclicThreeComplex) (classThreeComplex g).out =
      (cubeRootUnit : ℂ) ^ (g.toAdd.val * g.toAdd.val) := by
  rw [twistScalar, classThreeComplex, endScalar_twist_out, cyclicThreeComplex_braid,
    Units.val_pow_eq_pow_val]

/-- The entries `s_{x^*, y}` of the example are `ω ^ (x y)`. -/
theorem endScalar_sPairing_rightDual_classThreeComplex (g h : Multiplicative (ZMod 3)) :
    endScalar ℂ (sPairing (twist cyclicThreeComplex) ((classThreeComplex g).out)ᘁ
      (classThreeComplex h).out) = (cubeRootUnit : ℂ) ^ (g.toAdd.val * h.toAdd.val) := by
  rw [classThreeComplex, classThreeComplex, endScalar_sPairing_twist_rightDual_out,
    cyclicThreeComplex_braid, cyclicThreeComplex_braid, ← Units.val_mul, ← pow_add,
    ← Units.val_pow_eq_pow_val]
  congr 1
  rw [cubeRootUnit_pow_eq_pow_iff]
  revert g h
  decide

/-- The entries `s_{x, y}` of the example, without the dual, are `ω ^ (2 x y)`. -/
theorem endScalar_sPairing_classThreeComplex (g h : Multiplicative (ZMod 3)) :
    endScalar ℂ (sPairing (twist cyclicThreeComplex) (classThreeComplex g).out
      (classThreeComplex h).out) = (cubeRootUnit : ℂ) ^ (2 * (g.toAdd.val * h.toAdd.val)) := by
  rw [classThreeComplex, classThreeComplex, endScalar_sPairing_twist_out,
    cyclicThreeComplex_braid, cyclicThreeComplex_braid, ← Units.val_mul, ← pow_add,
    ← Units.val_pow_eq_pow_val]
  congr 1
  rw [cubeRootUnit_pow_eq_pow_iff]
  revert g h
  decide

/-- The S-matrix `(s_{x^*, y})` of the example is `(ω ^ (x y))`. -/
theorem dualSMatrix_cyclicThreeComplex (g h : Multiplicative (ZMod 3)) :
    dualSMatrix ℂ (twist cyclicThreeComplex) (classThreeComplex g) (classThreeComplex h) =
      (cubeRootUnit : ℂ) ^ (g.toAdd.val * h.toAdd.val) :=
  endScalar_sPairing_rightDual_classThreeComplex g h

/-- The S-matrix `(s_{x, y})` of the example, without the dual, is `(ω ^ (2 x y))`. -/
theorem sMatrix_cyclicThreeComplex (g h : Multiplicative (ZMod 3)) :
    sMatrix ℂ (twist cyclicThreeComplex) (classThreeComplex g) (classThreeComplex h) =
      (cubeRootUnit : ℂ) ^ (2 * (g.toAdd.val * h.toAdd.val)) :=
  endScalar_sPairing_classThreeComplex g h

/-- The T-matrix of the example is diagonal, with the twists `ω ^ (x ^ 2)`. -/
theorem twistMatrix_cyclicThreeComplex [DecidableEq ClassThreeComplex]
    (g h : Multiplicative (ZMod 3)) :
    twistMatrix ℂ (twist cyclicThreeComplex) (classThreeComplex g) (classThreeComplex h) =
      if g = h then (cubeRootUnit : ℂ) ^ (g.toAdd.val * g.toAdd.val) else 0 := by
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, twistMatrix_apply_self, twistScalar_classThreeComplex]
  · rw [if_neg hgh, twistMatrix_apply_ne]
    exact fun h' => hgh (classThreeComplex_injective h')

/-- The class of degree `1` of the example is not its own dual: the entries `s_{1^*, 1} = ω`
and `s_{1, 1} = ω ^ 2` differ. -/
theorem dual_classThreeComplex_ne :
    SimpleClass.dual ℂ (classThreeComplex (Multiplicative.ofAdd 1)) ≠
      classThreeComplex (Multiplicative.ofAdd 1) := by
  intro h
  have h1 := dualSMatrix_apply_eq_sMatrix ℂ (twist cyclicThreeComplex)
    (classThreeComplex (Multiplicative.ofAdd 1)) (classThreeComplex (Multiplicative.ofAdd 1))
  rw [h, dualSMatrix_cyclicThreeComplex, sMatrix_cyclicThreeComplex,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    cubeRootUnit_pow_eq_pow_iff] at h1
  revert h1
  decide

end VecG

end TensorCat
