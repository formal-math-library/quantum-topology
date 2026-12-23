/-
Tests for the Cartan data of types `B₂` and `G₂`.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.SmallRank
import Canon.RootSystem.Witnesses.SmallRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the Cartan data of rank two

The invariant forms of `B₂` and `G₂`: the squared lengths of the simple roots are `2, 4` and
`2, 6`, the first root short, and their products `-2` and `-3`; the determinants of the Cartan
matrices are `2` and `1`, and both data are of finite type, unlike the affine datum.  They have `8`
and `12` roots, and the product of the two simple reflections has order `4` and `6`.
-/

namespace QuantumGroup.CartanExamplesSanity

open CartanDatum

/-- In type `B₂` the form is `(2, -2; -2, 4)`: the first simple root is short. -/
theorem pairing_typeB2 :
    typeB2.pairing 0 0 = 2 ∧ typeB2.pairing 0 1 = -2 ∧ typeB2.pairing 1 0 = -2 ∧
      typeB2.pairing 1 1 = 4 := by
  decide

/-- In type `G₂` the form is `(2, -3; -3, 6)`: the first simple root is short. -/
theorem pairing_typeG2 :
    typeG2.pairing 0 0 = 2 ∧ typeG2.pairing 0 1 = -3 ∧ typeG2.pairing 1 0 = -3 ∧
      typeG2.pairing 1 1 = 6 := by
  decide

/-- The Cartan integers of the two types have the products `2` and `3`. -/
theorem cartan_products :
    typeB2.cartan 0 1 * typeB2.cartan 1 0 = 2 ∧ typeG2.cartan 0 1 * typeG2.cartan 1 0 = 3 := by
  decide

/-- The determinants of the Cartan matrices are `2` and `1`; that of the affine datum is `0`. -/
theorem det_values :
    typeB2.cartan.det = 2 ∧ typeG2.cartan.det = 1 ∧ affineA1.cartan.det = 0 := by
  simp only [Matrix.det_fin_two]
  decide

/-- Neither datum is symmetric. -/
theorem not_isSymmetric : ¬ typeB2.IsSymmetric ∧ ¬ typeG2.IsSymmetric :=
  ⟨fun h => absurd (h 1) (by decide), fun h => absurd (h 1) (by decide)⟩

/-- Both data are of finite type and indecomposable: they belong to simple Lie algebras. -/
theorem isFiniteType_and_isIndecomposable :
    (typeB2.IsFiniteType ∧ typeB2.IsIndecomposable) ∧
      typeG2.IsFiniteType ∧ typeG2.IsIndecomposable :=
  ⟨typeB2_isFiniteType_and_isIndecomposable, typeG2_isFiniteType_and_isIndecomposable⟩

/-- There are eight roots of type `B₂` and twelve of type `G₂`. -/
theorem ncard_roots : typeB2.roots.ncard = 8 ∧ typeG2.roots.ncard = 12 := by
  constructor
  · rw [show typeB2.roots = ↑[![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]].toFinset by ext β; simp [mem_roots_typeB2], Set.ncard_coe_finset]
    decide
  · rw [show typeG2.roots = ↑[![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0],
      ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]].toFinset by
        ext β; simp [mem_roots_typeG2], Set.ncard_coe_finset]
    decide

/-- The product of the two simple reflections has order `4` in type `B₂`: the Weyl group is that
of the square. -/
theorem orderOf_typeB2 :
    orderOf (typeB2.weightReflection 0 * typeB2.weightReflection 1) = 4 := by
  have h0 : typeB2.simpleRoot 0 = ![2, -1] := by decide
  have h1 : typeB2.simpleRoot 1 = ![-2, 2] := by decide
  generalize hr : typeB2.weightReflection 0 * typeB2.weightReflection 1 = r
  have h (x) : r x = ![-x 0 - 2 * x 1, x 0 + x 1] := by
    ext j
    fin_cases j <;> simp [← hr, weightReflection_apply, simpleReflection, h0, h1, Matrix.vecHead,
      Matrix.vecTail] <;> ring
  have h2 (x) : (r ^ 2) x = -x := by
    rw [pow_two, LinearEquiv.mul_apply, h, h]
    ext j
    fin_cases j <;> simp <;> ring
  refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h' => ?_) (LinearEquiv.ext fun x => ?_)
  · simpa using (congrFun (h2 1) 0).symm.trans (congrFun (LinearEquiv.congr_fun h' 1) 0)
  · rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, pow_two, LinearEquiv.mul_apply, h2, h2]
    simp

/-- The product of the two simple reflections has order `6` in type `G₂`: the Weyl group is that
of the hexagon. -/
theorem orderOf_typeG2 :
    orderOf (typeG2.weightReflection 0 * typeG2.weightReflection 1) = 6 := by
  have h0 : typeG2.simpleRoot 0 = ![2, -1] := by decide
  have h1 : typeG2.simpleRoot 1 = ![-3, 2] := by decide
  generalize hr : typeG2.weightReflection 0 * typeG2.weightReflection 1 = r
  have h (x) : r x = ![-x 0 - 3 * x 1, x 0 + 2 * x 1] := by
    ext j
    fin_cases j <;> simp [← hr, weightReflection_apply, simpleReflection, h0, h1, Matrix.vecHead,
      Matrix.vecTail] <;> ring
  have h2 (x) : (r ^ 2) x = r x - x := by
    rw [pow_two, LinearEquiv.mul_apply, h, h]
    ext j
    fin_cases j <;> simp <;> ring
  have h3 (x) : (r ^ 3) x = -x := by
    rw [pow_succ', LinearEquiv.mul_apply, h2, map_sub, ← LinearEquiv.mul_apply, ← pow_two, h2]
    abel
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (LinearEquiv.ext fun x => ?_)
    fun p hp hdvd h' => ?_
  · rw [show 6 = 3 * 2 from rfl, pow_mul, pow_two, LinearEquiv.mul_apply, h3, h3]
    simp
  · obtain rfl | rfl : p = 2 ∨ p = 3 := by
      have := (Nat.Prime.dvd_mul hp).1 (show p ∣ 2 * 3 from hdvd)
      simpa [Nat.prime_dvd_prime_iff_eq hp, Nat.prime_two, Nat.prime_three] using this
    · simpa using (congrFun (h3 1) 0).symm.trans (congrFun (LinearEquiv.congr_fun h' 1) 0)
    · have := (congrFun (h2 1) 0).symm.trans (congrFun (LinearEquiv.congr_fun h' 1) 0)
      rw [h] at this
      simp at this

/-- The datum `Witness.typeB2` of the tests of root systems is `typeB2` with the two simple roots
exchanged. -/
theorem witness_typeB2 :
    (∀ i j, Witness.typeB2.cartan i j = typeB2.cartan i.rev j.rev) ∧
      ∀ i, Witness.typeB2.d i = typeB2.d i.rev := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl

end QuantumGroup.CartanExamplesSanity
