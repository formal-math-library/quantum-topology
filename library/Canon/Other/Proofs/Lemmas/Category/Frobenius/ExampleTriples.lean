/-
Examples of Frobenius triples.
-/
import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius triples on the ground ring and on matrices

These examples do not rest on the definition of a Frobenius object, so that the tests of that
definition can share them.
-/

namespace Canon.Examples.Frobenius

universe u

open TensorProduct

variable {k : Type u} [CommRing k]

/-- The ground ring with counit multiplication by a unit. -/
noncomputable def scaledPair (c : kˣ) : FrobeniusTriple k k where
  counit := (c : k) • (LinearMap.id : k →ₗ[k] k)
  copairing := (↑c⁻¹ : k) ⊗ₜ[k] (1 : k)
  central a := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simpa [mul_comm a] using smul_tmul a (↑c⁻¹ : k) (1 : k)
  counit_left := by simp
  counit_right := by simp

section Matrices

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The sum of `E_ij ⊗ E_ji`. -/
noncomputable def matrixElement : Matrix n n k ⊗[k] Matrix n n k :=
  ∑ i, ∑ j, Matrix.single i j (1 : k) ⊗ₜ[k] Matrix.single j i (1 : k)

noncomputable def matrixPair : FrobeniusTriple k (Matrix n n k) where
  counit := Matrix.traceLinearMap n k k
  copairing := matrixElement (k := k) (n := n)
  central a := by
    induction a using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => simp [add_tmul, tmul_add, add_mul, mul_add, hx, hy]
    | h_std_basis p q r =>
      simp only [matrixElement, Finset.mul_sum, Finset.sum_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      have hl : ∀ i ≠ q, ∀ j : n, Matrix.single p q r * Matrix.single i j (1 : k) = 0 := fun i hi
          j => by
        simp [hi.symm]
      have hr : ∀ i ≠ p, ∀ j : n, Matrix.single j i (1 : k) * Matrix.single p q r = 0 := fun i hi
          j => by
        simp [hi]
      refine (Finset.sum_eq_single_of_mem q (Finset.mem_univ _) fun i _ hi =>
        Finset.sum_eq_zero fun j _ => by rw [hl i hi j, zero_tmul]).trans
          (Eq.trans ?_ (Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun i _ hi =>
            Finset.sum_eq_zero fun j _ => by rw [hr i hi j, tmul_zero]).symm)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, one_mul,
        show Matrix.single p j r = r • Matrix.single p j (1 : k) by simp [Matrix.smul_single],
        show Matrix.single j q r = r • Matrix.single j q (1 : k) by simp [Matrix.smul_single],
        smul_tmul]
  counit_left := by
    simp [matrixElement, map_sum, ← Matrix.sum_single_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i] <;> simp +contextual [Matrix.trace_single_eq_of_ne, eq_comm]
  counit_right := by
    simp [matrixElement, map_sum, ← Matrix.sum_single_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i] <;> simp +contextual [Matrix.trace_single_eq_of_ne, eq_comm]

end Matrices

end Canon.Examples.Frobenius
