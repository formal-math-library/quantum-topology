/-
The algebra under the graded tensor square of `k[e] / (e ^ 2 - 1)`.
-/
import Canon.Lemmas.Superalgebra.CliffordGrading
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.TensorCoherence

/-!
# The algebra under the graded tensor square of `k[e] / (e ^ 2 - 1)`

Let `k` be a field with `2 ≠ 0` and `C = k[e] / (e ^ 2 - 1)` with `e` odd.  In the graded tensor
square of `C` the elements `e ⊗ 1` and `1 ⊗ e` have square `1` and anticommute, so the algebra
under it is the algebra of `2 × 2` matrices over `k`: `e ⊗ 1` goes to the diagonal matrix with
entries `1`, `-1` and `1 ⊗ e` to the matrix that exchanges the two basis vectors.  The grading
is not seen by the algebra alone.

## Main results

* `BrauerWall.nonempty_algEquiv_cliffordGrading_tensor`: the algebra isomorphism.
-/

universe u

open scoped TensorProduct

namespace BrauerWall

variable {k : Type u} [Field k]

/-- The diagonal matrix with entries `1`, `-1` squares to the identity. -/
theorem diag_one_neg_one_mul_self :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k) * !![1, 0; 0, -1] =
      (1 : k) • (1 : Matrix (Fin 2) (Fin 2) k) + (0 : k) • !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The matrix that exchanges the two basis vectors squares to the identity. -/
theorem swap_matrix_mul_self :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 1, 0] =
      (1 : k) • (1 : Matrix (Fin 2) (Fin 2) k) + (0 : k) • !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The diagonal matrix with entries `1`, `-1` anticommutes with the matrix that exchanges the
two basis vectors. -/
theorem diag_one_neg_one_mul_swap :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 1, 0] =
      -(!![0, 1; 1, 0] * !![1, 0; 0, -1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The algebra under the graded tensor square of `k[e] / (e ^ 2 - 1)`, `e` odd, is the algebra
of `2 × 2` matrices when `2 ≠ 0`: `e ⊗ 1` goes to the diagonal matrix with entries `1`, `-1` and
`1 ⊗ e` to the matrix that exchanges the two basis vectors. -/
theorem nonempty_algEquiv_cliffordGrading_tensor (h2 : (2 : k) ≠ 0) :
    Nonempty ((cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) ≃ₐ[k]
      Matrix (Fin 2) (Fin 2) k) := by
  set f : QuadraticAlgebra k 1 0 →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
    QuadraticAlgebra.lift ⟨!![1, 0; 0, -1], diag_one_neg_one_mul_self⟩
  set g : QuadraticAlgebra k 1 0 →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
    QuadraticAlgebra.lift ⟨!![0, 1; 1, 0], swap_matrix_mul_self⟩
  have hfz : ∀ z : QuadraticAlgebra k 1 0,
      f z = z.re • (1 : Matrix (Fin 2) (Fin 2) k) + z.im • !![1, 0; 0, -1] := fun z => rfl
  have hgz : ∀ z : QuadraticAlgebra k 1 0,
      g z = z.re • (1 : Matrix (Fin 2) (Fin 2) k) + z.im • !![0, 1; 1, 0] := fun z => rfl
  have hanti : ∀ ⦃i j : ZMod 2⦄ (a : cliffordGrading (1 : k) i) (b : cliffordGrading (1 : k) j),
      f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a) := by
    rintro i j ⟨a, ha⟩ ⟨b, hb⟩
    change f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a)
    rw [hfz, hgz]
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
    · rw [mem_cliffordGrading_zero.1 ha, zero_smul, add_zero, mul_zero, uzpow_zero, one_smul,
        smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    · obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
      · rw [mem_cliffordGrading_zero.1 hb, zero_smul, add_zero, zero_mul, uzpow_zero, one_smul,
          smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      · rw [mem_cliffordGrading_one.1 ha, mem_cliffordGrading_one.1 hb, zero_smul, zero_add,
          zero_add, mul_one, uzpow_one, Units.neg_smul, one_smul, smul_mul_assoc,
          mul_smul_comm, smul_mul_assoc, mul_smul_comm, diag_one_neg_one_mul_swap, smul_neg,
          smul_neg, smul_comm]
  set F := GradedTensorProduct.lift (cliffordGrading (1 : k)) (cliffordGrading (1 : k)) f g hanti
    with hF
  have hsurj : Function.Surjective F := by
    intro M
    refine ⟨(⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2⟩ : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (1 : QuadraticAlgebra k 1 0) +
      (⟨(M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2⟩ : QuadraticAlgebra k 1 0) ᵍ⊗ₜ[k]
        (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0), ?_⟩
    rw [map_add, hF, GradedTensorProduct.lift_tmul, GradedTensorProduct.lift_tmul, map_one,
      mul_one, hfz, hfz, hgz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp <;> ring
  have : FiniteDimensional k (cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) :=
    Module.Finite.equiv
      (GradedTensorProduct.of k (cliffordGrading (1 : k)) (cliffordGrading (1 : k)))
  have hdim : Module.finrank k (cliffordGrading (1 : k) ᵍ⊗[k] cliffordGrading (1 : k)) =
      Module.finrank k (Matrix (Fin 2) (Fin 2) k) := by
    rw [← (GradedTensorProduct.of k (cliffordGrading (1 : k))
      (cliffordGrading (1 : k))).finrank_eq, Module.finrank_tensorProduct,
      QuadraticAlgebra.finrank_eq_two, Module.finrank_matrix, Module.finrank_self]
    simp
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) hdim).2 hsurj
  exact ⟨AlgEquiv.ofBijective F ⟨hinj, hsurj⟩⟩

end BrauerWall
