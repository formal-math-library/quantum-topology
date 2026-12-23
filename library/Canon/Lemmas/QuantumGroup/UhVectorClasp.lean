/-
The clasp element of the h-adic quantum group of rank one in the vector representation.
-/
import Canon.Hadic.Core
import Canon.Lemmas.QuantumGroup.UhVectorContract

/-!
# The clasp element in the vector representation

The clasp element `(S ⊗̂ id)(R₂₁ R)` of a topological ribbon Hopf algebra is computed in the
tensor square of a matrix representation from the image of `R`: the flip of the two factors
becomes the exchange of the two factors of the Kronecker product, and `S ⊗̂ id` the map induced
on the first factor.  For the `h`-adic quantum group `QuantumGroup.UhB k C t` of rank one and
its vector representation this gives the matrix of the clasp element.

## Main definitions

* `Hadic.kroneckerSwap`: the exchange of the two factors of the Kronecker product.
* `Hadic.kroneckerMapLeft φ`: the linear map with `A ⊗ₖ B ↦ φ A ⊗ₖ B`.

## Main results

* `Hadic.tensorRep_claspElement`: the image of the clasp element in the tensor square of a
  matrix representation.
* `Hadic.kroneckerMapLeft_dualConj_swap_mul`: the matrix obtained from
  `diag (x, y, y, x) (1 + c • F ⊗ E)`.
* `QuantumGroup.UhB.tensorRep_claspElement_rankOne`: the image of the clasp element of a
  two-tensor with such an image, in the vector representation.
* `QuantumGroup.UhB.tensorRep_diagonalPart`: the image of the Cartan part `D`.
* `QuantumGroup.UhB.tensorRep_claspElement_rMatrixOp_singleton`,
  `QuantumGroup.UhB.tensorRep_claspElement_mul_diagonalPart_sq`: the images of the clasp element
  `c` of the R-matrix along the one-letter word and of `c D²`, with `v = q ^ d`.
* `QuantumGroup.UhB.tensorRep_claspElement_id_apply`,
  `QuantumGroup.UhB.tensorRep_claspElement_comm_apply`,
  `QuantumGroup.UhB.tensorRep_claspElement_rMatrixOp_nil_apply`,
  `QuantumGroup.UhB.tensorRep_claspElement_mul_apply`: entries of the images of variants of
  these elements, which tell them from `c` and `c D²`.
-/

open PowerSeries
open scoped TensorProduct Kronecker

namespace Hadic

section Kronecker

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The exchange of the two factors of the Kronecker product, an automorphism of the algebra of
matrices indexed by pairs. -/
def kroneckerSwap : Matrix (n × n) (n × n) R ≃ₐ[R] Matrix (n × n) (n × n) R :=
  Matrix.reindexAlgEquiv R R (Equiv.prodComm n n)

/-- The entry of `kroneckerSwap N` at `((i, j), (k, l))` is the entry of `N` at `((j, i), (l, k))`.
-/
theorem kroneckerSwap_apply (N : Matrix (n × n) (n × n) R) (i j k l : n) :
    kroneckerSwap N (i, j) (k, l) = N (j, i) (l, k) :=
  rfl

/-- The exchange `kroneckerSwap` sends a Kronecker product `A ⊗ₖ B` to `B ⊗ₖ A`. -/
theorem kroneckerSwap_kronecker (A B : Matrix n n R) :
    kroneckerSwap (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [kroneckerSwap_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, mul_comm]

/-- The linear map on matrices indexed by pairs that sends a Kronecker product `A ⊗ₖ B` to
`φ A ⊗ₖ B`, for a linear map `φ` of the matrix algebra. -/
noncomputable def kroneckerMapLeft (φ : Matrix n n R →ₗ[R] Matrix n n R) :
    Matrix (n × n) (n × n) R →ₗ[R] Matrix (n × n) (n × n) R :=
  (kroneckerLinearEquiv n n n n R).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id ∘ₗ
    (kroneckerLinearEquiv n n n n R).symm.toLinearMap

/-- The map `kroneckerMapLeft φ` sends a Kronecker product `A ⊗ₖ B` to `φ A ⊗ₖ B`. -/
theorem kroneckerMapLeft_kronecker (φ : Matrix n n R →ₗ[R] Matrix n n R) (A B : Matrix n n R) :
    kroneckerMapLeft φ (A ⊗ₖ B) = φ A ⊗ₖ B := by
  simp [kroneckerMapLeft]

/-- A matrix indexed by pairs is the sum of the Kronecker products of the matrix units with its
blocks. -/
theorem eq_sum_single_kronecker (N : Matrix (n × n) (n × n) R) :
    N = ∑ a, ∑ b, (Matrix.single a b (1 : R)) ⊗ₖ (Matrix.of fun j l => N (a, j) (b, l)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
    (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ k) h)]
  simp

/-- The entries of the image of a matrix under the map induced on the first factor. -/
theorem kroneckerMapLeft_apply (φ : Matrix n n R →ₗ[R] Matrix n n R)
    (N : Matrix (n × n) (n × n) R) (i j k l : n) :
    kroneckerMapLeft φ N (i, j) (k, l) =
      ∑ a, ∑ b, φ (Matrix.single a b (1 : R)) i k * N (a, j) (b, l) := by
  conv_lhs => rw [eq_sum_single_kronecker N]
  simp only [map_sum, kroneckerMapLeft_kronecker, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply]

/-- Exchanging the two factors twice gives the matrix back. -/
theorem kroneckerSwap_kroneckerSwap (N : Matrix (n × n) (n × n) R) :
    kroneckerSwap (kroneckerSwap N) = N :=
  rfl

/-- The map induced on the first factor by the identity is the identity. -/
theorem kroneckerMapLeft_id (N : Matrix (n × n) (n × n) R) :
    kroneckerMapLeft LinearMap.id N = N := by
  rw [kroneckerMapLeft, TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end Kronecker

section Vector

variable {R : Type*} [CommRing R]

/-- The product of the exchanged matrix `diag (x, y, y, x) (1 + c • F ⊗ E)` with the matrix
itself, as a sum of Kronecker products of matrix units. -/
theorem kroneckerSwap_mul_self_diagonal (x y c : R) :
    kroneckerSwap ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
          (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) *
        ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
          (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) =
      x ^ 2 • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        x ^ 2 • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        (y ^ 2 * (1 + c ^ 2)) • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        y ^ 2 • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (y ^ 2 * c) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (y ^ 2 * c) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [kroneckerSwap_apply, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp <;> ring

/-- The map induced by `dualConj x y` on the first factor, applied to the product of the
exchanged matrix `diag (x, y, y, x) (1 + c • F ⊗ E)` with the matrix itself. -/
theorem kroneckerMapLeft_dualConj_swap_mul (x y c : R) :
    kroneckerMapLeft (dualConj x y)
        (kroneckerSwap ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
            (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
              (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) *
          ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
            (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
              (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R))))) =
      y ^ 2 • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        x ^ 2 • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        (x ^ 2 * y ^ 2 * x ^ 2) • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (x ^ 2 * y ^ 2 * (y ^ 2 * (1 + c ^ 2))) • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        (-(x ^ 2 * (y ^ 2 * c))) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (-(y ^ 2 * (y ^ 2 * c))) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)) := by
  rw [kroneckerSwap_mul_self_diagonal]
  simp only [map_add, map_smul, kroneckerMapLeft_kronecker, dualConj_apply_zero_zero,
    dualConj_apply_one_one, dualConj_apply_one_zero, dualConj_apply_zero_one]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp <;> ring

/-- The first diagonal entry of the map induced by `dualConj x y` on the first factor, applied
to the product of the matrix `diag (x, y, y, x) (1 + c • F ⊗ E)` with the exchanged matrix: the
two factors in the other order. -/
theorem kroneckerMapLeft_dualConj_mul_swap_apply (x y c : R) :
    kroneckerMapLeft (dualConj x y)
        (((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
            (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
              (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) *
          kroneckerSwap ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
            (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
              (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R))))) (0, 0) (0, 0) =
      y ^ 2 * (1 + c ^ 2) := by
  rw [kroneckerMapLeft_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerSwap_apply,
    dualConj_apply]
  simp
  ring

/-- The product of the matrix of the clasp element with the square of `diag (x, y, y, x)`, when
`x y = 1`. -/
theorem clasp_mul_diagonal_sq {x y : R} (h : x * y = 1) (c : R) :
    (y ^ 2 • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        x ^ 2 • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        x ^ 2 • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (y ^ 2 * (1 + c ^ 2)) • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        (-c) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (-(y ^ 4 * c)) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) *
        (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) ^ 2 =
      1 + c ^ 2 • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        (-(y ^ 2 * c)) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (-(y ^ 6 * c)) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)) := by
  have h2 : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
  rw [Matrix.diagonal_pow]
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_diagonal]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp
  all_goals first
    | exact h2
    | linear_combination h2
    | linear_combination (1 + c ^ 2) * h2
    | ring

/-- The entries of a matrix of the form of that of the clasp element at the places of
`e₀₀ ⊗ e₀₀` and of `F ⊗ E`. -/
theorem clasp_matrix_apply (a b c d e f : R) :
    (a • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          b • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          c • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          d • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          e • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          f • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) (0, 0) (0, 0) = a ∧
      (a • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          b • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          c • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          d • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          e • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          f • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) (1, 0) (0, 1) = e := by
  constructor <;> simp

/-- The entry of a matrix of the form of that of the quasi-clasp element at the place of
`e₀₀ ⊗ e₀₀`. -/
theorem quasiClasp_matrix_apply (a b c : R) :
    (1 + a • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          b • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (0, 0) (0, 0) = 1 := by
  simp

/-- The trace of the product of `diag (p, r) ⊗ diag (p, r)` and a matrix of the form of that of
the clasp element. -/
theorem trace_kronecker_diagonal_mul_clasp_matrix (p r a b c d e f : R) :
    Matrix.trace (((!![p, 0; 0, r] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![p, 0; 0, r] : Matrix (Fin 2) (Fin 2) R)) *
        (a • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          b • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          c • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          d • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
          e • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
          f • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R)))) =
      p * p * a + p * r * b + r * p * c + r * r * d := by
  rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp
  ring

end Vector

section Clasp

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The tensor square of a matrix representation turns the flip of the completed tensor square
into the exchange of the two factors of the Kronecker product. -/
theorem tensorRep_completedTensorComm_eq_kroneckerSwap (ρ : A →ₐ[k⟦X⟧] Matrix n n k⟦X⟧)
    (z : completedTensor k A A) :
    tensorRep k ρ ρ (completedTensorComm k A A z) = kroneckerSwap (tensorRep k ρ ρ z) := by
  have key : ((tensorRep k ρ ρ).comp (completedTensorComm k A A)).toLinearMap =
      (kroneckerSwap (R := k⟦X⟧) (n := n)).toLinearMap ∘ₗ (tensorRep k ρ ρ).toLinearMap := by
    refine completedTensor_linearMap_ext k fun a b => ?_
    rw [AlgHom.toLinearMap_apply, AlgHom.comp_apply, completedTensorComm_tmul,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, tensorRep_tmul, tensorRep_tmul]
    exact (kroneckerSwap_kronecker _ _).symm
  exact congrArg (fun F : completedTensor k A A →ₗ[k⟦X⟧] Matrix (n × n) (n × n) k⟦X⟧ => F z) key

/-- The tensor square of a matrix representation `ρ` turns the map `f ⊗̂ id` of the completed
tensor square into the map induced on the first factor by `φ`, when `ρ ∘ f = φ ∘ ρ`. -/
theorem tensorRep_completionLinearMap_map_id (ρ : A →ₐ[k⟦X⟧] Matrix n n k⟦X⟧)
    (f : A →ₗ[k⟦X⟧] A) (φ : Matrix n n k⟦X⟧ →ₗ[k⟦X⟧] Matrix n n k⟦X⟧)
    (h : ∀ a, ρ (f a) = φ (ρ a)) (z : completedTensor k A A) :
    tensorRep k ρ ρ (completionLinearMap k (TensorProduct.map f LinearMap.id) z) =
      kroneckerMapLeft φ (tensorRep k ρ ρ z) := by
  have key : (tensorRep k ρ ρ).toLinearMap ∘ₗ
        completionLinearMap k (TensorProduct.map f LinearMap.id) =
      kroneckerMapLeft φ ∘ₗ (tensorRep k ρ ρ).toLinearMap := by
    refine completedTensor_linearMap_ext k fun a b => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, tensorRep_tmul, kroneckerMapLeft_kronecker, tmul,
      completionLinearMap_toCompletion, TensorProduct.map_tmul, LinearMap.id_apply]
    exact (tensorRep_tmul k ρ ρ (f a) b).trans (by rw [h])
  exact congrArg (fun F : completedTensor k A A →ₗ[k⟦X⟧] Matrix (n × n) (n × n) k⟦X⟧ => F z) key

/-- The image of the clasp element `(S ⊗̂ id)(R₂₁ R)` in the tensor square of a matrix
representation `ρ` with `ρ ∘ S = σ ∘ ρ`: the map induced by `σ` on the first factor, applied to
the product of the exchanged image of `R` and the image of `R`. -/
theorem tensorRep_claspElement (ρ : A →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (S : A →ₗ[k⟦X⟧] A)
    (σ : Matrix n n k⟦X⟧ →ₗ[k⟦X⟧] Matrix n n k⟦X⟧) (h : ∀ a, ρ (S a) = σ (ρ a))
    (R : completedTensor k A A) :
    tensorRep k ρ ρ (claspElement k S R) =
      kroneckerMapLeft σ (kroneckerSwap (tensorRep k ρ ρ R) * tensorRep k ρ ρ R) := by
  rw [claspElement, tensorRep_completionLinearMap_map_id k ρ S σ h, map_mul,
    tensorRep_completedTensorComm_eq_kroneckerSwap]

end Clasp

end Hadic

namespace QuantumGroup

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  [Subsingleton I] (C : CartanDatum I) (t : k⟦X⟧)

/-- The image of the Cartan part `D` in the tensor square of the vector representation is
`diag (u, u⁻¹, u⁻¹, u)`, `u = e^{t h d / 2}`. -/
theorem tensorRep_diagonalPart (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (diagonalPart k C t hC : Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h := tensorRep_rMatrixOp_nil k C t hC i
  have h' : rMatrixOp k C t hC [] = ↑(diagonalPart k C t hC) := by
    rw [rMatrixOp, inverse_quasiRMatrixOp_nil, mul_one]
  rw [h', zero_smul, add_zero, mul_one] at h
  exact h

variable {k C t}

omit [Fintype I] [DecidableEq I] in
/-- In the tensor square of the vector representation, the image of the clasp element
`(S ⊗̂ id)(R₂₁ R)` of a two-tensor `R` with image `diag (u, u⁻¹, u⁻¹, u) (1 + c • F ⊗ E)`,
`u = e^{t h d / 2}`. -/
theorem tensorRep_claspElement_rankOne (i : I)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) {c : k⟦X⟧}
    (hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) R =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)))) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Hadic.claspElement k (antipode k C t) R) =
      (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 *
            (1 + c ^ 2)) •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-c) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-((((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 4 *
            c)) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have h2 : ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 *
      (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [Hadic.tensorRep_claspElement k (rankOneRep k C t) (antipode k C t) _
      (rankOneRep_antipode_eq_dualConj k C t i) R, hR,
    Hadic.kroneckerMapLeft_dualConj_swap_mul, h2, one_mul, one_mul, ← mul_assoc, h2, one_mul,
    ← mul_assoc, ← pow_add]

variable (k C t)

omit [Fintype I] [DecidableEq I] [Subsingleton I] in
/-- The square of `u = e^{t h d / 2}` is `q ^ d`, and the square of its inverse is the
inverse. -/
theorem q_half_val_sq (d : ℕ) :
    ((q k (t * PowerSeries.C (algebraMap ℚ k (d / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 =
        ((q k t ^ d : k⟦X⟧ˣ) : k⟦X⟧) ∧
      (((q k (t * PowerSeries.C (algebraMap ℚ k (d / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 =
        (((q k t ^ d)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, q_half_sq]
  exact ⟨rfl, rfl⟩

/-- The image of the inverse of the Cartan part `D` in the tensor square of the vector
representation is `diag (u⁻¹, u, u, u⁻¹)`, `u = e^{t h d / 2}`. -/
theorem tensorRep_diagonalPart_inv (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (((diagonalPart k C t hC)⁻¹ : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
          Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) else
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h : (((diagonalPart k C t hC)⁻¹ : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) = rMatrix.cartan k C t (-t) := rfl
  rw [h, map_cartan_rankOne _ _ i (rankOneRep_H k C t i) (Hadic.tensorRep_tmul k _ _)]
  congr 1
  funext ab
  obtain ⟨a, b⟩ := ab
  fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]

/-- The image of the clasp element `(S ⊗̂ id)(R₂₁ R)` of the R-matrix `R = D Θ⁻¹` along the
one-letter word in the tensor square of the vector representation, with `v = q ^ d`. -/
theorem tensorRep_claspElement_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i])) =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
            (1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2)) •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-(((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-((((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 *
            (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)))) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  rw [tensorRep_claspElement_rankOne i _ (tensorRep_rMatrixOp_singleton k C t hC i),
    pow_mul _ 2 2, (q_half_val_sq k t (C.d i)).1, (q_half_val_sq k t (C.d i)).2]

/-- The image of the product `c D²` of the clasp element of the R-matrix along the one-letter
word and the square of the Cartan part, in the tensor square of the vector representation, with
`v = q ^ d`. -/
theorem tensorRep_claspElement_mul_diagonalPart_sq (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i]) *
          (diagonalPart k C t hC : Hadic.completedTensor k (UhB k C t) (UhB k C t)) ^ 2) =
      1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-((((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)))) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-((((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 *
            (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)))) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  rw [map_mul, map_pow, tensorRep_diagonalPart k C t hC i,
    tensorRep_claspElement_rankOne i _ (tensorRep_rMatrixOp_singleton k C t hC i),
    Hadic.clasp_mul_diagonal_sq (Units.mul_inv _), pow_mul _ 2 3,
    (q_half_val_sq k t (C.d i)).1, (q_half_val_sq k t (C.d i)).2]

omit [Fintype I] [DecidableEq I] [Subsingleton I] in
/-- The linear coefficients of `v = q ^ d` and of its inverse are `d` and `-d` times the
constant coefficient of `t`. -/
theorem coeff_one_q_pow (d : ℕ) :
    coeff 1 ((q k t ^ d : k⟦X⟧ˣ) : k⟦X⟧) = d * constantCoeff t ∧
      coeff 1 (((q k t ^ d)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = -(d * constantCoeff t) := by
  rw [← q_nsmul_eq, ← q_neg_eq, q_coeff_one, q_coeff_one, map_neg, nsmul_eq_mul, map_mul,
    map_natCast]
  exact ⟨rfl, rfl⟩

/-- With the identity in place of the antipode, the first diagonal entry of the image of the
clasp element of the R-matrix along the one-letter word is `v = q ^ d`. -/
theorem tensorRep_claspElement_id_apply (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Hadic.claspElement k LinearMap.id (rMatrixOp k C t hC [i])) (0, 0) (0, 0) =
      ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [Hadic.tensorRep_claspElement k (rankOneRep k C t) LinearMap.id LinearMap.id
      (fun _ => rfl), Hadic.kroneckerMapLeft_id, tensorRep_rMatrixOp_singleton k C t hC i,
    Hadic.kroneckerSwap_mul_self_diagonal, ← (q_half_val_sq k t (C.d i)).1]
  simp

/-- With the flip of the R-matrix along the one-letter word in place of the R-matrix, the first
diagonal entry of the image of the clasp element is `v⁻¹ (1 + (v - v⁻¹)²)`, `v = q ^ d`. -/
theorem tensorRep_claspElement_comm_apply (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Hadic.claspElement k (antipode k C t)
          (Hadic.completedTensorComm k _ _ (rMatrixOp k C t hC [i]))) (0, 0) (0, 0) =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
        (1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2) := by
  rw [Hadic.tensorRep_claspElement k (rankOneRep k C t) (antipode k C t) _
      (rankOneRep_antipode_eq_dualConj k C t i),
    Hadic.tensorRep_completedTensorComm_eq_kroneckerSwap, Hadic.kroneckerSwap_kroneckerSwap,
    tensorRep_rMatrixOp_singleton k C t hC i, Hadic.kroneckerMapLeft_dualConj_mul_swap_apply,
    (q_half_val_sq k t (C.d i)).1, (q_half_val_sq k t (C.d i)).2]

/-- Along the empty word, the image of the clasp element of the R-matrix has no entry at the
place of `F ⊗ E`. -/
theorem tensorRep_claspElement_rMatrixOp_nil_apply (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [])) (1, 0) (0, 1) = 0 := by
  rw [tensorRep_claspElement_rankOne i _ (tensorRep_rMatrixOp_nil k C t hC i),
    (Hadic.clasp_matrix_apply _ _ _ _ _ _).2, neg_zero]

/-- The first diagonal entry of the image of the product of the clasp element of the R-matrix
along the one-letter word and an element with a diagonal image. -/
theorem tensorRep_claspElement_mul_apply (hC : C.IsFiniteType) (i : I)
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) (d : Fin 2 × Fin 2 → k⟦X⟧)
    (hz : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) z = Matrix.diagonal d) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i]) * z) (0, 0) (0, 0) =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * d (0, 0) := by
  rw [map_mul, hz, Matrix.mul_diagonal, tensorRep_claspElement_rMatrixOp_singleton,
    (Hadic.clasp_matrix_apply _ _ _ _ _ _).1]

end UhB

end QuantumGroup
