/-
Contractions of two-tensors of the `h`-adic quantum group of rank one in the vector
representation.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.Linear
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Contractions of the R-matrix in the vector representation

Elements such as the ribbon element `∑ S(α) g β` of a topological ribbon Hopf algebra are
contractions of the universal R-matrix `R = ∑ α ⊗ β`: images of `R` under the extension to the
completed tensor square of a map `a ⊗ b ↦ f₁(a) g f₂(b)`.  This file computes such contractions
of the R-matrix `D Θ⁻¹` of the `h`-adic quantum group `QuantumGroup.UhB k C t` of rank one in
the vector representation `ρ`, where they are diagonal matrices.

Write `u = e^{t h d / 2}`, so that `u² = q ^ d` is the unit `v` with `ρ(K) = diag (v, v⁻¹)`.
The image of `R` in the tensor square of `ρ` is `diag (u, u⁻¹, u⁻¹, u) (1 + (u² - u⁻²) • F ⊗ E)`,
and the antipode acts by `ρ(S a) = J ρ(a)ᵀ J⁻¹` with `J = !![0, 1; -u², 0]`.

## Main definitions

* `Hadic.kroneckerContract φ₁ φ₂ G`: the linear map on matrices indexed by pairs with
  `A ⊗ₖ B ↦ φ₁ A * G * φ₂ B`.
* `Hadic.dualConj x y`: the linear map `M ↦ J Mᵀ J'` of the two by two matrices, with
  `J = !![0, 1; -x², 0]` and `J' = !![0, -y²; 1, 0]`.

## Main results

* `Hadic.map_contract`: a matrix representation turns a contraction of a two-tensor into the
  contraction of its image in the tensor square of the representation.
* `Hadic.kroneckerContract_dualConj_dualConj`, `Hadic.kroneckerContract_dualConj_id`,
  `Hadic.kroneckerContract_id_id`: contractions of `diag (x, y, y, x) (1 + c • F ⊗ E)`.
* `QuantumGroup.UhB.rankOneRep_antipode`: the antipode in the vector representation.
* `QuantumGroup.UhB.tensorRep_rMatrixOp_singleton`, `QuantumGroup.UhB.tensorRep_rMatrixOp_nil`:
  the images of the R-matrix along the one-letter word and along the empty word.
* `QuantumGroup.UhB.rankOneRep_rootK_of_apply_eq_one`,
  `QuantumGroup.UhB.rankOneRep_ringInverse_rootK_of_apply_eq_one`: the elements `K_γ` and
  `K_{-γ}` of an element `γ` of the root lattice with coefficient `1` on the simple root, and
  their inverses.
* `QuantumGroup.UhB.rankOneRep_contract_antipode_antipode`,
  `QuantumGroup.UhB.rankOneRep_contract_antipode_id`,
  `QuantumGroup.UhB.rankOneRep_contract_id_id`: the contractions `∑ S(α) g S(β)`, `∑ S(α) g β`
  and `∑ α g β` in the vector representation.
-/

open PowerSeries
open scoped TensorProduct Kronecker

namespace Hadic

section Contract

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear map on matrices indexed by pairs that sends a Kronecker product `A ⊗ₖ B` to
`φ₁ A * G * φ₂ B`, for two linear maps `φ₁`, `φ₂` of the matrix algebra and a matrix `G`. -/
noncomputable def kroneckerContract (φ₁ φ₂ : Matrix n n R →ₗ[R] Matrix n n R)
    (G : Matrix n n R) : Matrix (n × n) (n × n) R →ₗ[R] Matrix n n R :=
  TensorProduct.lift
      ((LinearMap.mul R (Matrix n n R)).compl₁₂ (LinearMap.mulRight R G ∘ₗ φ₁) φ₂) ∘ₗ
    (kroneckerLinearEquiv n n n n R).symm.toLinearMap

/-- The map `kroneckerContract φ₁ φ₂ G` sends a Kronecker product `A ⊗ₖ B` to `φ₁ A * G * φ₂ B`. -/
theorem kroneckerContract_kronecker (φ₁ φ₂ : Matrix n n R →ₗ[R] Matrix n n R)
    (G A B : Matrix n n R) : kroneckerContract φ₁ φ₂ G (A ⊗ₖ B) = φ₁ A * G * φ₂ B := by
  rw [kroneckerContract, LinearMap.comp_apply, LinearEquiv.coe_coe,
    kroneckerLinearEquiv_symm_kronecker, TensorProduct.lift.tmul]
  rfl

end Contract

section Vector

variable {R : Type*} [CommRing R]

/-- The linear map `M ↦ J Mᵀ J'` of the two by two matrices, with `J = !![0, 1; -x², 0]` and
`J' = !![0, -y²; 1, 0]`; for `x y = 1` the two matrices are inverse to each other. -/
def dualConj (x y : R) : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun M := !![0, 1; -x ^ 2, 0] * M.transpose * !![0, -y ^ 2; 1, 0]
  map_add' M N := by rw [Matrix.transpose_add, mul_add, add_mul]
  map_smul' r M := by
    rw [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- The map `dualConj x y` sends `M` to `!![0, 1; -x ^ 2, 0] * Mᵀ * !![0, -y ^ 2; 1, 0]`. -/
theorem dualConj_apply (x y : R) (M : Matrix (Fin 2) (Fin 2) R) :
    dualConj x y M = !![0, 1; -x ^ 2, 0] * M.transpose * !![0, -y ^ 2; 1, 0] :=
  rfl

/-- The map `dualConj x y` sends the matrix unit `!![1, 0; 0, 0]` to `!![0, 0; 0, x ^ 2 * y ^ 2]`.
-/
theorem dualConj_apply_zero_zero (x y : R) :
    dualConj x y !![1, 0; 0, 0] = !![0, 0; 0, x ^ 2 * y ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualConj_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]

/-- The map `dualConj x y` sends the matrix unit `!![0, 0; 0, 1]` to `!![1, 0; 0, 0]`. -/
theorem dualConj_apply_one_one (x y : R) : dualConj x y !![0, 0; 0, 1] = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualConj_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]

/-- The map `dualConj x y` sends the matrix unit `!![0, 0; 1, 0]` to `!![0, 0; -x ^ 2, 0]`. -/
theorem dualConj_apply_one_zero (x y : R) :
    dualConj x y !![0, 0; 1, 0] = !![0, 0; -x ^ 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualConj_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]

/-- The map `dualConj x y` sends the matrix unit `!![0, 1; 0, 0]` to `!![0, -y ^ 2; 0, 0]`. -/
theorem dualConj_apply_zero_one (x y : R) :
    dualConj x y !![0, 1; 0, 0] = !![0, -y ^ 2; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualConj_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]

/-- The matrix `diag (x, y, y, x) (1 + c • F ⊗ E)` as a sum of Kronecker products of matrix
units. -/
theorem diagonal_mul_one_add_smul_kronecker (x y c : R) :
    (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R))) =
      x • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        x • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        y • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R)) +
        y • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)) +
        (y * c) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp

/-- The contraction `∑ φ₁(α) G φ₂(β)` of the matrix `diag (x, y, y, x) (1 + c • F ⊗ E)`. -/
theorem kroneckerContract_diagonal_mul (φ₁ φ₂ : Matrix (Fin 2) (Fin 2) R →ₗ[R]
    Matrix (Fin 2) (Fin 2) R) (G : Matrix (Fin 2) (Fin 2) R) (x y c : R) :
    kroneckerContract φ₁ φ₂ G
        ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
          (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) =
      x • (φ₁ !![1, 0; 0, 0] * G * φ₂ !![1, 0; 0, 0]) +
        x • (φ₁ !![0, 0; 0, 1] * G * φ₂ !![0, 0; 0, 1]) +
        y • (φ₁ !![1, 0; 0, 0] * G * φ₂ !![0, 0; 0, 1]) +
        y • (φ₁ !![0, 0; 0, 1] * G * φ₂ !![1, 0; 0, 0]) +
        (y * c) • (φ₁ !![0, 0; 1, 0] * G * φ₂ !![0, 1; 0, 0]) := by
  rw [diagonal_mul_one_add_smul_kronecker]
  simp only [map_add, map_smul, kroneckerContract_kronecker]

/-- The contraction `∑ σ(α) G σ(β)` of `diag (x, y, y, x) (1 + c • F ⊗ E)` for a diagonal
matrix `G = diag (a, b)` and `σ = dualConj x y`, when `x y = 1`. -/
theorem kroneckerContract_dualConj_dualConj {x y : R} (h : x * y = 1) (c a b : R) :
    kroneckerContract (dualConj x y) (dualConj x y) !![a, 0; 0, b]
        ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
          (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) =
      !![x * a, 0; 0, x * b + y * c * a] := by
  have h2 : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
  rw [kroneckerContract_diagonal_mul, dualConj_apply_zero_zero, dualConj_apply_one_one,
    dualConj_apply_one_zero, dualConj_apply_zero_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination (x * b * (x ^ 2 * y ^ 2 + 1) + y * c * a) * h2

/-- The contraction `∑ σ(α) G β` of `diag (x, y, y, x) (1 + c • F ⊗ E)` for a diagonal matrix
`G = diag (a, b)` and `σ = dualConj x y`, when `x y = 1`. -/
theorem kroneckerContract_dualConj_id {x y : R} (h : x * y = 1) (c a b : R) :
    kroneckerContract (dualConj x y) LinearMap.id !![a, 0; 0, b]
        ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
          (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) =
      !![y * a, 0; 0, y * b - y * c * x ^ 2 * a] := by
  have h2 : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
  rw [kroneckerContract_diagonal_mul, dualConj_apply_zero_zero, dualConj_apply_one_one,
    dualConj_apply_one_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination (y * b) * h2

/-- The contraction `∑ α G β` of `diag (x, y, y, x) (1 + c • F ⊗ E)` for a diagonal matrix
`G = diag (a, b)`. -/
theorem kroneckerContract_id_id (x y c a b : R) :
    kroneckerContract LinearMap.id LinearMap.id !![a, 0; 0, b]
        ((Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
          (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)))) =
      !![x * a, 0; 0, x * b + y * c * a] := by
  rw [kroneckerContract_diagonal_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Vector

section Map

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {n : Type*} [Fintype n] [DecidableEq n]

/-- In a matrix representation `ρ`, the contraction `∑ f₁(α) g f₂(β)` of a two-tensor
`∑ α ⊗ β` of the completed tensor square is computed from the image of the two-tensor in the
tensor square of the representation, when `ρ ∘ f₁ = φ₁ ∘ ρ` and `ρ ∘ f₂ = φ₂ ∘ ρ`. -/
theorem map_contract (ρ : A →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (f₁ f₂ : A →ₗ[k⟦X⟧] A)
    (φ₁ φ₂ : Matrix n n k⟦X⟧ →ₗ[k⟦X⟧] Matrix n n k⟦X⟧) (h₁ : ∀ a, ρ (f₁ a) = φ₁ (ρ a))
    (h₂ : ∀ a, ρ (f₂ a) = φ₂ (ρ a)) (g : A) (x : completedTensor k A A) :
    ρ (completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ f₁) f₂)) x) =
      kroneckerContract φ₁ φ₂ (ρ g) (tensorRep k ρ ρ x) := by
  have key : ρ.toLinearMap ∘ₗ completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ f₁) f₂)) =
      kroneckerContract φ₁ φ₂ (ρ g) ∘ₗ (tensorRep k ρ ρ).toLinearMap := by
    refine completedTensor_linearMap_ext k fun a b => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, tensorRep_tmul, kroneckerContract_kronecker, tmul,
      completionLinearLift_toCompletion, TensorProduct.lift.tmul]
    change ρ (f₁ a * g * f₂ b) = _
    rw [map_mul, map_mul, h₁, h₂]
  exact congrArg (fun F : completedTensor k A A →ₗ[k⟦X⟧] Matrix n n k⟦X⟧ => F x) key

end Map

end Hadic

namespace QuantumGroup

namespace UhB

section Antipode

/-- The matrices `!![0, 1; -v, 0]` and `!![0, -w; 1, 0]` are inverse to each other when
`v w = 1`. -/
theorem dualMatrix_mul {R : Type*} [CommRing R] {v w : R} (h : v * w = 1) :
    (!![0, 1; -v, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, -w; 1, 0] = 1 := by
  simp [Matrix.one_fin_two, h]

/-- For `v * w = 1`, the product of the matrices `!![0, -w; 1, 0]` and `!![0, 1; -v, 0]` is the
identity matrix. -/
theorem dualMatrix_mul' {R : Type*} [CommRing R] {v w : R} (h : v * w = 1) :
    (!![0, -w; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; -v, 0] = 1 := by
  simp [Matrix.one_fin_two, mul_comm w v, h]

/-- For a unit `u`, with `J = !![0, 1; -u, 0]` and `J' = !![0, -u⁻¹; 1, 0]`, the transpose of `J' *
-(!![u⁻¹, 0; 0, u] * !![0, 1; 0, 0]) * J` is `!![0, 1; 0, 0]`. -/
theorem dualMatrix_E {R : Type*} [CommRing R] (u : Rˣ) :
    ((!![0, -((u⁻¹ : Rˣ) : R); 1, 0] : Matrix (Fin 2) (Fin 2) R) *
        -(!![((u⁻¹ : Rˣ) : R), 0; 0, (u : R)] * !![0, 1; 0, 0]) *
        !![0, 1; -(u : R), 0]).transpose = !![0, 1; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.transpose_apply]

/-- For a unit `u`, with `J = !![0, 1; -u, 0]` and `J' = !![0, -u⁻¹; 1, 0]`, the transpose of `J' *
-(!![0, 0; 1, 0] * !![u, 0; 0, u⁻¹]) * J` is `!![0, 0; 1, 0]`. -/
theorem dualMatrix_F {R : Type*} [CommRing R] (u : Rˣ) :
    ((!![0, -((u⁻¹ : Rˣ) : R); 1, 0] : Matrix (Fin 2) (Fin 2) R) *
        -(!![0, 0; 1, 0] * !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)]) *
        !![0, 1; -(u : R), 0]).transpose = !![0, 0; 1, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.transpose_apply]

/-- For a unit `u`, with `J = !![0, 1; -u, 0]` and `J' = !![0, -u⁻¹; 1, 0]`, the transpose of `J' *
-!![1, 0; 0, -1] * J` is `!![1, 0; 0, -1]`. -/
theorem dualMatrix_H {R : Type*} [CommRing R] (u : Rˣ) :
    ((!![0, -((u⁻¹ : Rˣ) : R); 1, 0] : Matrix (Fin 2) (Fin 2) R) * -!![1, 0; 0, -1] *
        !![0, 1; -(u : R), 0]).transpose = !![1, 0; 0, -1] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.transpose_apply]

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [Subsingleton I]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The vector representation twisted by the antipode and the transposition: the algebra map
`x ↦ (J' ρ(S x) J)ᵀ`, where `J = !![0, 1; -v, 0]` and `J' = !![0, -v⁻¹; 1, 0]` is its inverse,
`v = q ^ d`. -/
noncomputable def rankOneRepDual (i : I) : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧ :=
  AlgHom.ofLinearMap
    { toFun := fun x =>
        (!![0, -(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧); 1, 0] *
          rankOneRep k C t (antipode k C t x) *
          !![0, 1; -((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0]).transpose
      map_add' := fun x y => by
        rw [map_add, map_add, mul_add, add_mul, Matrix.transpose_add]
      map_smul' := fun r x => by
        rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, Matrix.transpose_smul,
          RingHom.id_apply] }
    (by
      change (_ * rankOneRep k C t (antipode k C t 1) * _).transpose = 1
      rw [antipode_one, map_one, mul_one, dualMatrix_mul' (Units.mul_inv _),
        Matrix.transpose_one])
    (fun x y => by
      change (_ * rankOneRep k C t (antipode k C t (x * y)) * _).transpose =
        (_ * rankOneRep k C t (antipode k C t x) * _).transpose *
          (_ * rankOneRep k C t (antipode k C t y) * _).transpose
      rw [antipode_mul, map_mul, ← Matrix.transpose_mul]
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc (!![0, 1; -((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0] :
        Matrix (Fin 2) (Fin 2) k⟦X⟧), dualMatrix_mul (Units.mul_inv _), one_mul])

/-- The map `rankOneRepDual k C t i` sends `x` to the transpose of `J' * ρ(S x) * J`, where `ρ` is
`rankOneRep k C t`, `S` is the antipode, `J = !![0, 1; -v, 0]`, `J' = !![0, -v⁻¹; 1, 0]` and `v = q
^ C.d i`. -/
theorem rankOneRepDual_apply (i : I) (x : UhB k C t) :
    rankOneRepDual k C t i x =
      (!![0, -(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧); 1, 0] *
          rankOneRep k C t (antipode k C t x) *
          !![0, 1; -((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0]).transpose :=
  rfl

/-- The twisted representation is the vector representation: the vector representation is
self-dual. -/
theorem rankOneRepDual_eq (i : I) : rankOneRepDual k C t i = rankOneRep k C t := by
  refine hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_
  · rw [Subsingleton.elim j i, rankOneRepDual_apply, antipode_E, map_neg, map_mul,
      rankOneRep_K_inv, rankOneRep_E]
    exact dualMatrix_E _
  · rw [Subsingleton.elim j i, rankOneRepDual_apply, antipode_F, map_neg, map_mul,
      rankOneRep_K, rankOneRep_F]
    exact dualMatrix_F _
  · rw [rankOneRepDual_apply, antipode_H, map_neg, rankOneRep_H]
    exact dualMatrix_H _

/-- The vector representation of the antipode: `ρ(S x) = J ρ(x)ᵀ J⁻¹` with
`J = !![0, 1; -v, 0]`, `v = q ^ d`. -/
theorem rankOneRep_antipode (i : I) (x : UhB k C t) :
    rankOneRep k C t (antipode k C t x) =
      !![0, 1; -((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0] * (rankOneRep k C t x).transpose *
        !![0, -(((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧); 1, 0] := by
  have h := congrArg Matrix.transpose
    (DFunLike.congr_fun (rankOneRepDual_eq k C t i) x)
  rw [rankOneRepDual_apply, Matrix.transpose_transpose] at h
  rw [← h]
  simp only [mul_assoc]
  rw [dualMatrix_mul (Units.mul_inv _), mul_one,
    ← mul_assoc (!![0, 1; -((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧), 0] :
      Matrix (Fin 2) (Fin 2) k⟦X⟧), dualMatrix_mul (Units.mul_inv _), one_mul]

end Antipode

section Contract

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  [Subsingleton I] (C : CartanDatum I) (t : k⟦X⟧)

omit [Fintype I] [DecidableEq I] in
/-- The antipode in the vector representation, written with the unit `u = e^{t h d / 2}`, whose
square is `q ^ d`: `ρ(S a) = J ρ(a)ᵀ J⁻¹` with `J = !![0, 1; -u², 0]`. -/
theorem rankOneRep_antipode_eq_dualConj (i : I) (a : UhB k C t) :
    rankOneRep k C t (antipode k C t a) =
      Hadic.dualConj ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧)
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
        (rankOneRep k C t a) := by
  rw [rankOneRep_antipode k C t i, Hadic.dualConj_apply, ← q_half_sq,
    Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]

omit [Fintype I] [DecidableEq I] in
/-- The vector representation of `K` and of its inverse, written with `u = e^{t h d / 2}`. -/
theorem rankOneRep_K_eq_sq (i : I) :
    rankOneRep k C t (K k C t i : UhB k C t) =
        !![((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2, 0; 0,
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2] ∧
      rankOneRep k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        !![(((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2, 0; 0,
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2] := by
  rw [rankOneRep_K, rankOneRep_K_inv, ← q_half_sq, Units.val_pow_eq_pow_val, ← inv_pow,
    Units.val_pow_eq_pow_val]
  exact ⟨rfl, rfl⟩

/-- The image of the R-matrix `D Θ⁻¹` along the one-letter word in the tensor square of the
vector representation is `diag (u, u⁻¹, u⁻¹, u) (1 + (u² - u⁻²) • F ⊗ E)`, `u = e^{t h d / 2}`. -/
theorem tensorRep_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (rMatrixOp k C t hC [i]) =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 -
            (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) := by
  have h : rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t [i]) := rfl
  rw [h, map_mul, map_cartan_rankOne _ _ i (rankOneRep_H k C t i) (Hadic.tensorRep_tmul k _ _),
    map_inverse_quasiRMatrixOp_singleton _ _ i (rankOneRep_E k C t i) (rankOneRep_F k C t i)
      (Hadic.tensorRep_tmul k _ _),
    ← q_half_sq, Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]
  congr 2
  funext ab
  obtain ⟨a, b⟩ := ab
  fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]

/-- The image of the R-matrix along the empty word, its Cartan part `D`, in the tensor square
of the vector representation is `diag (u, u⁻¹, u⁻¹, u)`, `u = e^{t h d / 2}`. -/
theorem tensorRep_rMatrixOp_nil (hC : C.IsFiniteType) (i : I) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (rMatrixOp k C t hC []) =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (0 : k⟦X⟧) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) := by
  have h : rMatrixOp k C t hC [] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t []) := rfl
  rw [h, inverse_quasiRMatrixOp_nil, mul_one,
    map_cartan_rankOne _ _ i (rankOneRep_H k C t i) (Hadic.tensorRep_tmul k _ _), zero_smul,
    add_zero, mul_one]
  congr 1
  funext ab
  obtain ⟨a, b⟩ := ab
  fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]

variable {k C t}

omit [Fintype I] [DecidableEq I] in
/-- In the vector representation, the contraction `∑ S(α) g S(β)` of a two-tensor `∑ α ⊗ β`
with image `diag (u, u⁻¹, u⁻¹, u) (1 + c • F ⊗ E)` in the tensor square, at an element `g` with
image `diag (a, b)`, is `diag (u a, u b + u⁻¹ c a)`. -/
theorem rankOneRep_contract_antipode_antipode (i : I) (g : UhB k C t)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) {c a b : k⟦X⟧}
    (hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) R =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))))
    (hg : rankOneRep k C t g = !![a, 0; 0, b]) :
    rankOneRep k C t (Hadic.completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ (UhB k C t)).compl₁₂
          (LinearMap.mulRight k⟦X⟧ g ∘ₗ antipode k C t) (antipode k C t))) R) =
      !![((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) * a, 0; 0,
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) * b +
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * c * a] := by
  rw [Hadic.map_contract k (rankOneRep k C t) _ _ _ _
    (rankOneRep_antipode_eq_dualConj k C t i) (rankOneRep_antipode_eq_dualConj k C t i), hR, hg,
    Hadic.kroneckerContract_dualConj_dualConj (Units.mul_inv _)]

omit [Fintype I] [DecidableEq I] in
/-- In the vector representation, the contraction `∑ S(α) g β` of a two-tensor `∑ α ⊗ β` with
image `diag (u, u⁻¹, u⁻¹, u) (1 + c • F ⊗ E)` in the tensor square, at an element `g` with image
`diag (a, b)`, is `diag (u⁻¹ a, u⁻¹ b - u⁻¹ c u² a)`. -/
theorem rankOneRep_contract_antipode_id (i : I) (g : UhB k C t)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) {c a b : k⟦X⟧}
    (hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) R =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) else
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))))
    (hg : rankOneRep k C t g = !![a, 0; 0, b]) :
    rankOneRep k C t (Hadic.completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ (UhB k C t)).compl₁₂
          (LinearMap.mulRight k⟦X⟧ g ∘ₗ antipode k C t) LinearMap.id)) R) =
      !![(((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * a, 0; 0,
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * b -
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * c *
            ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 * a] := by
  rw [Hadic.map_contract k (rankOneRep k C t) _ _ _ LinearMap.id
    (rankOneRep_antipode_eq_dualConj k C t i) (fun _ => rfl), hR, hg,
    Hadic.kroneckerContract_dualConj_id (Units.mul_inv _)]

omit [Fintype I] [DecidableEq I] in
/-- In the vector representation, the contraction `∑ α g β` of a two-tensor `∑ α ⊗ β` with image
`diag (x, y, y, x) (1 + c • F ⊗ E)` in the tensor square, at an element `g` with image
`diag (a, b)`, is `diag (x a, x b + y c a)`. -/
theorem rankOneRep_contract_id_id (g : UhB k C t)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) {x y c a b : k⟦X⟧}
    (hR : Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) R =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if ab.1 = ab.2 then x else y) *
        (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))))
    (hg : rankOneRep k C t g = !![a, 0; 0, b]) :
    rankOneRep k C t (Hadic.completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ (UhB k C t)).compl₁₂
          (LinearMap.mulRight k⟦X⟧ g ∘ₗ LinearMap.id) LinearMap.id)) R) =
      !![x * a, 0; 0, x * b + y * c * a] := by
  rw [Hadic.map_contract k (rankOneRep k C t) LinearMap.id LinearMap.id LinearMap.id
    LinearMap.id (fun _ => rfl) (fun _ => rfl), hR, hg, Hadic.kroneckerContract_id_id]

end Contract

section RootK

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  [Subsingleton I] (C : CartanDatum I) (t : k⟦X⟧)

omit [DecidableEq I] in
/-- In the vector representation, the element `K_γ` of an element `γ` of the root lattice with
coefficient `1` on the simple root is `diag (u², u⁻²)`, and `K_{-γ}` is `diag (u⁻², u²)`,
`u = e^{t h d / 2}`. -/
theorem rankOneRep_rootK_of_apply_eq_one (i : I) {γ : I →₀ ℤ} (hγ : γ i = 1) :
    rankOneRep k C t (rootK k C t γ : UhB k C t) =
        !![((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2, 0; 0,
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2] ∧
      rankOneRep k C t (rootK k C t (-γ) : UhB k C t) =
        !![(((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2, 0; 0,
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2] := by
  have hH : ∀ j, rankOneRep k C t (H k C t j) =
      Matrix.diagonal fun a : Fin 2 => (((![1, -1] : Fin 2 → ℤ) a : ℤ) : k⟦X⟧) := by
    intro j
    rw [rankOneRep_H]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hw : ∀ a : Fin 2, C.weight (fun _ => (![1, -1] : Fin 2 → ℤ) a) γ =
      (C.d i : ℤ) * (![1, -1] : Fin 2 → ℤ) a := by
    intro a
    rw [CartanDatum.weight, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_subsingleton _ i, hγ, zmultiplesHom_apply, one_smul]
  have h1 := map_rootK_of_map_H_diagonal k C t (rankOneRep k C t)
    (fun a _ => (![1, -1] : Fin 2 → ℤ) a) hH γ
  have h2 := map_rootK_of_map_H_diagonal k C t (rankOneRep k C t)
    (fun a _ => (![1, -1] : Fin 2 → ℤ) a) hH (-γ)
  simp only [map_neg, hw] at h1 h2
  have hsq : ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 =
      ((q k t ^ (C.d i : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [zpow_natCast, ← q_half_sq, Units.val_pow_eq_pow_val]
  have hsq' : (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 =
      ((q k t ^ (-(C.d i : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [zpow_neg, zpow_natCast, ← q_half_sq, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [h1, h2, hsq, hsq']
  constructor <;>
  · ext a b
    fin_cases a <;> fin_cases b <;> simp

omit [DecidableEq I] in
/-- In the vector representation, the inverse of `K_{-γ}`, for an element `γ` of the root
lattice with coefficient `1` on the simple root, is `diag (u², u⁻²)`, and the inverse of `K_γ`
is `diag (u⁻², u²)`, `u = e^{t h d / 2}`. -/
theorem rankOneRep_ringInverse_rootK_of_apply_eq_one (i : I) {γ : I →₀ ℤ} (hγ : γ i = 1) :
    rankOneRep k C t (Ring.inverse (rootK k C t (-γ) : UhB k C t)) =
        !![((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2, 0; 0,
          (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2] ∧
      rankOneRep k C t (Ring.inverse (rootK k C t γ : UhB k C t)) =
        !![(((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2, 0; 0,
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2] := by
  obtain ⟨h1, h2⟩ := rankOneRep_rootK_of_apply_eq_one k C t i hγ
  have key : ∀ (u : (UhB k C t)ˣ) (M N : Matrix (Fin 2) (Fin 2) k⟦X⟧),
      rankOneRep k C t (u : UhB k C t) = M → M * N = 1 →
        rankOneRep k C t (Ring.inverse (u : UhB k C t)) = N := by
    intro u M N hM hMN
    rw [Ring.inverse_unit]
    calc rankOneRep k C t ((u⁻¹ : (UhB k C t)ˣ) : UhB k C t)
        = rankOneRep k C t ((u⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (M * N) := by
          rw [hMN, mul_one]
      _ = rankOneRep k C t (((u⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (u : UhB k C t)) * N := by
          rw [map_mul, hM, mul_assoc]
      _ = N := by rw [Units.inv_mul, map_one, one_mul]
  have hxy : ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 *
      (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hmat : ∀ a b : k⟦X⟧, a * b = 1 →
      (!![a, 0; 0, b] * !![b, 0; 0, a] : Matrix (Fin 2) (Fin 2) k⟦X⟧) = 1 := by
    intro a b hab
    simp [Matrix.one_fin_two, hab, mul_comm b a]
  exact ⟨key _ _ _ h2 (hmat _ _ (by rw [mul_comm]; exact hxy)), key _ _ _ h1 (hmat _ _ hxy)⟩

end RootK

end UhB

end QuantumGroup
