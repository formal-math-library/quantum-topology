/-
The adjoint action of the special unitary group on matrices with their Hilbert-Schmidt product.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The adjoint action on matrices as vectors

Matrices are read as vectors of a Euclidean space, on which conjugation by a special unitary
matrix is an isometry; `skewPart` is the projection onto the skew-Hermitian trace-free matrices.

## Main definitions

* `LowDimensionalTopology.TwistedHodge.toVec`, `LowDimensionalTopology.TwistedHodge.adjointHom`,
  `LowDimensionalTopology.TwistedHodge.traceFree`, `LowDimensionalTopology.TwistedHodge.skewPart`
-/

open Matrix
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {n : ℕ}

/-- A matrix read as a vector of a Euclidean space. -/
def toVec : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  invFun v := Matrix.of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates of a matrix as a vector are its entries. -/
@[simp] theorem toVec_apply (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    toVec A (i, j) = A i j :=
  rfl

/-- The coordinates of a vector are the entries of its matrix. -/
@[simp] theorem toVec_symm_apply (v : EuclideanSpace ℂ (Fin n × Fin n)) (i j : Fin n) :
    toVec.symm v i j = v (i, j) :=
  rfl

/-- The squared norm of a matrix as a vector is the trace of `Aᴴ A`. -/
theorem norm_toVec_sq (A : Matrix (Fin n) (Fin n) ℂ) :
    ((‖toVec A‖ ^ 2 : ℝ) : ℂ) = Matrix.trace (star A * A) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Complex.conj_mul']

/-- Conjugation by a matrix, on vectors. -/
def adjointMap (U : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
  toVec.toLinearMap ∘ₗ
    (LinearMap.mulLeft ℂ U ∘ₗ LinearMap.mulRight ℂ (star U)) ∘ₗ toVec.symm.toLinearMap

/-- Conjugation by a special unitary matrix, as an isometry. -/
def adjointIso (U : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
  have hU : star U.1 * U.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
  have hU' : U.1 * star U.1 = 1 := mul_eq_one_comm.1 hU
  { toLinearEquiv := LinearEquiv.ofLinearMap (adjointMap U.1) (adjointMap (star U.1))
      (LinearMap.ext fun v => toVec.symm.injective (by
        simp only [adjointMap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          star_star, LinearMap.id_apply]
        simp only [← mul_assoc, hU', one_mul]
        rw [mul_assoc, hU', mul_one]))
      (LinearMap.ext fun v => toVec.symm.injective (by
        simp only [adjointMap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          star_star, LinearMap.id_apply]
        simp only [← mul_assoc, hU, one_mul]
        rw [mul_assoc, hU, mul_one]))
    norm_map' := fun v => by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine Complex.ofReal_injective ?_
      obtain ⟨A, rfl⟩ := toVec.surjective v
      simp only [LinearEquiv.coe_ofLinearMap, adjointMap, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, norm_toVec_sq, star_mul, star_star]
      rw [show U.1 * star A * star U.1 * (U.1 * (A * star U.1)) =
          U.1 * (star A * A * star U.1) by
        simp only [← mul_assoc]; rw [mul_assoc _ (star U.1) U.1, hU, mul_one],
        Matrix.trace_mul_comm, mul_assoc, hU, mul_one] }

/-- The isometry of a special unitary matrix is conjugation. -/
theorem adjointIso_toVec (U : Matrix.specialUnitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : adjointIso U (toVec A) = toVec (U.1 * A * star U.1) := by
  simp [adjointIso, adjointMap, mul_assoc]

/-- **The adjoint action**, as a homomorphism to the isometries. -/
def adjointHom : Matrix.specialUnitaryGroup (Fin n) ℂ →*
    (EuclideanSpace ℂ (Fin n × Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin n)) :=
  MonoidHom.mk' adjointIso fun U W => LinearIsometryEquiv.ext fun v => by
    obtain ⟨A, rfl⟩ := toVec.surjective v
    rw [LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply, adjointIso_toVec,
      adjointIso_toVec, adjointIso_toVec]
    simp [mul_assoc]

/-- A scalar matrix acts trivially. -/
theorem adjointHom_eq_one_of_commute (U : Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hU : ∀ A, U.1 * A = A * U.1) : adjointHom U = 1 :=
  LinearIsometryEquiv.ext fun v => by
    obtain ⟨A, rfl⟩ := toVec.surjective v
    have h : U.1 * star U.1 = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
    change adjointIso U (toVec A) = toVec A
    rw [adjointIso_toVec, hU A, mul_assoc, h, mul_one]

/-- The trace-free part of a matrix. -/
def traceFree (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A - (Matrix.trace A / n) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- The projection onto the skew-Hermitian trace-free matrices. -/
def skewPart (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  traceFree ((1 / 2 : ℂ) • (A - star A))

/-- The trace-free part has trace zero. -/
theorem trace_traceFree (A : Matrix (Fin n) (Fin n) ℂ) : Matrix.trace (traceFree A) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.trace]
  · simp [traceFree, Matrix.trace_sub, Matrix.trace_smul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne' : (n : ℂ) ≠ 0)]

/-- Taking the trace-free part commutes with the adjoint. -/
theorem star_traceFree (A : Matrix (Fin n) (Fin n) ℂ) :
    star (traceFree A) = traceFree (star A) := by
  simp [traceFree, star_smul, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

/-- Taking the trace-free part commutes with sums. -/
theorem traceFree_add (A B : Matrix (Fin n) (Fin n) ℂ) :
    traceFree (A + B) = traceFree A + traceFree B := by
  simp only [traceFree, Matrix.trace_add, add_div, add_smul]
  abel

/-- Taking the trace-free part commutes with multiples. -/
theorem traceFree_smul (a : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    traceFree (a • A) = a • traceFree A := by
  simp [traceFree, Matrix.trace_smul, smul_sub, smul_smul, mul_div_assoc]

/-- The skew part commutes with sums. -/
theorem skewPart_add (A B : Matrix (Fin n) (Fin n) ℂ) :
    skewPart (A + B) = skewPart A + skewPart B := by
  simp only [skewPart, ← traceFree_add, ← smul_add, star_add]
  congr 2
  abel

/-- The skew part commutes with real multiples. -/
theorem skewPart_smul_real (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    skewPart (r • A) = r • skewPart A := by
  have e : star (r • A) = r • star A := by simp [star_smul]
  rw [skewPart, skewPart, e, ← smul_sub, ← Complex.coe_smul r (A - star A),
    smul_comm (1 / 2 : ℂ) (r : ℂ), traceFree_smul, Complex.coe_smul]

/-- A skew-Hermitian trace-free matrix is its skew part. -/
theorem skewPart_of_mem {A : Matrix (Fin n) (Fin n) ℂ} (h : star A = -A) (h' : Matrix.trace A = 0) :
    skewPart A = A := by
  rw [skewPart, h, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num [traceFree, h']

/-- The skew part is skew-Hermitian and trace-free. -/
theorem skewPart_mem (A : Matrix (Fin n) (Fin n) ℂ) :
    star (skewPart A) = -skewPart A ∧ Matrix.trace (skewPart A) = 0 := by
  refine ⟨?_, trace_traceFree _⟩
  rw [skewPart, star_traceFree, ← neg_one_smul ℂ (traceFree _), ← traceFree_smul, star_smul,
    star_sub, star_star]
  congr 1
  simp [sub_eq_add_neg, add_comm]

/-- The skew part commutes with conjugation by a special unitary matrix. -/
theorem skewPart_conj (U : Matrix.specialUnitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    skewPart (U.1 * A * star U.1) = U.1 * skewPart A * star U.1 := by
  have h : U.1 * star U.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
  have h' : star U.1 * U.1 = 1 := mul_eq_one_comm.1 h
  have ht : ∀ B, Matrix.trace (U.1 * B * star U.1) = Matrix.trace B := fun B => by
    rw [Matrix.trace_mul_cycle, h', one_mul]
  rw [skewPart, skewPart, star_mul, star_mul, star_star, ← mul_assoc U.1 (star A), ← sub_mul,
    ← mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, traceFree, ht, traceFree, mul_sub, sub_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, h]

/-- The skew part of `v A + v̄ B` is `v f - (v f)ᴴ` for `f` half the trace-free part of `A - Bᴴ`. -/
theorem skewPart_smul_add (v : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    skewPart (v • A + conj v • B) = v • traceFree ((1 / 2 : ℂ) • (A - star B)) -
      star (v • traceFree ((1 / 2 : ℂ) • (A - star B))) := by
  rw [skewPart, ← traceFree_smul, star_traceFree, eq_sub_iff_add_eq, ← traceFree_add]
  congr 1
  ext i j
  simp [Matrix.star_apply]
  ring

end LowDimensionalTopology.TwistedHodge
