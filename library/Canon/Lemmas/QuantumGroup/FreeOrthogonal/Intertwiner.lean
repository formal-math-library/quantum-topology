/-
Spaces of scalar intertwiners between square matrices over a complex star algebra.
-/
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Matrices
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Intertwiners of matrices over a star algebra

For square matrices `v`, `w` with entries in a complex algebra `A` the intertwiners from `v` to
`w` are the scalar matrices `T` with `T v = w T`.  They form a linear category with Kronecker
products and block sums, and for unitary `v`, `w` it is closed under adjoints, hence under the
functional calculus of `Matrices.lean`: isometrisations, compressions.

## Main definitions

* `FreeOrth.scalarMat`: a complex matrix read in `A`.
* `FreeOrth.intertwiners v w`: the space of intertwiners from `v` to `w`.
* `FreeOrth.endSubalgebra v`: the algebra of self-intertwiners.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace FreeOrth

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {ι κ μ ν : Type*}

variable (A) in
/-- A complex matrix read as a matrix over the algebra `A`. -/
def scalarMat (T : Matrix κ ι ℂ) : Matrix κ ι A := T.map (algebraMap ℂ A)

/-- The entries of a scalar matrix. -/
theorem scalarMat_apply (T : Matrix κ ι ℂ) (i : κ) (j : ι) :
    scalarMat A T i j = algebraMap ℂ A (T i j) := rfl

/-- The scalar matrix of the identity is the identity. -/
@[simp]
theorem scalarMat_one [DecidableEq ι] : scalarMat A (1 : Matrix ι ι ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The scalar matrix of zero is zero. -/
@[simp]
theorem scalarMat_zero : scalarMat A (0 : Matrix κ ι ℂ) = 0 :=
  Matrix.map_zero _ (map_zero _)

/-- Scalar matrices respect sums. -/
theorem scalarMat_add (S T : Matrix κ ι ℂ) :
    scalarMat A (S + T) = scalarMat A S + scalarMat A T :=
  Matrix.map_add _ (map_add _) S T

/-- Scalar matrices respect scalar multiples. -/
theorem scalarMat_smul (a : ℂ) (T : Matrix κ ι ℂ) :
    scalarMat A (a • T) = a • scalarMat A T := by
  ext i j
  simp [scalarMat_apply, Algebra.smul_def, map_mul]

/-- Scalar matrices respect products. -/
theorem scalarMat_mul [Fintype κ] (S : Matrix μ κ ℂ) (T : Matrix κ ι ℂ) :
    scalarMat A (S * T) = scalarMat A S * scalarMat A T :=
  Matrix.map_mul

/-- Scalar matrices respect adjoints. -/
theorem scalarMat_conjTranspose [StarRing A] [StarModule ℂ A] (T : Matrix κ ι ℂ) :
    scalarMat A Tᴴ = (scalarMat A T)ᴴ :=
  conjTranspose_map _ algebraMap_star_comm

section Basic

variable [Fintype ι] [Fintype κ] [Fintype μ]

/-- The intertwiners from `v` to `w`: the complex matrices `T` with `T v = w T`. -/
def intertwiners (v : Matrix ι ι A) (w : Matrix κ κ A) : Submodule ℂ (Matrix κ ι ℂ) where
  carrier := {T | scalarMat A T * v = w * scalarMat A T}
  zero_mem' := by simp
  add_mem' {S T} hS hT := by
    simp only [Set.mem_ofPred_eq] at *
    simp [scalarMat_add, Matrix.add_mul, Matrix.mul_add, hS, hT]
  smul_mem' a T hT := by
    simp only [Set.mem_ofPred_eq] at *
    simp [scalarMat_smul, Matrix.smul_mul, Matrix.mul_smul, hT]

/-- Membership in the space of intertwiners. -/
theorem mem_intertwiners {v : Matrix ι ι A} {w : Matrix κ κ A} {T : Matrix κ ι ℂ} :
    T ∈ intertwiners v w ↔ scalarMat A T * v = w * scalarMat A T := Iff.rfl

/-- The identity intertwines a matrix with itself. -/
theorem one_mem_intertwiners [DecidableEq ι] (v : Matrix ι ι A) :
    (1 : Matrix ι ι ℂ) ∈ intertwiners v v := by simp [mem_intertwiners]

/-- Composites of intertwiners intertwine. -/
theorem mul_mem_intertwiners {v : Matrix ι ι A} {w : Matrix κ κ A} {x : Matrix μ μ A}
    {S : Matrix μ κ ℂ} {T : Matrix κ ι ℂ} (hS : S ∈ intertwiners w x)
    (hT : T ∈ intertwiners v w) : S * T ∈ intertwiners v x := by
  rw [mem_intertwiners] at *
  rw [scalarMat_mul, Matrix.mul_assoc, hT, ← Matrix.mul_assoc, hS, Matrix.mul_assoc]

/-- Transporting intertwiners along bijections of the indices. -/
theorem submatrix_mem_intertwiners {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] (e : ι' ≃ ι)
    (f : κ' ≃ κ) {v : Matrix ι ι A} {w : Matrix κ κ A} {T : Matrix κ ι ℂ}
    (hT : T ∈ intertwiners v w) :
    T.submatrix f e ∈ intertwiners (v.submatrix e e) (w.submatrix f f) := by
  rw [mem_intertwiners] at *
  change (scalarMat A T).submatrix f e * v.submatrix e e =
    w.submatrix f f * (scalarMat A T).submatrix f e
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hT]

/-- A bijection of indices is an intertwiner from a reindexed matrix to the matrix. -/
theorem reindex_mem_intertwiners {ι' : Type*} [Fintype ι'] [DecidableEq ι] (e : ι' ≃ ι)
    (v : Matrix ι ι A) :
    (1 : Matrix ι ι ℂ).submatrix id e ∈ intertwiners (v.submatrix e e) v := by
  simpa using submatrix_mem_intertwiners e (Equiv.refl ι) (one_mem_intertwiners v)

variable [DecidableEq ι]

/-- The algebra of intertwiners from a matrix to itself. -/
def endSubalgebra (v : Matrix ι ι A) : Subalgebra ℂ (Matrix ι ι ℂ) :=
  (intertwiners v v).toSubalgebra (one_mem_intertwiners v)
    fun _ _ hS hT ↦ mul_mem_intertwiners hS hT

/-- The algebra generated by a self-intertwiner consists of self-intertwiners. -/
theorem adjoin_le_intertwiners {v : Matrix ι ι A} {T : Matrix ι ι ℂ}
    (hT : T ∈ intertwiners v v) {S : Matrix ι ι ℂ}
    (hS : S ∈ Algebra.adjoin ℂ ({T} : Set (Matrix ι ι ℂ))) : S ∈ intertwiners v v :=
  Algebra.adjoin_le (S := endSubalgebra v) (Set.singleton_subset_iff.mpr hT) hS

end Basic

section Kronecker

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- The Kronecker product of intertwiners intertwines the Kronecker products. -/
theorem kronecker_mem_intertwiners {v : Matrix ι ι A} {w : Matrix κ κ A} {x : Matrix μ μ A}
    {y : Matrix ν ν A} {S : Matrix κ ι ℂ} {T : Matrix ν μ ℂ} (hS : S ∈ intertwiners v w)
    (hT : T ∈ intertwiners x y) : S ⊗ₖ T ∈ intertwiners (v ⊗ₖ x) (w ⊗ₖ y) := by
  rw [mem_intertwiners] at *
  ext ⟨a, b⟩ ⟨c, d⟩
  have h1 : ∀ a c, ∑ p, algebraMap ℂ A (S a p) * v p c = ∑ p, w a p * algebraMap ℂ A (S p c) :=
    fun a c ↦ congr_fun (congr_fun hS a) c
  have h2 : ∀ b d, ∑ r, algebraMap ℂ A (T b r) * x r d = ∑ r, y b r * algebraMap ℂ A (T r d) :=
    fun b d ↦ congr_fun (congr_fun hT b) d
  simp only [Matrix.mul_apply, scalarMat_apply, kronecker_apply, Fintype.sum_prod_type, map_mul]
  have e1 : ∀ p r, algebraMap ℂ A (S a p) * algebraMap ℂ A (T b r) * (v p c * x r d) =
      algebraMap ℂ A (S a p) * v p c * (algebraMap ℂ A (T b r) * x r d) := fun p r ↦ by
    rw [mul_assoc (algebraMap ℂ A (S a p)), ← mul_assoc (algebraMap ℂ A (T b r)),
      Algebra.commutes (T b r) (v p c), mul_assoc, mul_assoc]
  have e2 : ∀ p r, w a p * y b r * (algebraMap ℂ A (S p c) * algebraMap ℂ A (T r d)) =
      w a p * algebraMap ℂ A (S p c) * (y b r * algebraMap ℂ A (T r d)) := fun p r ↦ by
    rw [mul_assoc (w a p), ← mul_assoc (y b r), ← Algebra.commutes (S p c) (y b r), mul_assoc,
      mul_assoc]
  simp only [e1, e2, ← Finset.mul_sum, ← Finset.sum_mul, h1, h2]

end Kronecker

section BlockSum

variable {o : Type*} [Fintype o] [DecidableEq o] {σ τ : o → Type*}
variable [∀ a, Fintype (σ a)] [∀ a, Fintype (τ a)]

omit [Fintype o] [∀ a, Fintype (σ a)] [∀ a, Fintype (τ a)] in
/-- The scalar matrix of a block sum is the block sum of the scalar matrices. -/
theorem scalarMat_blockDiagonal' (T : ∀ a, Matrix (τ a) (σ a) ℂ) :
    scalarMat A (blockDiagonal' T) = blockDiagonal' fun a ↦ scalarMat A (T a) :=
  blockDiagonal'_map T _ (map_zero _)

/-- A block sum of intertwiners intertwines the block sums. -/
theorem blockDiagonal'_mem_intertwiners {v : ∀ a, Matrix (σ a) (σ a) A}
    {w : ∀ a, Matrix (τ a) (τ a) A} {T : ∀ a, Matrix (τ a) (σ a) ℂ}
    (hT : ∀ a, T a ∈ intertwiners (v a) (w a)) :
    blockDiagonal' T ∈ intertwiners (blockDiagonal' v) (blockDiagonal' w) := by
  rw [mem_intertwiners, scalarMat_blockDiagonal', ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  exact congr_arg _ (funext hT)

variable [∀ a, DecidableEq (σ a)]

/-- The inclusion of the summand `a` into a block sum. -/
def blockIncl (a : o) : Matrix (Σ b, σ b) (σ a) ℂ :=
  (1 : Matrix (Σ b, σ b) (Σ b, σ b) ℂ).submatrix id (Sigma.mk a)

/-- The inclusion of a summand intertwines the summand with the block sum. -/
theorem blockIncl_mem_intertwiners (v : ∀ a, Matrix (σ a) (σ a) A) (a : o) :
    blockIncl a ∈ intertwiners (v a) (blockDiagonal' v) := by
  rw [mem_intertwiners]
  ext ⟨b, i⟩ j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single a (fun c _ hc ↦ ?_) (fun h ↦ absurd (Finset.mem_univ a) h)]
  · rcases eq_or_ne b a with rfl | hb
    · simp [scalarMat_apply, blockIncl, one_apply, apply_ite (algebraMap ℂ A), ite_mul, mul_ite]
    · simp [scalarMat_apply, blockIncl, one_apply, blockDiagonal'_apply_ne _ i _ hb, hb]
  · simp [scalarMat_apply, blockIncl, one_apply, hc]

/-- The inclusions of the summands are isometries with orthogonal ranges. -/
theorem blockIncl_conjTranspose_mul_self (a : o) :
    (blockIncl (σ := σ) a)ᴴ * blockIncl (σ := σ) a = 1 := by
  rw [blockIncl, conjTranspose_submatrix, conjTranspose_one,
    ← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
  exact submatrix_one _ sigma_mk_injective

/-- Distinct summands have orthogonal ranges. -/
theorem blockIncl_conjTranspose_mul_of_ne {a b : o} (h : a ≠ b) :
    (blockIncl (σ := σ) a)ᴴ * blockIncl (σ := σ) b = 0 := by
  rw [blockIncl, blockIncl, conjTranspose_submatrix, conjTranspose_one,
    ← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
  ext i j
  simp [one_apply, h]

/-- The ranges of the inclusions of the summands fill the block sum. -/
theorem sum_blockIncl :
    ∑ a, blockIncl a * (blockIncl (σ := σ) a)ᴴ = 1 := by
  ext x y
  have : (1 : Matrix (Σ b, σ b) (Σ b, σ b) ℂ) x y =
      ∑ z, (1 : Matrix (Σ b, σ b) (Σ b, σ b) ℂ) x z * (1 : Matrix (Σ b, σ b) (Σ b, σ b) ℂ) z y :=
    by rw [← Matrix.mul_apply, Matrix.one_mul]
  rw [this, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.mul_apply, blockIncl, submatrix_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp [one_apply, eq_comm]

end BlockSum

section Star

variable [StarRing A] [StarModule ℂ A]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- The adjoint of an intertwiner between unitaries intertwines in the opposite direction. -/
theorem conjTranspose_mem_intertwiners {v : Matrix ι ι A} {w : Matrix κ κ A}
    (hv : v ∈ unitary (Matrix ι ι A)) (hw : w ∈ unitary (Matrix κ κ A)) {T : Matrix κ ι ℂ}
    (hT : T ∈ intertwiners v w) : Tᴴ ∈ intertwiners w v := by
  rw [mem_intertwiners] at *
  have h1 : v * vᴴ = 1 := hv.2
  have h2 : wᴴ * w = 1 := hw.1
  have h3 : wᴴ * scalarMat A T = scalarMat A T * vᴴ := by
    calc wᴴ * scalarMat A T = wᴴ * (scalarMat A T * v * vᴴ) := by
          rw [Matrix.mul_assoc (scalarMat A T), h1, Matrix.mul_one]
      _ = scalarMat A T * vᴴ := by
          rw [hT, Matrix.mul_assoc w, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have h4 := congr_arg conjTranspose h3
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, ← scalarMat_conjTranspose] at h4

/-- An intertwiner between unitaries with positive definite `Tᴴ T` can be made an isometry
without changing its range. -/
theorem exists_isometry_intertwiner {v : Matrix ι ι A} {w : Matrix κ κ A}
    (hv : v ∈ unitary (Matrix ι ι A)) (hw : w ∈ unitary (Matrix κ κ A)) {T : Matrix κ ι ℂ}
    (hT : T ∈ intertwiners v w) (hinj : (Tᴴ * T).PosDef) :
    ∃ R : Matrix ι ι ℂ, T * R ∈ intertwiners v w ∧ (T * R)ᴴ * (T * R) = 1 := by
  obtain ⟨R, hR, hRh, hRX⟩ := exists_inv_sqrt hinj
  refine ⟨R, mul_mem_intertwiners hT (adjoin_le_intertwiners
    (mul_mem_intertwiners (conjTranspose_mem_intertwiners hv hw hT) hT) hR), ?_⟩
  rw [conjTranspose_mul, hRh.eq, Matrix.mul_assoc R, ← Matrix.mul_assoc Tᴴ, ← Matrix.mul_assoc,
    hRX]

/-- An invertible intertwiner between unitaries gives a unitary one. -/
theorem exists_unitary_intertwiner {v : Matrix ι ι A} {w : Matrix κ κ A}
    (hv : v ∈ unitary (Matrix ι ι A)) (hw : w ∈ unitary (Matrix κ κ A)) {T : Matrix κ ι ℂ}
    (hT : T ∈ intertwiners v w) {S : Matrix ι κ ℂ} (h1 : S * T = 1) (h2 : T * S = 1) :
    ∃ U ∈ intertwiners v w, Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have hinj : (Tᴴ * T).PosDef := by
    refine PosDef.conjTranspose_mul_self T fun x y h ↦ ?_
    simpa [mulVec_mulVec, h1] using congr_arg (S *ᵥ ·) h
  obtain ⟨R, hR, hRR⟩ := exists_isometry_intertwiner hv hw hT hinj
  refine ⟨T * R, hR, hRR, ?_⟩
  have hR' : ((T * R)ᴴ * T) * R = 1 := by rw [Matrix.mul_assoc, hRR]
  have hR'' := mul_eq_one_comm.mp hR'
  calc T * R * (T * R)ᴴ = T * (R * ((T * R)ᴴ * T)) * S := by
        simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = 1 := by rw [hR'', Matrix.mul_one, h2]

/-- The compression of a matrix to the range of `V`. -/
def compress (V : Matrix κ ι ℂ) (w : Matrix κ κ A) : Matrix ι ι A :=
  scalarMat A Vᴴ * w * scalarMat A V

/-- If the range projection of an isometry `V` commutes with a unitary, the compression is
unitary and `V` intertwines it with the original matrix. -/
theorem compress_mem {w : Matrix κ κ A} (hw : w ∈ unitary (Matrix κ κ A)) {V : Matrix κ ι ℂ}
    (hV : Vᴴ * V = 1) (hP : V * Vᴴ ∈ intertwiners w w) :
    compress V w ∈ unitary (Matrix ι ι A) ∧ V ∈ intertwiners (compress V w) w := by
  rw [mem_intertwiners, scalarMat_mul] at hP
  have hV' : scalarMat A Vᴴ * scalarMat A V = 1 := by rw [← scalarMat_mul, hV, scalarMat_one]
  have h1 : scalarMat A V * compress V w = w * scalarMat A V := by
    rw [compress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, Matrix.mul_assoc,
      hV', Matrix.mul_one]
  have h2 : compress V w * scalarMat A Vᴴ = scalarMat A Vᴴ * w := by
    rw [compress, Matrix.mul_assoc, Matrix.mul_assoc (scalarMat A Vᴴ) w, ← hP]
    simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
  have hwstar : (compress V w)ᴴ = scalarMat A Vᴴ * wᴴ * scalarMat A V := by
    rw [compress, conjTranspose_mul, conjTranspose_mul, ← scalarMat_conjTranspose,
      ← scalarMat_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨⟨?_, ?_⟩, h1⟩
  · rw [star_eq_conjTranspose, hwstar, Matrix.mul_assoc _ (scalarMat A V), h1]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc wᴴ, show wᴴ * w = 1 from hw.1, Matrix.one_mul, hV']
  · rw [star_eq_conjTranspose, hwstar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2,
      Matrix.mul_assoc (scalarMat A Vᴴ) w, show w * wᴴ = 1 from hw.2, Matrix.mul_one, hV']

end Star

end FreeOrth
