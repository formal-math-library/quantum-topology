/-
Relations on integer matrices that are closed under congruences and enlargements.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Congruences and enlargements of Seifert matrices

Two operations generate S-equivalence of square integer matrices: congruence by a matrix with an
inverse over `ℤ`, and enlargement by two rows and two columns.  Everything proved here holds for
every relation with these closure properties, and the transposed relation has them too, so that
one kind of enlargement stands for both.

* `Matrix.enlargeCol`, `Matrix.enlargeRow`: the two enlargements.
* `Matrix.IsSEquivClosed`: an equivalence closed under the operations.
* `Matrix.IsSEquivClosed.reduce_row`: a zero row with a unit in its column can be removed with
  one further row and column.
* `Matrix.exists_adapted_basis`: a basis adapted to a primitive vector and a skew unimodular form.
-/

namespace Matrix

open Sum

variable {ι κ : Type}

/-- The enlargement by a new column `ξ`. -/
def enlargeCol (A : Matrix ι ι ℤ) (ξ : ι → ℤ) : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ :=
  fromBlocks A (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]

/-- The enlargement by a new row `ξ`. -/
def enlargeRow (A : Matrix ι ι ℤ) (ξ : ι → ℤ) : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ :=
  (enlargeCol A.transpose ξ).transpose

/-- An equivalence of square integer matrices of all finite sizes that allows unimodular
congruence and both enlargements. -/
structure IsSEquivClosed
    (R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop) : Prop where
  /-- The relation is symmetric. -/
  symm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ},
    R A B → R B A
  /-- The relation is transitive. -/
  trans : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {A : Matrix ι ι ℤ}
    {B : Matrix κ κ ℤ} {C : Matrix μ μ ℤ}, R A B → R B C → R A C
  /-- Congruent matrices are related. -/
  congr : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (P : Matrix ι κ ℤ) (Q : Matrix κ ι ℤ), P * Q = 1 → Q * P = 1 →
      R A (P.transpose * A * P)
  /-- A matrix is related to its enlargements by a column. -/
  col : ∀ {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ) (ξ : ι → ℤ), R A (enlargeCol A ξ)
  /-- A matrix is related to its enlargements by a row. -/
  row : ∀ {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ) (ξ : ι → ℤ), R A (enlargeRow A ξ)

namespace IsSEquivClosed

variable {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
  (hR : IsSEquivClosed R)

include hR in
/-- The transposed relation is closed as well. -/
theorem transpose :
    IsSEquivClosed fun ι κ [Fintype ι] [Fintype κ] A B => R A.transpose B.transpose where
  symm h := hR.symm h
  trans h h' := hR.trans h h'
  congr A P Q h h' := by
    simpa [transpose_mul, Matrix.mul_assoc] using hR.congr A.transpose P Q h h'
  col A ξ := by simpa [enlargeRow] using hR.row A.transpose ξ
  row A ξ := by simpa [enlargeRow] using hR.col A.transpose ξ

include hR in
/-- The relation is reflexive. -/
theorem refl [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) : R A A := by
  simpa using hR.congr A (1 : Matrix ι ι ℤ) 1 (one_mul 1) (one_mul 1)

include hR in
/-- **A zero row with a unit in its column is reduced.** -/
theorem reduce_row [Fintype ι] [DecidableEq ι] (B : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ)
    (hrow : ∀ x, B (inr 1) x = 0) (hmid : B (inr 0) (inr 1) = 1)
    (hcol : ∀ i, B (inl i) (inr 1) = 0) : R B B.toBlocks₁₁ := by
  have h := hR.congr B
    (fromBlocks 1 0 (of fun r i => ![0, -B (inr 0) (inl i)] r) !![1, 0; -B (inr 0) (inr 0), 1])
    (fromBlocks 1 0 (of fun r i => ![0, B (inr 0) (inl i)] r) !![1, 0; B (inr 0) (inr 0), 1])
    (by
      ext (i | r) (j | s)
      · simp [mul_apply, Fintype.sum_sum_type, one_apply]
      · simp [mul_apply, Fintype.sum_sum_type]
      · fin_cases r <;> simp [mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]
      · fin_cases r <;> fin_cases s <;>
          simp [mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])
    (by
      ext (i | r) (j | s)
      · simp [mul_apply, Fintype.sum_sum_type, one_apply]
      · simp [mul_apply, Fintype.sum_sum_type]
      · fin_cases r <;> simp [mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]
      · fin_cases r <;> fin_cases s <;>
          simp [mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two])
  refine hR.trans h (hR.symm ?_)
  convert hR.col B.toBlocks₁₁ (fun i => B (inl i) (inr 0)) using 1
  ext (i | r) (j | s)
  · simp [enlargeCol, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hrow, hcol, toBlocks₁₁,
      one_apply]
  · fin_cases s <;>
      simp [enlargeCol, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hrow, hcol, one_apply]
  · fin_cases r <;>
      simp [enlargeCol, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hrow, hmid, one_apply]
  · fin_cases r <;> fin_cases s <;>
      simp [enlargeCol, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hrow, hmid]

include hR in
/-- **A zero column with a unit in its row is reduced.** -/
theorem reduce_col [Fintype ι] [DecidableEq ι] (B : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ)
    (hcol : ∀ x, B x (inr 1) = 0) (hmid : B (inr 1) (inr 0) = 1)
    (hrow : ∀ i, B (inr 1) (inl i) = 0) : R B B.toBlocks₁₁ := by
  have h := hR.transpose.reduce_row B.transpose hcol hmid hrow
  rwa [transpose_transpose, show B.transpose.toBlocks₁₁.transpose = B.toBlocks₁₁ from rfl] at h

end IsSEquivClosed

open Matrix in
/-- **An adapted basis.**  For a primitive vector `v` and a unimodular skew form `V - Vᵀ` there
is a basis beginning with `v` in which the form pairs `v` with the second vector alone. -/
theorem exists_adapted_basis [Fintype ι] [DecidableEq ι] (V Si : Matrix ι ι ℤ)
    (hSi : (V - V.transpose) * Si = 1) (v g : ι → ℤ) (hg : g ⬝ᵥ v = 1) :
    ∃ (m : ℕ) (P : Matrix ι (Fin 2 ⊕ Fin m) ℤ) (Q : Matrix (Fin 2 ⊕ Fin m) ι ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ (∀ i, P i (inl 0) = v i) ∧
        ∀ j, v ⬝ᵥ ((V - V.transpose) *ᵥ fun i => P i j) = if j = inl 1 then 1 else 0 := by
  set u := Si *ᵥ g
  let f : (ι → ℤ) →ₗ[ℤ] ℤ :=
    (dotProductBilin ℤ ℤ v).comp (V - V.transpose).mulVecLin
  let g₁ : (ι → ℤ) →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ g
  let g₂ : (ι → ℤ) →ₗ[ℤ] ℤ := g₁ - g₁ u • f
  have hfv : f v = 0 := by
    show v ⬝ᵥ ((V - V.transpose) *ᵥ v) = 0
    rw [sub_mulVec, dotProduct_sub, mulVec_transpose, dotProduct_mulVec, dotProduct_comm v,
      sub_self]
  have hfu : f u = 1 := by
    show v ⬝ᵥ ((V - V.transpose) *ᵥ (Si *ᵥ g)) = 1
    rw [mulVec_mulVec, hSi, one_mulVec, dotProduct_comm, hg]
  have hg₁v : g₁ v = 1 := hg
  have hgv : g₂ v = 1 := by simp [g₂, hg₁v, hfv]
  have hgu : g₂ u = 0 := by simp [g₂, hfu]
  let K := LinearMap.ker f ⊓ LinearMap.ker g₂
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) K
  let q : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - g₂.smulRight v - f.smulRight u
  let proj : (ι → ℤ) →ₗ[ℤ] K := LinearMap.codRestrict K q fun x => by
    constructor <;> simp [-zsmul_eq_mul, q, hfv, hfu, hgv, hgu]
  let e : (ι → ℤ) ≃ₗ[ℤ] (Fin 2 ⊕ Fin m → ℤ) :=
    { toFun := fun x => Sum.elim ![g₂ x, f x] (b.equivFun (proj x))
      invFun := fun c => c (inl 0) • v + c (inl 1) • u + (b.equivFun.symm (c ∘ inr) : ι → ℤ)
      map_add' := fun x y => by
        funext j
        rcases j with j | j
        · fin_cases j <;> simp [-zsmul_eq_mul]
        · simp [-zsmul_eq_mul]
      map_smul' := fun r x => by
        funext j
        rcases j with j | j
        · fin_cases j <;> simp [-zsmul_eq_mul]
        · simp [-zsmul_eq_mul]
      left_inv := fun x => by
        have hp : (proj x : ι → ℤ) = x - g₂ x • v - f x • u := rfl
        simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_comp_inr,
          LinearEquiv.symm_apply_apply, hp]
        abel
      right_inv := fun c => by
        dsimp only
        generalize hk : b.equivFun.symm (c ∘ inr) = k
        have h₁ : f (k : ι → ℤ) = 0 := k.2.1
        have h₂ : g₂ (k : ι → ℤ) = 0 := k.2.2
        funext j
        rcases j with j | j
        · fin_cases j <;> simp [-zsmul_eq_mul, map_add, map_smul, hfv, hfu, hgv, hgu, h₁, h₂]
        · have hp : proj (c (inl 0) • v + c (inl 1) • u + (k : ι → ℤ)) = k := Subtype.ext (by
            show q (c (inl 0) • v + c (inl 1) • u + (k : ι → ℤ)) = (k : ι → ℤ)
            simp [-zsmul_eq_mul, q, map_add, map_smul, hfv, hfu, hgv, hgu, h₁, h₂])
          simp only [Sum.elim_inr]
          rw [hp, ← hk, LinearEquiv.apply_symm_apply, Function.comp_apply] }
  refine ⟨m, LinearMap.toMatrix' (e.symm : (Fin 2 ⊕ Fin m → ℤ) →ₗ[ℤ] (ι → ℤ)),
    LinearMap.toMatrix' (e : (ι → ℤ) →ₗ[ℤ] (Fin 2 ⊕ Fin m → ℤ)), ?_, ?_, fun i => ?_, fun j => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · have hv : e v = Pi.single (inl 0) 1 := by
      funext j
      rcases j with j | j
      · fin_cases j <;> simp [e, hfv, hgv]
      · have hp : proj v = 0 := Subtype.ext (show q v = 0 by simp [q, hfv, hgv])
        simp [e, hp]
    rw [LinearMap.toMatrix'_apply, ← hv]
    simp
  · have hj : (fun i => LinearMap.toMatrix' (e.symm : (Fin 2 ⊕ Fin m → ℤ) →ₗ[ℤ] (ι → ℤ)) i j) =
        e.symm (Pi.single j 1) := funext fun i => LinearMap.toMatrix'_apply _ _ _
    rw [hj]
    have := congrFun (e.apply_symm_apply (Pi.single j 1)) (inl 1)
    show f (e.symm (Pi.single j 1)) = _
    simpa [e, Pi.single_apply, eq_comm] using this

end Matrix
