/-
The matrix coalgebra is simple.
-/
import Canon.RingTheory.Coalgebra.Coradical
import Canon.Lemmas.Frobenius.Examples

/-!
# The matrix coalgebra is a simple coalgebra

With the trace as counit and `E a b ↦ ∑ j, E a j ⊗ E j b` as coproduct the matrices form a simple
coalgebra: its dimension is a square, so for two rows it is the line of no element.

## Main results

* `Frobenius.isSimpleSubcoalgebra_top_matrix`: the whole matrix coalgebra is simple.
* `Frobenius.top_matrix_ne_span`: for more than one row it is no line.
-/

noncomputable section

open Coalgebra TensorProduct Matrix

namespace Frobenius

variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The value of the coproduct of the matrix coalgebra. -/
theorem comul_matrixCoalgebra (x : Matrix n n k) :
    (matrixCoalgebra k n).comul x =
      ∑ p : n × n, (x * Matrix.single p.1 p.2 1) ⊗ₜ[k] Matrix.single p.2 p.1 (1 : k) := by
  exact copairingComul_apply _ _ _ x

/-- A subcoalgebra contains the row `a` of each of its elements, moved to any row `j`. -/
theorem row_mem_of_isSubcoalgebra {E : Submodule k (Matrix n n k)}
    (hE : letI := matrixCoalgebra k n; E.IsSubcoalgebra) {x : Matrix n n k} (hx : x ∈ E)
    (a j : n) : ∑ b, x a b • Matrix.single j b (1 : k) ∈ E := by
  let := matrixCoalgebra k n
  set φ : Module.Dual k (Matrix n n k) := Matrix.entryLinearMap k k a j with hφ
  have hle : Submodule.map₂ (TensorProduct.mk k _ _) E E ≤
      E.comap ((TensorProduct.lid k _).toLinearMap ∘ₗ φ.rTensor _) :=
    Submodule.map₂_le.mpr fun y _ z hz => by simpa using E.smul_mem (φ y) hz
  have h : TensorProduct.lid k _ (φ.rTensor _ ((matrixCoalgebra k n).comul x)) ∈ E :=
    hle (hE x hx)
  rw [comul_matrixCoalgebra, map_sum, map_sum, Fintype.sum_prod_type] at h
  convert h using 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [hφ, Matrix.mul_apply, Matrix.single_apply]
  · intro c _ hc
    simp [hφ, Matrix.mul_apply, hc]
  · simp

/-- A subcoalgebra contains the column `b` of each of its elements, moved to any column `i`. -/
theorem column_mem_of_isSubcoalgebra {E : Submodule k (Matrix n n k)}
    (hE : letI := matrixCoalgebra k n; E.IsSubcoalgebra) {x : Matrix n n k} (hx : x ∈ E)
    (i b : n) : ∑ a, x a b • Matrix.single a i (1 : k) ∈ E := by
  let := matrixCoalgebra k n
  set φ : Module.Dual k (Matrix n n k) := Matrix.entryLinearMap k k i b with hφ
  have hle : Submodule.map₂ (TensorProduct.mk k _ _) E E ≤
      E.comap ((TensorProduct.rid k _).toLinearMap ∘ₗ φ.lTensor _) :=
    Submodule.map₂_le.mpr fun y hy z _ => by simpa using E.smul_mem (φ z) hy
  have h : TensorProduct.rid k _ (φ.lTensor _ ((matrixCoalgebra k n).comul x)) ∈ E :=
    hle (hE x hx)
  rw [comul_matrixCoalgebra, map_sum, map_sum] at h
  convert h using 1
  rw [Finset.sum_eq_single (b, i)]
  · ext c d
    simp [hφ, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and, eq_comm]
  · intro p _ hp
    have : Matrix.single p.2 p.1 (1 : k) i b = 0 := by
      rw [Matrix.single_apply, if_neg]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h2 h1)
    simp [hφ, this]
  · simp

/-- **The matrix coalgebra is simple**: it has no subcoalgebra but `0` and itself. -/
theorem isSimpleSubcoalgebra_top_matrix [Nonempty n] :
    letI := matrixCoalgebra k n
    (⊤ : Submodule k (Matrix n n k)).IsSimpleSubcoalgebra := by
  let := matrixCoalgebra k n
  refine ⟨fun x _ => ?_, top_ne_bot, fun E _ hE => ?_⟩
  · rw [TensorProduct.map₂_mk_top_top_eq_top]
    exact Submodule.mem_top
  by_cases h0 : E = ⊥
  · exact .inl h0
  refine .inr (eq_top_iff.2 fun y _ => ?_)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨a, b, hab⟩ : ∃ a b, x a b ≠ 0 := by
    by_contra! h
    exact hx0 (Matrix.ext h)
  rw [Matrix.matrix_eq_sum_single y]
  refine E.sum_mem fun j _ => E.sum_mem fun i _ => ?_
  have h1 := column_mem_of_isSubcoalgebra hE (row_mem_of_isSubcoalgebra hE hx a j) i b
  rw [Finset.sum_eq_single j] at h1
  · rw [show (∑ c, x a c • Matrix.single j c (1 : k)) j b = x a b by
      simp [Matrix.sum_apply, Matrix.single_apply]] at h1
    have h2 := E.smul_mem (y j i / x a b) h1
    rw [smul_smul, div_mul_cancel₀ _ hab, Matrix.smul_single, smul_eq_mul, mul_one] at h2
    exact h2
  · intro c _ hc
    simp [Matrix.sum_apply, Ne.symm hc]
  · simp

omit [DecidableEq n] in
/-- For more than one row the matrices are the line of no element. -/
theorem top_matrix_ne_span [Nontrivial n] (g : Matrix n n k) :
    (⊤ : Submodule k (Matrix n n k)) ≠ Submodule.span k {g} := by
  intro h
  have h1 : Module.finrank k (Matrix n n k) ≤ 1 := by
    rw [← finrank_top, h]
    exact (finrank_span_le_card _).trans (by simp)
  have h2 := Fintype.one_lt_card (α := n)
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at h1
  exact absurd h1 (by nlinarith)

end Frobenius
