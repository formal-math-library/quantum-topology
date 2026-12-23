import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.AsaedaHaagerup
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic

/-!
# Positive eigenvectors of the Haagerup and Asaeda–Haagerup graphs

For each of the four graphs of `Canon.PrincipalGraph.Haagerup` and
`Canon.PrincipalGraph.AsaedaHaagerup` this file gives an explicit vector with entries `> 0` that
is an eigenvector of the adjacency matrix, with eigenvalue `√((5 + √13) / 2)` for the Haagerup
pair and `√((5 + √17) / 2)` for the Asaeda–Haagerup pair.  By the Perron–Frobenius theorem, or
by Schur's test (`Canon.Lemmas.Matrix.PerronSchur`), this eigenvalue is the norm of the graph.

Write `μ` for `(5 + √d) / 2` and `l` for `√μ`, so that `μ ^ 2 = 5 μ - 3` for `d = 13` and
`μ ^ 2 = 5 μ - 2` for `d = 17`.  Vertices at even distance from the base vertex carry a polynomial
in `μ`; vertices at odd distance carry `l` times a polynomial in `μ`.
-/

namespace PointedGraph

/-- The number `(5 + √13) / 2` satisfies `μ ^ 2 = 5 μ - 3`. -/
theorem haagerup_mu_sq : ((5 + Real.sqrt 13) / 2) ^ 2 = 5 * ((5 + Real.sqrt 13) / 2) - 3 := by
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h13

/-- The number `(5 + √17) / 2` satisfies `μ ^ 2 = 5 μ - 2`. -/
theorem asaedaHaagerup_mu_sq :
    ((5 + Real.sqrt 17) / 2) ^ 2 = 5 * ((5 + Real.sqrt 17) / 2) - 2 := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h17

/-- The number `(5 + √13) / 2` is larger than `4`. -/
theorem haagerup_mu_gt : 4 < (5 + Real.sqrt 13) / 2 := by
  have h : (3 : ℝ) < Real.sqrt 13 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The number `(5 + √17) / 2` is larger than `4`. -/
theorem asaedaHaagerup_mu_gt : 4 < (5 + Real.sqrt 17) / 2 := by
  have h : (3 : ℝ) < Real.sqrt 17 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The edge counts of the first graph of the Haagerup pair, as an explicit table. -/
theorem haagerup_adj_eq_table : ∀ v w : Fin 10, haagerup.adj v w =
    (![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 1, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0]] :
      Fin 10 → Fin 10 → ℕ) v w := by
  decide

/-- A positive eigenvector of the adjacency matrix of the first graph of the Haagerup pair.  With
`μ = (5 + √13) / 2` and `l = √μ` its entries are `1, l, μ - 1, l (μ - 2)` along the arm `0, 1, 2, 3` and the same values at equal distance from the centre on the other two arms. -/
noncomputable def haagerupPerron : Fin 10 → ℝ :=
  let μ : ℝ := (5 + Real.sqrt 13) / 2
  let l : ℝ := Real.sqrt μ
  ![1, l, μ - 1, l * (μ - 2), μ - 1, l, 1, μ - 1, l, 1]

/-- The entries of `haagerupPerron` are positive. -/
theorem haagerupPerron_pos (v : Fin 10) : 0 < haagerupPerron v := by
  have hμ : 4 < (5 + Real.sqrt 13) / 2 := haagerup_mu_gt
  have hl : 0 < Real.sqrt ((5 + Real.sqrt 13) / 2) := Real.sqrt_pos.mpr (by linarith)
  simp only [haagerupPerron]
  generalize Real.sqrt ((5 + Real.sqrt 13) / 2) = l at *
  generalize (5 + Real.sqrt 13) / 2 = μ at *
  fin_cases v <;> simp <;> first | positivity | linarith | exact mul_pos hl (by linarith)

/-- The vector `haagerupPerron` is an eigenvector of the adjacency matrix of
the first graph of the Haagerup pair, with eigenvalue `√((5 + √13) / 2)`. -/
theorem haagerup_adj_perron (v : Fin 10) :
    ∑ w, (haagerup.adj v w : ℝ) * haagerupPerron w
      = Real.sqrt ((5 + Real.sqrt 13) / 2) * haagerupPerron v := by
  have hμ : ((5 + Real.sqrt 13) / 2) ^ 2 = 5 * ((5 + Real.sqrt 13) / 2) - 3 := haagerup_mu_sq
  have hμpos : (0 : ℝ) ≤ (5 + Real.sqrt 13) / 2 := by positivity
  have hl : Real.sqrt ((5 + Real.sqrt 13) / 2) ^ 2 = (5 + Real.sqrt 13) / 2 :=
    Real.sq_sqrt hμpos
  simp only [haagerup_adj_eq_table, haagerupPerron]
  generalize Real.sqrt ((5 + Real.sqrt 13) / 2) = l at *
  generalize (5 + Real.sqrt 13) / 2 = μ at *
  fin_cases v
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 2)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]

/-- The edge counts of the second graph of the Haagerup pair, as an explicit table. -/
theorem haagerupDual_adj_eq_table : ∀ v w : Fin 8, haagerupDual.adj v w =
    (![![0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 1, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 1, 1],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0]] :
      Fin 8 → Fin 8 → ℕ) v w := by
  decide

/-- A positive eigenvector of the adjacency matrix of the second graph of the Haagerup pair.  With
`μ = (5 + √13) / 2` and `l = √μ` its entries are `1, l, μ - 1, l (μ - 2), μ` along the path `0, …, 4`, then `μ - 2` at the leaf `5` and `l` at the leaves `6`, `7`. -/
noncomputable def haagerupDualPerron : Fin 8 → ℝ :=
  let μ : ℝ := (5 + Real.sqrt 13) / 2
  let l : ℝ := Real.sqrt μ
  ![1, l, μ - 1, l * (μ - 2), μ, μ - 2, l, l]

/-- The entries of `haagerupDualPerron` are positive. -/
theorem haagerupDualPerron_pos (v : Fin 8) : 0 < haagerupDualPerron v := by
  have hμ : 4 < (5 + Real.sqrt 13) / 2 := haagerup_mu_gt
  have hl : 0 < Real.sqrt ((5 + Real.sqrt 13) / 2) := Real.sqrt_pos.mpr (by linarith)
  simp only [haagerupDualPerron]
  generalize Real.sqrt ((5 + Real.sqrt 13) / 2) = l at *
  generalize (5 + Real.sqrt 13) / 2 = μ at *
  fin_cases v <;> simp <;> first | positivity | linarith | exact mul_pos hl (by linarith)

/-- The vector `haagerupDualPerron` is an eigenvector of the adjacency matrix of
the second graph of the Haagerup pair, with eigenvalue `√((5 + √13) / 2)`. -/
theorem haagerupDual_adj_perron (v : Fin 8) :
    ∑ w, (haagerupDual.adj v w : ℝ) * haagerupDualPerron w
      = Real.sqrt ((5 + Real.sqrt 13) / 2) * haagerupDualPerron v := by
  have hμ : ((5 + Real.sqrt 13) / 2) ^ 2 = 5 * ((5 + Real.sqrt 13) / 2) - 3 := haagerup_mu_sq
  have hμpos : (0 : ℝ) ≤ (5 + Real.sqrt 13) / 2 := by positivity
  have hl : Real.sqrt ((5 + Real.sqrt 13) / 2) ^ 2 = (5 + Real.sqrt 13) / 2 :=
    Real.sq_sqrt hμpos
  simp only [haagerupDual_adj_eq_table, haagerupDualPerron]
  generalize Real.sqrt ((5 + Real.sqrt 13) / 2) = l at *
  generalize (5 + Real.sqrt 13) / 2 = μ at *
  fin_cases v
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 2)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ

/-- The edge counts of the first graph of the Asaeda–Haagerup pair, as an explicit table. -/
theorem asaedaHaagerup_adj_eq_table : ∀ v w : Fin 15, asaedaHaagerup.adj v w =
    (![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]] :
      Fin 15 → Fin 15 → ℕ) v w := by
  decide

/-- A positive eigenvector of the adjacency matrix of the first graph of the Asaeda–Haagerup pair.  With
`μ = (5 + √17) / 2` and `l = √μ` its entries are `1, l, μ - 1, l (μ - 2), 2 μ - 1, l (μ + 1)` along `0, …, 5`, symmetric under `k ↦ 10 - k` on the path, then `2 μ` at `11`, `l (μ - 1)` at `12` and `μ - 1` at the leaves `13`, `14`. -/
noncomputable def asaedaHaagerupPerron : Fin 15 → ℝ :=
  let μ : ℝ := (5 + Real.sqrt 17) / 2
  let l : ℝ := Real.sqrt μ
  ![1, l, μ - 1, l * (μ - 2), 2 * μ - 1, l * (μ + 1), 2 * μ - 1, l * (μ - 2), μ - 1, l, 1, 2 * μ, l * (μ - 1), μ - 1, μ - 1]

/-- The entries of `asaedaHaagerupPerron` are positive. -/
theorem asaedaHaagerupPerron_pos (v : Fin 15) : 0 < asaedaHaagerupPerron v := by
  have hμ : 4 < (5 + Real.sqrt 17) / 2 := asaedaHaagerup_mu_gt
  have hl : 0 < Real.sqrt ((5 + Real.sqrt 17) / 2) := Real.sqrt_pos.mpr (by linarith)
  simp only [asaedaHaagerupPerron]
  generalize Real.sqrt ((5 + Real.sqrt 17) / 2) = l at *
  generalize (5 + Real.sqrt 17) / 2 = μ at *
  fin_cases v <;> simp <;> first | positivity | linarith | exact mul_pos hl (by linarith)

/-- The vector `asaedaHaagerupPerron` is an eigenvector of the adjacency matrix of
the first graph of the Asaeda–Haagerup pair, with eigenvalue `√((5 + √17) / 2)`. -/
theorem asaedaHaagerup_adj_perron (v : Fin 15) :
    ∑ w, (asaedaHaagerup.adj v w : ℝ) * asaedaHaagerupPerron w
      = Real.sqrt ((5 + Real.sqrt 17) / 2) * asaedaHaagerupPerron v := by
  have hμ : ((5 + Real.sqrt 17) / 2) ^ 2 = 5 * ((5 + Real.sqrt 17) / 2) - 2 := asaedaHaagerup_mu_sq
  have hμpos : (0 : ℝ) ≤ (5 + Real.sqrt 17) / 2 := by positivity
  have hl : Real.sqrt ((5 + Real.sqrt 17) / 2) ^ 2 = (5 + Real.sqrt 17) / 2 :=
    Real.sq_sqrt hμpos
  simp only [asaedaHaagerup_adj_eq_table, asaedaHaagerupPerron]
  generalize Real.sqrt ((5 + Real.sqrt 17) / 2) = l at *
  generalize (5 + Real.sqrt 17) / 2 = μ at *
  fin_cases v
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 2)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ + 1)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 2)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 1)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]

/-- The edge counts of the second graph of the Asaeda–Haagerup pair, as an explicit table. -/
theorem asaedaHaagerupDual_adj_eq_table : ∀ v w : Fin 12, asaedaHaagerupDual.adj v w =
    (![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]] :
      Fin 12 → Fin 12 → ℕ) v w := by
  decide

/-- A positive eigenvector of the adjacency matrix of the second graph of the Asaeda–Haagerup pair.  With
`μ = (5 + √17) / 2` and `l = √μ` its entries are `1, l, μ - 1, l (μ - 2), 2 μ - 1, l (μ + 1), 3 μ - 2, l (μ - 1), μ, l` along the path `0, …, 9`, then `μ + 1` at the leaf `10` and `l (μ - 2)` at the leaf `11`. -/
noncomputable def asaedaHaagerupDualPerron : Fin 12 → ℝ :=
  let μ : ℝ := (5 + Real.sqrt 17) / 2
  let l : ℝ := Real.sqrt μ
  ![1, l, μ - 1, l * (μ - 2), 2 * μ - 1, l * (μ + 1), 3 * μ - 2, l * (μ - 1), μ, l, μ + 1, l * (μ - 2)]

/-- The entries of `asaedaHaagerupDualPerron` are positive. -/
theorem asaedaHaagerupDualPerron_pos (v : Fin 12) : 0 < asaedaHaagerupDualPerron v := by
  have hμ : 4 < (5 + Real.sqrt 17) / 2 := asaedaHaagerup_mu_gt
  have hl : 0 < Real.sqrt ((5 + Real.sqrt 17) / 2) := Real.sqrt_pos.mpr (by linarith)
  simp only [asaedaHaagerupDualPerron]
  generalize Real.sqrt ((5 + Real.sqrt 17) / 2) = l at *
  generalize (5 + Real.sqrt 17) / 2 = μ at *
  fin_cases v <;> simp <;> first | positivity | linarith | exact mul_pos hl (by linarith)

/-- The vector `asaedaHaagerupDualPerron` is an eigenvector of the adjacency matrix of
the second graph of the Asaeda–Haagerup pair, with eigenvalue `√((5 + √17) / 2)`. -/
theorem asaedaHaagerupDual_adj_perron (v : Fin 12) :
    ∑ w, (asaedaHaagerupDual.adj v w : ℝ) * asaedaHaagerupDualPerron w
      = Real.sqrt ((5 + Real.sqrt 17) / 2) * asaedaHaagerupDualPerron v := by
  have hμ : ((5 + Real.sqrt 17) / 2) ^ 2 = 5 * ((5 + Real.sqrt 17) / 2) - 2 := asaedaHaagerup_mu_sq
  have hμpos : (0 : ℝ) ≤ (5 + Real.sqrt 17) / 2 := by positivity
  have hl : Real.sqrt ((5 + Real.sqrt 17) / 2) ^ 2 = (5 + Real.sqrt 17) / 2 :=
    Real.sq_sqrt hμpos
  simp only [asaedaHaagerupDual_adj_eq_table, asaedaHaagerupDualPerron]
  generalize Real.sqrt ((5 + Real.sqrt 17) / 2) = l at *
  generalize (5 + Real.sqrt 17) / 2 = μ at *
  fin_cases v
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 2)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ + 1)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 1)) * hl + (-1) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (l * (0)) * hμ
  · simp [Fin.sum_univ_succ]
    linear_combination (-(1)) * hl + (0) * hμ
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linear_combination (-(μ - 2)) * hl + (-1) * hμ

end PointedGraph
