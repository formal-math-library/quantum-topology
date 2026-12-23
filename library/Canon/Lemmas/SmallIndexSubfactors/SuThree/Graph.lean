/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Graphs
import Canon.Lemmas.SmallIndexSubfactors.SuThree.Ring

/-!
# The `su(3)₄` graph as a string graph

The ten dominant weights of `su(3)` of level four and triality `0` or `1`, joined by tensoring
with the fundamental representation. The vertices are numbered `00, 11, 30, 03, 22` (the initial
ones) and `10, 02, 21, 13, 40`; the Perron–Frobenius weight is the quantum dimension and the
eigenvalue is `c² - 1 = sin (3π/7) / sin (π/7)`.

## Main definitions

* `SmallIndexSubfactors.SuThree.β`: the eigenvalue.
* `SmallIndexSubfactors.SuThree.graph`: the string graph.
-/

open Subfactor
open SmallIndexSubfactors.SpinOne (root root_bounds value value_apply value_pos)

namespace SmallIndexSubfactors

namespace SuThree

/-- The quantum dimension `[3] = c² - 1` in `ℤ[c]`. -/
def three : SpinOne.CellRing :=
  ⟨-1, 0, 1⟩

/-- The eigenvalue `[3] = c² - 1`. -/
noncomputable def β : ℝ :=
  value three

/-- The eigenvalue as a quotient of sines. -/
theorem β_eq_sin_div : β = Real.sin (3 * Real.pi / 7) / Real.sin (Real.pi / 7) := by
  have hs : Real.sin (Real.pi / 7) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])).ne'
  rw [eq_div_iff hs, show 3 * Real.pi / 7 = 3 * (Real.pi / 7) by ring, Real.sin_three_mul, β,
    three, value_apply, root_eq_two_cos]
  push_cast
  linear_combination (4 * Real.sin (Real.pi / 7)) * Real.sin_sq_add_cos_sq (Real.pi / 7)

/-- The square of the eigenvalue lies in `(5, 21/4]`. -/
theorem β_mul_self_mem : 5 < β * β ∧ β * β ≤ 21 / 4 := by
  obtain ⟨hl, hu⟩ := root_bounds
  rw [β, three, value_apply]
  push_cast
  have h1 : (9 / 5) * (9 / 5) ≤ root * root := mul_le_mul hl hl (by norm_num) (by linarith)
  have h2 : root * root ≤ (901 / 500) * (901 / 500) :=
    mul_le_mul hu hu (by linarith) (by norm_num)
  constructor <;> nlinarith

/-- The eigenvalue is greater than one. -/
theorem one_lt_β : 1 < β := by
  obtain ⟨hl, -⟩ := root_bounds
  rw [β, three, value_apply]
  push_cast
  nlinarith

/-- `β` is positive. -/
theorem β_pos : 0 < β :=
  zero_lt_one.trans one_lt_β

/-- The edges of the graph. -/
def adjTable (a b : Fin 10) : Bool :=
  decide ((a, b) ∈ ([(0, 5), (1, 5), (1, 6), (1, 7), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7),
    (4, 8), (5, 0), (5, 1), (6, 1), (7, 1), (7, 2), (9, 2), (6, 3), (8, 3), (7, 4), (8, 4)] :
    List (Fin 10 × Fin 10)))

/-- The quantum dimensions of the vertices. -/
def weightTable (a : Fin 10) : SpinOne.CellRing :=
  ![⟨1, 0, 0⟩, ⟨-1, 1, 1⟩, ⟨-1, 0, 1⟩, ⟨-1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨-1, 1, 1⟩,
    ⟨-1, 0, 1⟩, ⟨1, 0, 0⟩] a

/-- The Perron–Frobenius weight. -/
noncomputable def weight (a : Fin 10) : ℝ :=
  value (weightTable a)

/-- Sums of weights are computed in `ℤ[c]`: if the tabulated values add up to `β` times that of
`a`, so do the weights. -/
theorem sum_weight_eq {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (f : ι → Fin 10)
    (a : Fin 10) (h : ∑ i, (if p i then weightTable (f i) else 0) = three * weightTable a) :
    ∑ i, (if p i then weight (f i) else 0) = β * weight a := by
  rw [β, weight, ← map_mul, ← h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    split_ifs
    · rfl
    · exact (map_zero _).symm

/-- The eigenvector equation of the graph. -/
theorem sum_weight (a : Fin 10) :
    ∑ b, (if adjTable a b = true then weight b else 0) = β * weight a :=
  sum_weight_eq (fun b => adjTable a b = true) (fun b => b) a (by revert a; decide)

/-- The `su(3)₄` graph with the vertices of triality `0` initial. -/
@[reducible] noncomputable def graph : StringGraph where
  V := Fin 10
  adj a b := adjTable a b = true
  adj_symm {a b} := by
    revert a b
    decide
  start a := a.1 < 5
  start_iff_not {a b} := by
    revert a b
    decide
  μ := weight
  μ_pos a := value_pos (by revert a; decide)
  β := β
  β_pos := β_pos
  sum_μ := sum_weight

/-- The graph is connected. -/
theorem isConnected_graph : graph.IsConnected :=
  AsaedaHaagerup.isConnected_of_rank graph (0 : Fin 10)
    (![0, 5, 7, 6, 7, 0, 1, 1, 3, 2] : Fin 10 → Fin 10)
    (![0, 2, 4, 4, 4, 1, 3, 3, 5, 5] : Fin 10 → ℕ)
    (by decide)

/-- The graph has an initial vertex. -/
instance : Nonempty {v // graph.start v} :=
  ⟨⟨(0 : Fin 10), by decide⟩⟩

end SuThree

end SmallIndexSubfactors
