/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Graphs
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Ring

/-!
# The `2221` graph as a string graph

The graph with one vertex of valence three, two arms of length two, a third arm of length two
towards the base point and one arm of length one, with its Perron–Frobenius weight for the
eigenvalue `β = √((5 + √21) / 2)`. The vertices are numbered `0 — 1 — 2 — 3 — 4`, `2 — 5 — 6`,
`2 — 7`. It occurs twice in the connection: with the initial vertices `0, 2, 4, 6`
(`SmallIndexSubfactors.Izumi2221.graph`) and with `1, 3, 5, 7` (`dualGraph`).

## Main definitions

* `SmallIndexSubfactors.Izumi2221.β`: the eigenvalue.
* `SmallIndexSubfactors.Izumi2221.graph`, `dualGraph`: the two string graphs.
-/

open Subfactor

namespace SmallIndexSubfactors

namespace Izumi2221

/-- The eigenvalue `√((5 + √21) / 2)` of the `2221` graph. -/
noncomputable def β : ℝ :=
  Real.sqrt (toReal ⟨2, 1⟩)

/-- The square of `β`. -/
theorem β_mul_self : β * β = toReal ⟨2, 1⟩ :=
  Real.mul_self_sqrt (toReal_pos (by decide)).le

/-- `β` is greater than one. -/
theorem one_lt_β : 1 < β := by
  rw [β, Real.lt_sqrt (by norm_num), toReal_index]
  have := Real.sqrt_nonneg 21
  linarith

/-- `β` is positive. -/
theorem β_pos : 0 < β :=
  zero_lt_one.trans one_lt_β

/-- The adjacency of the `2221` graph. -/
def adjTable (a b : Fin 8) : Bool :=
  decide ((a, b) ∈ ([(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (2, 5), (5, 2),
    (5, 6), (6, 5), (2, 7), (7, 2)] : List (Fin 8 × Fin 8)))

/-- The vertices `0, 2, 4, 6` at even distance from `0`. -/
def evenTable (a : Fin 8) : Bool :=
  decide (a.1 % 2 = 0)

/-- The entries of the eigenvector, multiplied by `β` at the vertices `1, 3, 5, 7`. -/
def weightTable (a : Fin 8) : IndexRing :=
  ![⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩] a

/-- The Perron–Frobenius weight. -/
noncomputable def weight (a : Fin 8) : ℝ :=
  if evenTable a = true then toReal (weightTable a) else toReal (weightTable a) / β

/-- The weights are positive. -/
theorem weight_pos (a : Fin 8) : 0 < weight a := by
  have h : 0 < toReal (weightTable a) := toReal_pos (by revert a; decide)
  unfold weight
  split_ifs
  · exact h
  · exact div_pos h β_pos

/-- Sums of weights over vertices of one parity: `∑ w = x` for the tabulated values gives the
sum of the weights, divided by `β` at the odd vertices. -/
theorem sum_weight_of_eq {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (f : ι → Fin 8)
    (b : Bool) (x : IndexRing) (hb : ∀ i, p i → evenTable (f i) = b)
    (h : ∑ i, (if p i then weightTable (f i) else 0) = x) :
    ∑ i, (if p i then weight (f i) else 0) =
      if b = true then toReal x else toReal x / β := by
  have e1 : ∀ i, (if p i then weight (f i) else 0) =
      (if b = true then 1 else β⁻¹) * toReal (if p i then weightTable (f i) else 0) := fun i => by
    by_cases hi : p i
    · rw [if_pos hi, if_pos hi, weight, hb i hi]
      split_ifs <;> ring
    · rw [if_neg hi, if_neg hi, map_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, ← map_sum, h]
  split_ifs <;> ring

/-- The eigenvector equation for a vertex `a` and vertices of the other parity whose tabulated
entries add up to `θ + 2` times that of `a` (`a` even) or to that of `a` (`a` odd). -/
theorem sum_weight_eq_β_mul {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → Fin 8) (a : Fin 8) (hb : ∀ i, p i → evenTable (f i) = !evenTable a)
    (h : ∑ i, (if p i then weightTable (f i) else 0) =
      if evenTable a = true then ⟨2, 1⟩ * weightTable a else weightTable a) :
    ∑ i, (if p i then weight (f i) else 0) = β * weight a := by
  rw [sum_weight_of_eq p f _ _ hb h, weight]
  have hβ := β_pos.ne'
  cases evenTable a
  · rw [if_pos (by rfl), if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    field_simp
  · rw [if_neg (by decide), if_pos rfl, if_pos rfl, map_mul, ← β_mul_self]
    field_simp

/-- The eigenvector equation of the graph. -/
theorem sum_weight (a : Fin 8) :
    ∑ b, (if adjTable a b = true then weight b else 0) = β * weight a :=
  sum_weight_eq_β_mul (fun b => adjTable a b = true) (fun b => b) a
    (by revert a; decide) (by revert a; decide)

/-- The `2221` graph with the initial vertices `0, 2, 4, 6`. -/
@[reducible] noncomputable def graph : StringGraph where
  V := Fin 8
  adj a b := adjTable a b = true
  adj_symm {a b} := by
    revert a b
    decide
  start a := evenTable a = true
  start_iff_not {a b} := by
    revert a b
    decide
  μ := weight
  μ_pos := weight_pos
  β := β
  β_pos := β_pos
  sum_μ := sum_weight

/-- The `2221` graph with the initial vertices `1, 3, 5, 7`. -/
@[reducible] noncomputable def dualGraph : StringGraph where
  V := Fin 8
  adj a b := adjTable a b = true
  adj_symm {a b} := by
    revert a b
    decide
  start a := evenTable a = false
  start_iff_not {a b} := by
    revert a b
    decide
  μ := weight
  μ_pos := weight_pos
  β := β
  β_pos := β_pos
  sum_μ := sum_weight

/-- The graph is connected. -/
theorem isConnected_graph : graph.IsConnected :=
  AsaedaHaagerup.isConnected_of_rank graph (0 : Fin 8)
    (![0, 0, 1, 2, 3, 2, 5, 2] : Fin 8 → Fin 8) (![0, 1, 2, 3, 4, 3, 4, 3] : Fin 8 → ℕ)
    (by decide)

end Izumi2221

end SmallIndexSubfactors
