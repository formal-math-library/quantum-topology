/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Graphs
import Canon.Lemmas.Subfactor.Connection.Scaled

/-!
# The connection of Asaeda and Haagerup

The biunitary connection of Asaeda and Haagerup on the four graphs of index `(5 + √17) / 2`: the
two graphs of the pair, horizontally, and the two vertical graphs that join the vertices of the
first colour of the first graph to the vertices `A, C, E, G, Ã, C̃` of the second, and the other
vertices of the first graph to the vertices `1, …, 6` of the second. Its `70` cells are square
roots of elements of `ℚ(√17)`; in a suitable gauge they are
`W e e' = S e e' √(Δ e Δ e' ν (t e) ν (s e')) / 8192` with a symmetric matrix `S`, scales `Δ` and
weights `ν` in `ℤ[√17]`. The tables below give `S`, `Δ` and `ν`; biunitarity is the two
polynomial identities of `Subfactor.Connection.ScaledData`, checked by evaluation.

The `25` vertical edges are numbered `0, …, 13` (from the vertices of the first colour) and
`14, …, 24` (from the others).

## Main definitions

* `Subfactor.AsaedaHaagerup.data`: the scaled data.
* `Subfactor.AsaedaHaagerup.conn`: the connection, of dimension `β`.
* `Subfactor.AsaedaHaagerup.flipEquiv`, `Subfactor.AsaedaHaagerup.flip`: the flip of the first
  graph, which exchanges `∗` and `∗̃`, and its connection.
-/

namespace Subfactor

namespace AsaedaHaagerup

/-! ### Weights of the vertical edges -/

/-- The weight of an element of `ℤ√17` is its real value, multiplied by `β` unless `st` holds. -/
theorem weight_eq (st : Prop) [Decidable st] (x : ℤ√17) :
    weight st x = (if st then 1 else β) * toReal x := by
  unfold weight
  split_ifs <;> simp

/-- The weights at the ends of the vertical edges at a vertex whose weights add up to the entry
`x` of the table. -/
theorem sum_weight_of_eq {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (st : ι → Prop)
    [DecidablePred st] (st₀ : Prop) [Decidable st₀] (w : ι → ℤ√17) (x : ℤ√17)
    (hst : ∀ i, p i → (st i ↔ st₀)) (h : ∑ i, (if p i then w i else 0) = x) (c : ℝ) :
    ∑ i, (if p i then c * weight (st i) (w i) else 0) = c * weight st₀ x := by
  have e1 : ∀ i, (if p i then c * weight (st i) (w i) else 0) =
      c * (if st₀ then 1 else β) * toReal (if p i then w i else 0) := fun i => by
    by_cases hi : p i
    · simp only [hi, if_true, weight_eq, hst i hi]
      ring
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, ← map_sum, h, weight_eq]
  ring

/-- The weights at the ends of the vertical edges at a vertex whose weights add up to
`(5 + √17) / 2` times the entry `x` of the table. -/
theorem sum_weight_of_two_mul_eq {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (st : ι → Prop) [DecidablePred st] (st₀ : Prop) [Decidable st₀] (w : ι → ℤ√17) (x : ℤ√17)
    (hst : ∀ i, p i → (st i ↔ st₀)) (h : 2 * ∑ i, (if p i then w i else 0) = ⟨5, 1⟩ * x) :
    ∑ i, (if p i then weight (st i) (w i) else 0) = β * (β * weight st₀ x) := by
  have e1 : ∀ i, (if p i then weight (st i) (w i) else 0) =
      (if st₀ then 1 else β) * toReal (if p i then w i else 0) := fun i => by
    by_cases hi : p i
    · simp only [hi, if_true, weight_eq, hst i hi]
    · simp [hi]
  have e2 := congrArg toReal h
  rw [map_mul, map_mul, map_ofNat, ← two_mul_β_mul_self] at e2
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, ← map_sum, weight_eq]
  linear_combination ((if st₀ then 1 else β) / 2) * e2

/-- The relation between the weights at the four corners of a cell. -/
theorem weight_mul_weight {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] (x y z w : ℤ√17) (hpq : p ↔ ¬ q) (hpr : p ↔ r) (hqs : q ↔ s) :
    toReal w * toReal x * (weight q y * (β * weight r z)) =
      weight p x * (β * weight s w) * (toReal z * toReal y) := by
  by_cases hp : p
  · have hq : ¬ q := hpq.1 hp
    have hr : r := hpr.1 hp
    have hs : ¬ s := fun hs => hq (hqs.2 hs)
    rw [weight, weight, weight, weight, if_pos hp, if_neg hq, if_pos hr, if_neg hs]
    ring
  · have hq : q := not_not.1 fun hq => hp (hpq.2 hq)
    have hr : ¬ r := fun hr => hp (hpr.2 hr)
    have hs : s := hqs.1 hq
    rw [weight, weight, weight, weight, if_neg hp, if_pos hq, if_neg hr, if_pos hs]
    ring

/-! ### The tables -/

/-- The upper ends of the vertical edges. -/
def sourceTable (n : ℕ) : Fin 15 :=
  ([0, 2, 2, 4, 4, 11, 11, 13, 14, 14, 6, 6, 8, 10, 1, 1, 3, 3, 5, 5, 5, 7, 12, 12, 9] : List (Fin 15)).getD n 0

/-- The lower ends of the vertical edges. -/
def targetTable (n : ℕ) : Fin 12 :=
  ([1, 1, 3, 3, 5, 5, 7, 7, 11, 9, 5, 11, 7, 9, 0, 2, 2, 4, 4, 10, 6, 6, 6, 8, 8] : List (Fin 12)).getD n 0

/-- The rational parts of the cells, times `256`: the cell with left edge `e` and right edge `e'`
at the key `25 e + e'`. -/
def cellTable (e e' : ℕ) : ℤ√17 :=
  let n := e * 25 + e'
  if n < 350 then (if n < 145 then (if n < 91 then (if n < 41 then (if n < 39 then (if n < 15
    then (if n = 14 then ⟨256, 0⟩ else 0) else if n = 15 then ⟨256, 0⟩ else (0)) else if n = 39
    then ⟨-256, 0⟩ else (if n = 40 then ⟨-192, 64⟩ else 0)) else if n = 41 then ⟨-32, 32⟩ else
    (if n < 66 then (if n = 65 then ⟨-32, 32⟩ else 0) else if n = 66 then ⟨-49, 9⟩ else (if n =
    67 then ⟨-3, 11⟩ else 0))) else if n = 91 then ⟨-3, 11⟩ else (if n < 119 then (if n < 117
    then (if n < 93 then (if n = 92 then ⟨199, -47⟩ else 0) else if n = 93 then ⟨352, -96⟩ else
    (0)) else if n = 117 then ⟨-352, 96⟩ else (if n = 118 then ⟨-720, 176⟩ else 0)) else if n =
    119 then ⟨112, -16⟩ else (if n < 143 then (if n = 120 then ⟨112, -16⟩ else 0) else if n = 143
    then ⟨112, -16⟩ else (if n = 144 then ⟨-112, 16⟩ else 0)))) else if n = 145 then ⟨-48, 16⟩
    else (if n < 268 then (if n < 197 then (if n < 172 then (if n < 170 then (if n = 147 then
    ⟨160, -32⟩ else 0) else if n = 170 then ⟨160, -32⟩ else (0)) else if n = 172 then ⟨256, -64⟩
    else (if n = 173 then ⟨416, -96⟩ else 0)) else if n = 197 then ⟨416, -96⟩ else (if n < 222
    then (if n = 198 then ⟨416, -96⟩ else 0) else if n = 222 then ⟨-256, 64⟩ else (if n = 248
    then ⟨-192, 64⟩ else 0))) else if n = 268 then ⟨112, -16⟩ else (if n < 296 then (if n < 271
    then (if n < 270 then (if n = 269 then ⟨112, -16⟩ else 0) else if n = 270 then ⟨304, -80⟩
    else (0)) else if n = 271 then ⟨320, -64⟩ else (if n = 295 then ⟨320, -64⟩ else 0)) else if n
    = 296 then ⟨320, -64⟩ else (if n < 324 then (if n = 321 then ⟨160, -32⟩ else 0) else if n =
    324 then ⟨-256, 64⟩ else (if n = 349 then ⟨-256, 64⟩ else 0))))) else if n = 350 then ⟨256,
    0⟩ else (if n < 504 then (if n < 428 then (if n < 401 then (if n < 376 then (if n < 375 then
    (if n = 351 then ⟨-256, 0⟩ else 0) else if n = 375 then ⟨256, 0⟩ else (0)) else if n = 376
    then ⟨-192, 64⟩ else (if n = 377 then ⟨-32, 32⟩ else 0)) else if n = 401 then ⟨-32, 32⟩ else
    (if n < 403 then (if n = 402 then ⟨-49, 9⟩ else 0) else if n = 403 then ⟨-3, 11⟩ else (if n =
    427 then ⟨-3, 11⟩ else 0))) else if n = 428 then ⟨199, -47⟩ else (if n < 460 then (if n < 454
    then (if n < 453 then (if n = 429 then ⟨-352, 96⟩ else 0) else if n = 453 then ⟨352, -96⟩
    else (0)) else if n = 454 then ⟨-720, 176⟩ else (if n = 455 then ⟨112, -16⟩ else 0)) else if
    n = 460 then ⟨112, -16⟩ else (if n < 480 then (if n = 479 then ⟨112, -16⟩ else 0) else if n =
    480 then ⟨-112, 16⟩ else (if n = 485 then ⟨112, -16⟩ else 0)))) else if n = 504 then ⟨112,
    -16⟩ else (if n < 556 then (if n < 535 then (if n < 510 then (if n < 506 then (if n = 505
    then ⟨-48, 16⟩ else 0) else if n = 506 then ⟨160, -32⟩ else (0)) else if n = 510 then ⟨304,
    -80⟩ else (if n = 511 then ⟨320, -64⟩ else 0)) else if n = 535 then ⟨320, -64⟩ else (if n <
    537 then (if n = 536 then ⟨320, -64⟩ else 0) else if n = 537 then ⟨160, -32⟩ else (if n = 555
    then ⟨160, -32⟩ else 0))) else if n = 556 then ⟨256, -64⟩ else (if n < 582 then (if n < 558
    then (if n = 557 then ⟨416, -96⟩ else 0) else if n = 558 then ⟨-256, 64⟩ else (if n = 581
    then ⟨416, -96⟩ else 0)) else if n = 582 then ⟨416, -96⟩ else (if n < 612 then (if n = 584
    then ⟨-192, 64⟩ else 0) else if n = 612 then ⟨-256, 64⟩ else (if n = 613 then ⟨-256, 64⟩ else
    0)))))

/-- The scales of the vertical edges, times `8`. -/
def scaleTable (n : ℕ) : ℤ√17 :=
  ([⟨8, 0⟩, ⟨8, 0⟩, ⟨23, -1⟩, ⟨23, -1⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 4⟩, ⟨12, 4⟩, ⟨128, 32⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨40, 8⟩, ⟨128, 32⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨23, -1⟩, ⟨23, -1⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 4⟩, ⟨12, 4⟩, ⟨128, 32⟩] : List (ℤ√17)).getD n 0

/-! ### The connection -/

/-- The scaled data of the connection of Asaeda and Haagerup. -/
noncomputable def data : Connection.ScaledData toReal graph dualGraph where
  E := Fin 25
  s e := sourceTable e.1
  t e := targetTable e.1
  start_iff := by decide
  S e e' := cellTable e.1 e'.1
  Δ e := scaleTable e.1
  νK a := weightTable a.1
  νL b := dualWeightTable b.1
  k := 8192
  Δ_pos e := toReal_pos (by
    revert e
    decide)
  νK_pos a := toReal_pos (by
    revert a
    decide)
  νL_pos b := toReal_pos (by
    revert b
    decide)
  k_pos := toReal_pos (by decide)
  symm := by decide +kernel
  supp := by decide +kernel
  hν e e' h h' :=
    weight_mul_weight _ _ _ _ (graph.start_iff_not h)
      ((by decide : ∀ e : Fin 25, graph.start (sourceTable e.1) ↔
        dualGraph.start (targetTable e.1)) e)
      ((by decide : ∀ e : Fin 25, graph.start (sourceTable e.1) ↔
        dualGraph.start (targetTable e.1)) e')
  left := by decide +kernel
  right := by decide +kernel
  dim := β
  dim_pos := β_pos
  sum_μ_t a :=
    sum_weight_of_eq (fun e : Fin 25 => sourceTable e.1 = a)
      (fun e : Fin 25 => dualStartTable (targetTable e.1).1 = true) (startTable a.1 = true)
      (fun e : Fin 25 => dualWeightTable (targetTable e.1).1) (weightTable a.1)
      (by
        revert a
        decide)
      ((by decide : ∀ a : Fin 15, ∑ e : Fin 25, (if sourceTable e.1 = a then
        dualWeightTable (targetTable e.1).1 else 0) = weightTable a.1) a) β
  sum_μ_s b :=
    sum_weight_of_two_mul_eq (fun e : Fin 25 => targetTable e.1 = b)
      (fun e : Fin 25 => startTable (sourceTable e.1).1 = true) (dualStartTable b.1 = true)
      (fun e : Fin 25 => weightTable (sourceTable e.1).1) (dualWeightTable b.1)
      (by
        revert b
        decide)
      ((by decide : ∀ b : Fin 12, 2 * ∑ e : Fin 25, (if targetTable e.1 = b then
        weightTable (sourceTable e.1).1 else 0) = ⟨5, 1⟩ * dualWeightTable b.1) b)
  β_eq := rfl

/-- The connection of Asaeda and Haagerup. -/
noncomputable def conn : Connection graph dualGraph :=
  data.toConnection

/-- The square of the dimension of the Asaeda–Haagerup connection is `(5 + √17) / 2`. -/
theorem dim_conn_mul_self : conn.dim * conn.dim = (5 + Real.sqrt 17) / 2 :=
  β_mul_self

/-! ### The flip -/

/-- The flip of the first graph on the numbers of the vertices: it exchanges `∗` and `∗̃`, `a` and
`ã`, `b` and `b̃`, `c` and `c̃`, `d` and `d̃`, `h` and `h̃`, and fixes `e`, `f`, `g`. -/
def flipTable (n : ℕ) : Fin 15 :=
  ([10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 12, 14, 13] : List (Fin 15)).getD n 0

/-- The flip of the first graph. -/
def flipEquiv : graph.V ≃ graph.V where
  toFun a := flipTable a.1
  invFun a := flipTable a.1
  left_inv := by decide
  right_inv := by decide

/-- The flip of the vertices preserves adjacency in the graph. -/
theorem adj_flipEquiv : ∀ a b, graph.adj (flipEquiv a) (flipEquiv b) ↔ graph.adj a b := by
  decide

/-- The flip of the vertices preserves the starting vertices. -/
theorem start_flipEquiv : ∀ a, graph.start (flipEquiv a) ↔ graph.start a := by
  decide

/-- The flip of the vertices preserves the table of weights. -/
theorem weightTable_flipEquiv : ∀ a : Fin 15, weightTable (flipEquiv a).1 = weightTable a.1 := by
  decide

/-- The flip of the vertices preserves the weights `graph.μ`. -/
theorem μ_flipEquiv (a : graph.V) : graph.μ (flipEquiv a) = graph.μ a := by
  have h1 : (startTable (flipEquiv a).1 = true) = (startTable a.1 = true) :=
    propext (start_flipEquiv a)
  change weight _ _ = weight _ _
  simp only [h1, weightTable_flipEquiv a]

/-- The connection of the flip of the first graph. -/
noncomputable def flip : Connection graph graph :=
  Connection.ofAut flipEquiv adj_flipEquiv start_flipEquiv μ_flipEquiv

end AsaedaHaagerup

end Subfactor
