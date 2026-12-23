/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.StringAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# The two graphs of the Asaeda–Haagerup pair as string graphs

The first graph of the Asaeda–Haagerup pair has `15` vertices and the second one `12`. Their
Perron–Frobenius eigenvalue is `β = √((5 + √17) / 2)`, and the entries of the eigenvectors lie in
`ℤ[√17] ⊕ β ℤ[√17]`. This file builds the two graphs as `Subfactor.StringGraph`s, with the
weights given by tables over `ℤ[√17]`, and proves that the first one is connected.

The vertices of the first graph are numbered `∗, a, b, c, d, e, d̃, c̃, b̃, ã, ∗̃, f, g, h, h̃`
(`0, …, 14`; the chain `∗ — a — b — c — d — e — d̃ — c̃ — b̃ — ã — ∗̃` with the branch
`e — f — g`, `g — h`, `g — h̃`), and those of the second graph `1, A, 2, C, 3, E, 5, G, 6, Ã, 4, C̃`
(`0, …, 11`; the chain `1 — A — 2 — C — 3 — E — 5 — G — 6 — Ã` with `E — 4` and `5 — C̃`), as in
`PointedGraph.asaedaHaagerup` and `PointedGraph.asaedaHaagerupDual`. The initial vertices are the
vertices of the first colour `∗, b, d, d̃, b̃, ∗̃, f, h, h̃` of the first graph and the vertices
`A, C, E, G, Ã, C̃` of the second graph, below which the connection of Asaeda and Haagerup puts
them.

## Main definitions

* `Subfactor.AsaedaHaagerup.toReal`: the embedding of `ℤ[√17]` in the real numbers, with the
  decidable criterion `IsPos` for the positivity of an element.
* `Subfactor.AsaedaHaagerup.β`: the eigenvalue.
* `Subfactor.AsaedaHaagerup.graph`, `Subfactor.AsaedaHaagerup.dualGraph`: the two string graphs.
-/

namespace Subfactor

namespace AsaedaHaagerup

/-! ### The ring `ℤ[√17]` in the real numbers -/

/-- The embedding of `ℤ[√17]` in the real numbers. -/
noncomputable def toReal : ℤ√17 →+* ℝ :=
  Zsqrtd.toReal (by norm_num)

/-- The real value of an element `x` of `ℤ√17` is `x.re + x.im * √17`. -/
theorem toReal_apply (x : ℤ√17) : toReal x = x.re + x.im * Real.sqrt 17 := by
  simp [toReal, Zsqrtd.toReal_apply]

/-- A criterion, decidable on the two coordinates, for `x.re + x.im √17` to be positive. -/
def IsPos (x : ℤ√17) : Prop :=
  (0 ≤ x.re ∧ 0 ≤ x.im ∧ (0 < x.re ∨ 0 < x.im)) ∨ (0 < x.re ∧ 17 * x.im ^ 2 < x.re ^ 2) ∨
    (0 < x.im ∧ x.re ^ 2 < 17 * x.im ^ 2)

/-- Positivity in `ℤ√17` is decidable. -/
instance : DecidablePred IsPos := fun x => by
  unfold IsPos
  infer_instance

/-- A positive element of `ℤ√17` has positive real value. -/
theorem toReal_pos {x : ℤ√17} (h : IsPos x) : 0 < toReal x := by
  have hs : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  rw [toReal_apply]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (0 : ℝ) ≤ x.re := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ x.im := by exact_mod_cast h2
    rcases h3 with h3 | h3
    · have h3' : (0 : ℝ) < x.re := by exact_mod_cast h3
      nlinarith [mul_nonneg h2' hs.le]
    · have h3' : (0 : ℝ) < x.im := by exact_mod_cast h3
      nlinarith [mul_pos h3' hs]
  · have h1' : (0 : ℝ) < x.re := by exact_mod_cast h1
    have h2' : (17 : ℝ) * (x.im : ℝ) ^ 2 < (x.re : ℝ) ^ 2 := by exact_mod_cast h2
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith [mul_self_nonneg ((x.re : ℝ) + x.im * Real.sqrt 17)]
  · have h1' : (0 : ℝ) < x.im := by exact_mod_cast h1
    have h2' : (x.re : ℝ) ^ 2 < 17 * (x.im : ℝ) ^ 2 := by exact_mod_cast h2
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith [mul_pos h1' hs, mul_self_nonneg ((x.re : ℝ) + x.im * Real.sqrt 17)]

/-! ### The eigenvalue -/

/-- The Perron–Frobenius eigenvalue `β = √((5 + √17) / 2)` of the graphs of the Asaeda–Haagerup
pair. -/
noncomputable def β : ℝ :=
  Real.sqrt ((5 + Real.sqrt 17) / 2)

/-- The square of `β` is `(5 + √17) / 2`. -/
theorem β_mul_self : β * β = (5 + Real.sqrt 17) / 2 :=
  Real.mul_self_sqrt (by positivity)

/-- `β` is greater than one. -/
theorem one_lt_β : 1 < β := by
  rw [β, Real.lt_sqrt (by norm_num)]
  have hs : (0 : ℝ) ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  linarith

/-- `β` is positive. -/
theorem β_pos : 0 < β :=
  zero_lt_one.trans one_lt_β

/-- Twice the square of `β` is the real value of `5 + √17`. -/
theorem two_mul_β_mul_self : 2 * (β * β) = toReal ⟨5, 1⟩ := by
  rw [β_mul_self, toReal_apply]
  simp
  ring

/-! ### Weights of a bipartite graph from a table over `ℤ[√17]` -/

/-- The weight of a vertex with entry `x` of the table: `x` on the initial vertices and `β x` on
the others. -/
noncomputable def weight (st : Prop) [Decidable st] (x : ℤ√17) : ℝ :=
  if st then toReal x else β * toReal x

/-- The weight of a positive element of `ℤ√17` is positive. -/
theorem weight_pos (st : Prop) [Decidable st] {x : ℤ√17} (h : IsPos x) : 0 < weight st x := by
  unfold weight
  split_ifs
  · exact toReal_pos h
  · exact mul_pos β_pos (toReal_pos h)

/-- The eigenvector equation for the weights of a table `w` over `ℤ[√17]`, scaled by a constant
`c`: it follows from the two identities `∑ w b = w a` (at the initial vertices `a`) and
`2 ∑ w b = (5 + √17) w a` (at the others), the sums over the neighbours `b` of `a`. -/
theorem sum_weight {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj] (st : Fin n → Prop)
    [DecidablePred st] (w : Fin n → ℤ√17) (hbip : ∀ a b, adj a b → (st a ↔ ¬ st b))
    (h1 : ∀ a, st a → ∑ b, (if adj a b then w b else 0) = w a)
    (h2 : ∀ a, ¬ st a → 2 * ∑ b, (if adj a b then w b else 0) = ⟨5, 1⟩ * w a) (c : ℝ)
    (a : Fin n) :
    ∑ b, (if adj a b then c * weight (st b) (w b) else 0) = β * (c * weight (st a) (w a)) := by
  by_cases ha : st a
  · have e1 : ∀ b, (if adj a b then c * weight (st b) (w b) else 0) =
        c * β * toReal (if adj a b then w b else 0) := fun b => by
      by_cases hab : adj a b
      · have hb : ¬ st b := (hbip a b hab).1 ha
        simp only [hab, if_true, weight, hb, if_false]
        ring
      · simp [hab]
    rw [Finset.sum_congr rfl fun b _ => e1 b, ← Finset.mul_sum, ← map_sum, h1 a ha, weight,
      if_pos ha]
    ring
  · have e1 : ∀ b, (if adj a b then c * weight (st b) (w b) else 0) =
        c * toReal (if adj a b then w b else 0) := fun b => by
      by_cases hab : adj a b
      · have hb : st b := not_not.1 fun hb => ha ((hbip a b hab).2 hb)
        simp only [hab, if_true, weight, hb]
      · simp [hab]
    have e2 := congrArg toReal (h2 a ha)
    rw [map_mul, map_mul, map_ofNat, ← two_mul_β_mul_self] at e2
    rw [Finset.sum_congr rfl fun b _ => e1 b, ← Finset.mul_sum, ← map_sum, weight, if_neg ha]
    linear_combination (c / 2) * e2

/-- A graph in which every vertex other than `root` has a neighbour of smaller rank is
connected. -/
theorem isConnected_of_rank (K : StringGraph) (root : K.V) (par : K.V → K.V) (rank : K.V → ℕ)
    (h : ∀ v, v ≠ root → K.adj (par v) v ∧ rank (par v) < rank v) : K.IsConnected := by
  have key : ∀ n v, rank v ≤ n →
      Relation.ReflTransGen K.adj root v ∧ Relation.ReflTransGen K.adj v root := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hvr : v = root
      · rw [hvr]
        exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · exact absurd (h v hvr).2 (by omega)
    | succ n ih =>
      intro v hv
      by_cases hvr : v = root
      · rw [hvr]
        exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · have h1 := ih (par v) (by have := (h v hvr).2; omega)
        exact ⟨h1.1.tail (h v hvr).1, h1.2.head (K.adj_symm (h v hvr).1)⟩
  intro a b
  exact (key _ a le_rfl).2.trans (key _ b le_rfl).1

/-! ### The first graph -/

/-- The adjacency of the first graph of the Asaeda–Haagerup pair, on the numbers of the
vertices. -/
def adjTable (a b : ℕ) : Bool :=
  let n := a * 15 + b
  if n < 111 then (if n < 63 then (if n < 31 then (if n < 15 then (if n = 1 then true else false)
    else if n = 15 then true else (if n = 17 then true else false)) else if n = 31 then true else
    (if n < 47 then (if n = 33 then true else false) else if n = 47 then true else (if n = 49
    then true else false))) else if n = 63 then true else (if n < 86 then (if n < 79 then (if n =
    65 then true else false) else if n = 79 then true else (if n = 81 then true else false)) else
    if n = 86 then true else (if n < 97 then (if n = 95 then true else false) else if n = 97 then
    true else (false)))) else if n = 111 then true else (if n < 170 then (if n < 143 then (if n <
    127 then (if n = 113 then true else false) else if n = 127 then true else (if n = 129 then
    true else false)) else if n = 143 then true else (if n < 159 then (if n = 145 then true else
    false) else if n = 159 then true else (false))) else if n = 170 then true else (if n < 194
    then (if n < 191 then (if n = 177 then true else false) else if n = 191 then true else (if n
    = 193 then true else false)) else if n = 194 then true else (if n < 222 then (if n = 207 then
    true else false) else if n = 222 then true else (false))))

/-- The vertices of the first colour of the first graph. -/
def startTable (n : ℕ) : Bool :=
  if n < 8 then (if n < 4 then (if n < 2 then (if n = 0 then true else false) else if n = 2 then
    true else (false)) else if n = 4 then true else (if n = 6 then true else false)) else if n =
    8 then true else (if n < 13 then (if n < 11 then (if n = 10 then true else false) else if n =
    11 then true else (false)) else if n = 13 then true else (if n = 14 then true else false))

/-- Four times the entries of the Perron–Frobenius eigenvector of the first graph, up to the
factor `β` at the vertices of the second colour. -/
def weightTable (n : ℕ) : ℤ√17 :=
  ([⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 2⟩, ⟨2, 2⟩, ⟨16, 4⟩, ⟨14, 2⟩, ⟨16, 4⟩, ⟨2, 2⟩, ⟨6, 2⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨20, 4⟩, ⟨6, 2⟩, ⟨6, 2⟩, ⟨6, 2⟩] : List (ℤ√17)).getD n 0

/-- The first graph of the Asaeda–Haagerup pair with its Perron–Frobenius weight; the initial
vertices are those of the first colour. -/
@[reducible] noncomputable def graph : StringGraph where
  V := Fin 15
  adj a b := adjTable a.1 b.1 = true
  adj_symm {a b} := by
    revert a b
    decide
  start a := startTable a.1 = true
  start_iff_not {a b} := by
    revert a b
    decide
  μ a := weight (startTable a.1 = true) (weightTable a.1)
  μ_pos a := weight_pos _ (by
    revert a
    decide)
  β := β
  β_pos := β_pos
  sum_μ a := by
    have h := sum_weight (fun a b : Fin 15 => adjTable a.1 b.1 = true)
      (fun a : Fin 15 => startTable a.1 = true) (fun a => weightTable a.1) (by decide) (by decide)
      (by decide) 1 a
    simpa using h

/-- A neighbour of smaller rank of each vertex of the first graph other than `∗`. -/
def parentTable (n : ℕ) : Fin 15 :=
  ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 11, 12, 12] : List (Fin 15)).getD n 0

/-- The distance to `∗` in the first graph. -/
def rankTable (n : ℕ) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 8] : List ℕ).getD n 0

/-- The Asaeda–Haagerup graph is connected. -/
theorem isConnected_graph : graph.IsConnected :=
  isConnected_of_rank graph (0 : Fin 15) (fun v => parentTable v.1) (fun v => rankTable v.1)
    (by decide)

/-- The graph has a starting vertex. -/
instance : Nonempty {v // graph.start v} :=
  ⟨⟨(0 : Fin 15), by decide⟩⟩

/-! ### The second graph -/

/-- The adjacency of the second graph of the Asaeda–Haagerup pair, on the numbers of the
vertices. -/
def dualAdjTable (a b : ℕ) : Bool :=
  let n := a * 12 + b
  if n < 70 then (if n < 38 then (if n < 14 then (if n < 12 then (if n = 1 then true else false)
    else if n = 12 then true else (false)) else if n = 14 then true else (if n < 27 then (if n =
    25 then true else false) else if n = 27 then true else (false))) else if n = 38 then true
    else (if n < 53 then (if n < 51 then (if n = 40 then true else false) else if n = 51 then
    true else (false)) else if n = 53 then true else (if n < 66 then (if n = 64 then true else
    false) else if n = 66 then true else (false)))) else if n = 70 then true else (if n < 103
    then (if n < 83 then (if n < 79 then (if n = 77 then true else false) else if n = 79 then
    true else (false)) else if n = 83 then true else (if n < 92 then (if n = 90 then true else
    false) else if n = 92 then true else (false))) else if n = 103 then true else (if n < 125
    then (if n < 116 then (if n = 105 then true else false) else if n = 116 then true else
    (false)) else if n = 125 then true else (if n = 138 then true else false)))

/-- The vertices `A, C, E, G, Ã, C̃` of the second graph. -/
def dualStartTable (n : ℕ) : Bool :=
  if n < 7 then (if n < 3 then (if n = 1 then true else false) else if n = 3 then true else (if n
    = 5 then true else false)) else if n = 7 then true else (if n < 11 then (if n = 9 then true
    else false) else if n = 11 then true else (false))

/-- Four times the entries of the Perron–Frobenius eigenvector of the second graph, up to the
factors `β` and `β ^ 2` at the vertices of the two colours. -/
def dualWeightTable (n : ℕ) : ℤ√17 :=
  ([⟨5, -1⟩, ⟨4, 0⟩, ⟨-1, 1⟩, ⟨2, 2⟩, ⟨3, 1⟩, ⟨14, 2⟩, ⟨2, 2⟩, ⟨6, 2⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨9, -1⟩, ⟨2, 2⟩] : List (ℤ√17)).getD n 0

/-- The second graph of the Asaeda–Haagerup pair with its Perron–Frobenius weight; the initial
vertices are `A, C, E, G, Ã, C̃`. -/
@[reducible] noncomputable def dualGraph : StringGraph where
  V := Fin 12
  adj a b := dualAdjTable a.1 b.1 = true
  adj_symm {a b} := by
    revert a b
    decide
  start a := dualStartTable a.1 = true
  start_iff_not {a b} := by
    revert a b
    decide
  μ a := β * weight (dualStartTable a.1 = true) (dualWeightTable a.1)
  μ_pos a := mul_pos β_pos (weight_pos _ (by
    revert a
    decide))
  β := β
  β_pos := β_pos
  sum_μ a :=
    sum_weight (fun a b : Fin 12 => dualAdjTable a.1 b.1 = true)
      (fun a : Fin 12 => dualStartTable a.1 = true) (fun a => dualWeightTable a.1) (by decide)
      (by decide) (by decide) β a

end AsaedaHaagerup

end Subfactor
