/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.SpinOne.Ring
import Canon.Lemmas.Subfactor.Connection.Scaled

/-!
# The connection of spin one on the path `A₆`

The object of spin one of the representations of quantum `SU(2)` at level `5` acts on the path
`A₆` of the simple objects: its vertical edges join vertices at distance two and each inner vertex
to itself, twelve edges in all. The cells are real in a suitable gauge; in the scaled gauge their
entries are plus or minus one of `1 / (c [3])`, `1 / [3] ^ 2`, `c / [3] ^ 2`, units of `ℤ[c]`
with `[3] = c ^ 2 - 1`, and biunitarity is checked by evaluation.

## Main definitions

* `SmallIndexSubfactors.SpinOne.graph`: the path with its weights.
* `SmallIndexSubfactors.SpinOne.connection`: the connection, of dimension `c ^ 2 - 1`.
-/

open Subfactor

namespace SmallIndexSubfactors

namespace SpinOne

/-- Adjacency on the path with six vertices. -/
def adjTable (a b : Fin 6) : Bool :=
  a.val + 1 == b.val || b.val + 1 == a.val

/-- The bipartition of the path. -/
def evenTable (a : Fin 6) : Bool :=
  a.val % 2 == 0

/-- The eigenvector of the path: the quantum numbers. -/
def weightTable : Fin 6 → CellRing :=
  ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩]

/-- The path `A₆` as a string graph. -/
@[reducible] noncomputable def graph : StringGraph where
  V := Fin 6
  adj a b := adjTable a b = true
  adj_symm {a b} h := by revert a b; decide
  start a := evenTable a = true
  start_iff_not {a b} h := by revert a b; decide
  μ a := value (weightTable a)
  μ_pos a := value_pos (by revert a; decide)
  β := root
  β_pos := lt_of_lt_of_le (by norm_num) root_bounds.1
  sum_μ a := by
    have h : ∀ b, (if adjTable a b = true then value (weightTable b) else 0) =
        value (if adjTable a b = true then weightTable b else 0) := fun b => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun b _ => h b, ← map_sum, (by decide +kernel : ∀ a,
      ∑ b, (if adjTable a b = true then weightTable b else 0) =
        CellRing.gen * weightTable a) a, map_mul, value_gen]

/-- The path is connected. -/
theorem isConnected_graph : graph.IsConnected := by
  have h0 : ∀ n, ∀ hn : n < 6, Relation.ReflTransGen graph.adj (0 : Fin 6) ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => exact fun _ => Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn
      refine (ih (by omega)).tail (show adjTable ⟨n, by omega⟩ ⟨n + 1, hn⟩ = true from ?_)
      simp [adjTable]
  have hsymm : ∀ {a b}, Relation.ReflTransGen graph.adj a b →
      Relation.ReflTransGen graph.adj b a := fun h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head (graph.adj_symm hbc)
  exact fun a b => (hsymm (h0 a.val a.isLt)).trans (h0 b.val b.isLt)

instance : Nonempty {v // graph.start v} :=
  ⟨⟨(0 : Fin 6), by decide⟩⟩

/-- The upper ends of the vertical edges. -/
def upper : Fin 12 → Fin 6 :=
  ![0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5]

/-- The lower ends of the vertical edges. -/
def lower : Fin 12 → Fin 6 :=
  ![2, 1, 3, 0, 2, 4, 1, 3, 5, 2, 4, 3]

/-- The cells without their scales. -/
def cellTable (e e' : Fin 12) : CellRing :=
  match e.1, e'.1 with
  | 0, 1 | 1, 0 | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 3, 6 | 6, 3 | 7, 10 | 10, 7 | 8, 10 | 10, 8 =>
    ⟨-3, 0, 1⟩
  | 0, 2 | 2, 0 | 5, 8 | 8, 5 | 9, 11 | 11, 9 | 10, 11 | 11, 10 => ⟨3, 0, -1⟩
  | 2, 4 | 4, 2 | 5, 7 | 7, 5 => ⟨2, -1, 0⟩
  | 2, 5 | 5, 2 | 4, 6 | 6, 4 | 6, 9 | 9, 6 | 7, 9 | 9, 7 => ⟨-2, 1, 0⟩
  | 4, 7 | 7, 4 => ⟨0, 2, -1⟩
  | _, _ => 0

/-- The scales of the vertical edges. -/
def scaleTable : Fin 12 → CellRing :=
  ![⟨0, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 1⟩, ⟨-1, 0, 1⟩, ⟨1, 0, 0⟩,
    ⟨0, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, 0⟩]

/-- A weight sum along the vertical edges is `c ^ 2 - 1` times the weight. -/
theorem sum_weightTable : ∀ a : Fin 6,
    ∑ e, (if upper e = a then weightTable (lower e) else 0) = ⟨-1, 0, 1⟩ * weightTable a ∧
    ∑ e, (if lower e = a then weightTable (upper e) else 0) = ⟨-1, 0, 1⟩ * weightTable a := by
  decide +kernel

/-- The scaled data of the connection. -/
noncomputable def data : Connection.ScaledData value graph graph where
  E := Fin 12
  s := upper
  t := lower
  start_iff := by decide
  S := cellTable
  Δ := scaleTable
  νK := weightTable
  νL := weightTable
  k := 1
  Δ_pos e := value_pos (by revert e; decide)
  νK_pos a := value_pos (by revert a; decide)
  νL_pos b := value_pos (by revert b; decide)
  k_pos := value_pos (by decide)
  symm := by decide +kernel
  supp := by decide +kernel
  hν e e' _ _ := by ring
  left := by decide +kernel
  right := by decide +kernel
  dim := value ⟨-1, 0, 1⟩
  dim_pos := value_pos (by decide)
  sum_μ_t a := by
    rw [← map_mul, ← (sum_weightTable a).1, map_sum]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  sum_μ_s b := by
    rw [← map_mul, ← (sum_weightTable b).2, map_sum]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  β_eq := rfl

/-- The connection of spin one. -/
noncomputable abbrev connection : Connection graph graph :=
  data.toConnection

/-- The square of the dimension of the connection. -/
theorem dim_connection_mul_self : connection.dim * connection.dim = (root ^ 2 - 1) ^ 2 := by
  show value ⟨-1, 0, 1⟩ * value ⟨-1, 0, 1⟩ = _
  rw [value_apply]
  push_cast
  ring

end SpinOne

end SmallIndexSubfactors
