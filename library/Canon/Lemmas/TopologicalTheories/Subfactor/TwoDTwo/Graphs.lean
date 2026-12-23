/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Ring
import Canon.Lemmas.Subfactor.StringAlgebra.Vertex

/-!
# The two 2D2 graphs as string graphs

The graphs of the 2D2 pair have modulus `√(3 + √5) = √2 φ`. The larger one has ten vertices: the
even ones `0, …, 5` are the base, the vertex of depth two and the four of depth four, `6, …, 9`
are the odd ones. The smaller one has eight: `0, …, 3` are even, `4, …, 7` odd. Both carry their
Perron vectors, in `ℤ[√φ]` up to one factor for each colour.

## Main definitions

* `FarTopology.Subfactor.TwoDTwo.modulus`: the modulus `√2 φ`.
* `FarTopology.Subfactor.TwoDTwo.bigGraph`, `smallGraph`: the two graphs.
-/

open Subfactor

namespace FarTopology.Subfactor.TwoDTwo

/-- The modulus `√2 φ = √(3 + √5)`. -/
noncomputable def modulus : ℝ :=
  Real.sqrt 2 * Real.goldenRatio

/-- The modulus is positive. -/
theorem modulus_pos : 0 < modulus :=
  mul_pos (Real.sqrt_pos.2 two_pos) Real.goldenRatio_pos

/-- The square of the modulus is `2 φ ^ 2`, the value of `2 + 2 s ^ 2`. -/
theorem modulus_sq : modulus * modulus = value ⟨2, 0, 2, 0⟩ := by
  rw [modulus, mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), value_apply, root_sq]
  push_cast
  linear_combination 2 * Real.goldenRatio_sq

/-- The square of the modulus is `3 + √5`. -/
theorem modulus_sq_eq : modulus * modulus = 3 + Real.sqrt 5 := by
  rw [modulus_sq, value_apply, root_sq, Real.goldenRatio]
  push_cast
  ring

/-- The factor of a colour: one at even vertices, the modulus at odd ones. -/
noncomputable def colourFactor (even : Bool) : ℝ :=
  if even then 1 else modulus

/-- The factor of a colour is positive. -/
theorem colourFactor_pos (even : Bool) : 0 < colourFactor even := by
  unfold colourFactor
  split_ifs
  exacts [one_pos, modulus_pos]

/-- Two factors of opposite colours: multiplying by the modulus. -/
theorem colourFactor_not (even : Bool) : modulus * colourFactor even =
    colourFactor (!even) * value (if even then 1 else ⟨2, 0, 2, 0⟩) := by
  cases even <;> simp [colourFactor, modulus_sq]

/-- A weight table balanced by an adjacency table gives the equation of a Perron vector. -/
theorem sum_weight_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (even : Fin n → Bool)
    (w : Fin n → CellRing) (hcol : ∀ a b, adj a b = true → even b = !even a)
    (hw : ∀ a, ∑ b, (if adj a b = true then w b else 0) =
      (if even a = true then 1 else ⟨2, 0, 2, 0⟩) * w a) (a : Fin n) :
    ∑ b, (if adj a b = true then colourFactor (even b) * value (w b) else 0) =
      modulus * (colourFactor (even a) * value (w a)) := by
  have h : ∀ b, (if adj a b = true then colourFactor (even b) * value (w b) else 0) =
      colourFactor (!even a) * value (if adj a b = true then w b else 0) := fun b => by
    split_ifs with hab
    · rw [hcol a b hab]
    · rw [map_zero, mul_zero]
  rw [Finset.sum_congr rfl fun b _ => h b, ← Finset.mul_sum, ← map_sum, hw, map_mul, ← mul_assoc,
    ← mul_assoc, colourFactor_not]

/-- The edges of the larger graph. -/
def bigAdjTable (a b : Fin 10) : Bool :=
  (a, b) ∈ ([(0, 6), (1, 6), (1, 7), (1, 8), (2, 7), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)] :
    List (Fin 10 × Fin 10)) ||
  (b, a) ∈ ([(0, 6), (1, 6), (1, 7), (1, 8), (2, 7), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)] :
    List (Fin 10 × Fin 10))

/-- The even vertices of the larger graph. -/
def bigEven (a : Fin 10) : Bool :=
  decide (a.val < 6)

/-- The Perron vector of the larger graph without the factor of the colour. -/
def bigWeight : Fin 10 → CellRing :=
  ![1, ⟨1, 0, 2, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩,
    1, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, 1]

/-- The larger graph of the 2D2 pair. -/
@[reducible] noncomputable def bigGraph : StringGraph where
  V := Fin 10
  adj a b := bigAdjTable a b = true
  adj_symm {a b} h := by revert a b; decide
  start a := bigEven a = true
  start_iff_not {a b} h := by revert a b; decide
  μ a := colourFactor (bigEven a) * value (bigWeight a)
  μ_pos a := mul_pos (colourFactor_pos _) (value_pos (by revert a; decide))
  β := modulus
  β_pos := modulus_pos
  sum_μ a := sum_weight_eq bigAdjTable bigEven bigWeight (by decide) (by decide +kernel) a

/-- The edges of the smaller graph. -/
def smallAdjTable (a b : Fin 8) : Bool :=
  (a, b) ∈ ([(0, 4), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7)] :
    List (Fin 8 × Fin 8)) ||
  (b, a) ∈ ([(0, 4), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7)] :
    List (Fin 8 × Fin 8))

/-- The even vertices of the smaller graph. -/
def smallEven (a : Fin 8) : Bool :=
  decide (a.val < 4)

/-- The Perron vector of the smaller graph without the factor of the colour. -/
def smallWeight : Fin 8 → CellRing :=
  ![1, ⟨1, 0, 2, 0⟩, ⟨1, 0, 2, 0⟩, 1, 1, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, 1]

/-- The smaller graph of the 2D2 pair. Its start vertices are the odd ones, as the vertical edges
of the standard connection carry even vertices of the larger graph to odd vertices of this one. -/
@[reducible] noncomputable def smallGraph : StringGraph where
  V := Fin 8
  adj a b := smallAdjTable a b = true
  adj_symm {a b} h := by revert a b; decide
  start a := smallEven a = false
  start_iff_not {a b} h := by revert a b; decide
  μ a := colourFactor (smallEven a) * value (smallWeight a)
  μ_pos a := mul_pos (colourFactor_pos _) (value_pos (by revert a; decide))
  β := modulus
  β_pos := modulus_pos
  sum_μ a := sum_weight_eq smallAdjTable smallEven smallWeight (by decide) (by decide +kernel) a

/-- A graph all of whose vertices are reached from one vertex is connected. -/
theorem isConnected_of_reach {K : StringGraph} (o : K.V)
    (h : ∀ a, Relation.ReflTransGen K.adj o a) : K.IsConnected := by
  have hsymm : ∀ {a b}, Relation.ReflTransGen K.adj a b →
      Relation.ReflTransGen K.adj b a := fun h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head (K.adj_symm hbc)
  exact fun a b => (hsymm (h a)).trans (h b)

/-- The larger graph is connected. -/
theorem isConnected_bigGraph : bigGraph.IsConnected := by
  refine isConnected_of_reach (K := bigGraph) (0 : Fin 10) fun a => ?_
  have e6 : bigGraph.adj (0 : Fin 10) (6 : Fin 10) := by decide
  have h6 := Relation.ReflTransGen.single e6
  have h1 := h6.tail (show bigGraph.adj (6 : Fin 10) (1 : Fin 10) by decide)
  have h7 := h1.tail (show bigGraph.adj (1 : Fin 10) (7 : Fin 10) by decide)
  have h8 := h1.tail (show bigGraph.adj (1 : Fin 10) (8 : Fin 10) by decide)
  have h3 := h7.tail (show bigGraph.adj (7 : Fin 10) (3 : Fin 10) by decide)
  match a with
  | 0 => exact Relation.ReflTransGen.refl
  | 1 => exact h1
  | 2 => exact h7.tail (show bigGraph.adj (7 : Fin 10) (2 : Fin 10) by decide)
  | 3 => exact h3
  | 4 => exact h8.tail (show bigGraph.adj (8 : Fin 10) (4 : Fin 10) by decide)
  | 5 => exact h8.tail (show bigGraph.adj (8 : Fin 10) (5 : Fin 10) by decide)
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h3.tail (show bigGraph.adj (3 : Fin 10) (9 : Fin 10) by decide)

instance : Nonempty {v // bigGraph.start v} :=
  ⟨⟨(0 : Fin 10), by decide⟩⟩

instance : Nonempty {v // smallGraph.start v} :=
  ⟨⟨(4 : Fin 8), by decide⟩⟩

/-- The modulus exceeds one. -/
theorem one_lt_modulus : 1 < modulus := by
  nlinarith [modulus_sq_eq, Real.sqrt_nonneg 5, modulus_pos]

end FarTopology.Subfactor.TwoDTwo
