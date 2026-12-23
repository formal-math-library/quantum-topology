/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Graphs
import Canon.Lemmas.Subfactor.Connection.Scaled

/-!
# The biunitary connection on the 2D2 pair

The four-partite graph of the 2D2 pair has eighteen vertical edges, from the larger graph to the
smaller one, and one biunitary connection up to gauge, with real cells. In a scaled gauge its
entries are `± 2 ^ i s ^ j` in `ℤ[√φ]`, and biunitarity is checked by evaluation.

## Main definitions

* `FarTopology.Subfactor.TwoDTwo.data`, `conn`: the data and the connection, of dimension `√2 φ`.
-/

open Subfactor

namespace FarTopology.Subfactor.TwoDTwo

/-- The upper ends of the vertical edges. -/
def upper : Fin 18 → Fin 10 :=
  ![0, 1, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9]

/-- The lower ends of the vertical edges. -/
def lower : Fin 18 → Fin 8 :=
  ![4, 4, 5, 6, 5, 6, 7, 5, 7, 6, 0, 1, 1, 2, 1, 2, 2, 3]

/-- The scales of the vertical edges. -/
def scaleTable : Fin 18 → CellRing :=
  ![2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 2, 1, 1]

/-- The cells without their scales. -/
def cellTable (e e' : Fin 18) : CellRing :=
  match e.1, e'.1 with
  | 2, 11 | 11, 2 =>
    ⟨-6, 0, 4, 0⟩
  | 1, 11 | 11, 1 =>
    ⟨-5, 0, 3, 0⟩
  | 1, 12 | 12, 1 | 2, 12 | 12, 2 | 2, 13 | 13, 2 | 3, 14 | 14, 3 =>
    ⟨-3, 0, 2, 0⟩
  | 4, 13 | 13, 4 =>
    ⟨-2, 0, 1, 0⟩
  | 0, 10 | 10, 0 | 0, 11 | 11, 0 | 1, 10 | 10, 1 | 6, 17 | 17, 6 =>
    ⟨-1, 0, 1, 0⟩
  | 5, 16 | 16, 5 | 7, 16 | 16, 7 =>
    ⟨0, -6, 0, 4⟩
  | 5, 13 | 13, 5 | 7, 15 | 15, 7 =>
    ⟨0, -5, 0, 3⟩
  | 2, 15 | 15, 2 | 3, 13 | 13, 3 | 6, 13 | 13, 6 | 6, 16 | 16, 6 | 8, 15 | 15, 8 | 8, 16
  | 16, 8 =>
    ⟨0, -3, 0, 2⟩
  | 8, 17 | 17, 8 =>
    ⟨1, 0, -1, 0⟩
  | 4, 12 | 12, 4 | 5, 12 | 12, 5 | 7, 14 | 14, 7 | 9, 14 | 14, 9 | 9, 15 | 15, 9 =>
    ⟨2, 0, -1, 0⟩
  | 1, 14 | 14, 1 | 3, 15 | 15, 3 =>
    ⟨3, 0, -2, 0⟩
  | 2, 14 | 14, 2 | 3, 12 | 12, 3 =>
    ⟨5, 0, -3, 0⟩
  | 3, 11 | 11, 3 =>
    ⟨6, 0, -4, 0⟩
  | _, _ => 0

/-- The weights of the smaller graph in the gauge: the odd ones take the square of the modulus. -/
def smallGauge (b : Fin 8) : CellRing :=
  (if smallEven b = true then 1 else ⟨2, 0, 2, 0⟩) * smallWeight b

/-- The gauge weights are positive. -/
theorem smallGauge_pos : ∀ b, IsPos (smallGauge b) := by
  decide

/-- The vertical sums of the weights: those out of an upper vertex carry the square of the
modulus when it is odd, those into a lower vertex when it is odd. -/
theorem sum_vertical_weight :
    (∀ a : Fin 10, ∑ e, (if upper e = a then smallWeight (lower e) else 0) =
      (if bigEven a = true then 1 else ⟨2, 0, 2, 0⟩) * bigWeight a) ∧
    ∀ b : Fin 8, ∑ e, (if lower e = b then bigWeight (upper e) else 0) =
      (if smallEven b = true then 1 else ⟨2, 0, 2, 0⟩) * smallWeight b := by
  decide +kernel

/-- An edge joins vertices of opposite colours. -/
theorem colour_upper_lower : ∀ e, smallEven (lower e) = !bigEven (upper e) := by
  decide

/-- Adjacent vertices of the larger graph have opposite colours. -/
theorem colour_bigAdj : ∀ a b, bigAdjTable a b = true → bigEven b = !bigEven a := by
  decide

/-- The scaled data of the connection. -/
noncomputable def data : Connection.ScaledData value bigGraph smallGraph where
  E := Fin 18
  s := upper
  t := lower
  start_iff := by decide
  S := cellTable
  Δ := scaleTable
  νK := bigWeight
  νL := smallGauge
  k := 2
  Δ_pos e := value_pos (by revert e; decide)
  νK_pos a := value_pos (by revert a; decide)
  νL_pos b := value_pos (smallGauge_pos b)
  k_pos := value_pos (by decide)
  symm := by decide +kernel
  supp := by decide +kernel
  hν e e' h _ := by
    change value (smallGauge (lower e')) * value (bigWeight (upper e)) *
        ((colourFactor (bigEven (upper e')) * value (bigWeight (upper e'))) *
          (colourFactor (smallEven (lower e)) * value (smallWeight (lower e)))) =
      colourFactor (bigEven (upper e)) * value (bigWeight (upper e)) *
          (colourFactor (smallEven (lower e')) * value (smallWeight (lower e'))) *
        (value (smallGauge (lower e)) * value (bigWeight (upper e')))
    rw [smallGauge, smallGauge, map_mul, map_mul, colour_upper_lower, colour_upper_lower,
      colour_bigAdj _ _ h]
    cases bigEven (upper e) <;> simp [colourFactor, modulus_sq.symm] <;> ring
  left := by decide +kernel
  right := by decide +kernel
  dim := modulus
  dim_pos := modulus_pos
  sum_μ_t a := by
    have h : ∀ e, (if upper e = a then colourFactor (smallEven (lower e)) *
        value (smallWeight (lower e)) else 0) =
        colourFactor (!bigEven a) * value (if upper e = a then smallWeight (lower e) else 0) :=
      fun e => by
        split_ifs with he
        · rw [colour_upper_lower, he]
        · rw [map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun e _ => h e).trans ?_
    rw [← Finset.mul_sum, ← map_sum, sum_vertical_weight.1, map_mul, ← mul_assoc,
      ← colourFactor_not, mul_assoc]
  sum_μ_s b := by
    have h : ∀ e, (if lower e = b then colourFactor (bigEven (upper e)) *
        value (bigWeight (upper e)) else 0) =
        colourFactor (!smallEven b) * value (if lower e = b then bigWeight (upper e) else 0) :=
      fun e => by
        split_ifs with he
        · rw [← he, colour_upper_lower, Bool.not_not]
        · rw [map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun e _ => h e).trans ?_
    rw [← Finset.mul_sum, ← map_sum, sum_vertical_weight.2, map_mul, ← mul_assoc,
      ← colourFactor_not, mul_assoc]
  β_eq := rfl

/-- The connection on the 2D2 pair. -/
noncomputable abbrev conn : Connection bigGraph smallGraph :=
  data.toConnection

/-- The square of the dimension of the connection is `3 + √5`. -/
theorem dim_conn_mul_self : conn.dim * conn.dim = 3 + Real.sqrt 5 :=
  modulus_sq_eq

end FarTopology.Subfactor.TwoDTwo
