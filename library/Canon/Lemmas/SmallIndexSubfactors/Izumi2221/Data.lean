/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.ComplexScaled
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Graphs

/-!
# The biunitary connection on the two `2221` graphs

The connection has the same graph horizontally above and below, with opposite initial vertices,
and fourteen vertical edges. Its cells between the four edges at the middle vertex form, for
`D = θ + 1`, `ζ = 1 + ω` and `ū = 1 - u`, the circulant with entries `1, ζ̄ u, ζ̄ ū` (divided by
`D`), bordered by `1 / √D`, with corner `-(1 + ζ) / D`; all other cells are real. In the scaled
gauge of `SmallIndexSubfactors.ComplexScaledData` the entries lie in `ℤ[θ][ω][u]`, and
biunitarity is checked by evaluation.

## Main definitions

* `SmallIndexSubfactors.Izumi2221.data`, `conn`: the data and the connection, of dimension `β`.
* `SmallIndexSubfactors.Izumi2221.rotEquiv`, `rot`: the rotation of the three long arms and its
  connection.
-/

open Subfactor
open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

namespace Izumi2221

/-- The upper ends of the vertical edges. -/
def sourceTable (e : Fin 14) : Fin 8 :=
  ![0, 2, 2, 2, 2, 4, 6, 1, 3, 5, 7, 1, 3, 5] e

/-- The lower ends of the vertical edges. -/
def targetTable (e : Fin 14) : Fin 8 :=
  ![1, 1, 3, 5, 7, 5, 3, 2, 2, 2, 2, 0, 6, 4] e

/-- `D`. -/
def dVal : CellRing :=
  ofIndex ⟨1, 1⟩

/-- `D ^ 2`. -/
def d2Val : CellRing :=
  ofIndex ⟨6, 3⟩

/-- `ζ̄ u D`, with `ζ̄ = -ω`. -/
def cVal : CellRing :=
  ⟨0, ⟨0, ⟨-1, -1⟩⟩⟩

/-- `ζ̄ ū D`, with `ū = 1 - u`. -/
def cVal' : CellRing :=
  ⟨⟨0, ⟨-1, -1⟩⟩, ⟨0, ⟨1, 1⟩⟩⟩

/-- `-(1 + ζ) = -2 - ω`. -/
def eVal : CellRing :=
  ⟨⟨⟨-2, 0⟩, ⟨-1, 0⟩⟩, 0⟩

/-- The cells without their scales. -/
def cellTable (e e' : Fin 14) : CellRing :=
  match e.1, e'.1 with
  | 0, 7 => d2Val
  | 0, 11 => -d2Val
  | 1, 7 => dVal
  | 1, 8 => cVal
  | 1, 9 => cVal'
  | 1, 10 => dVal
  | 1, 11 => d2Val
  | 2, 7 => cVal
  | 2, 8 => cVal'
  | 2, 9 => dVal
  | 2, 10 => dVal
  | 2, 13 => d2Val
  | 3, 7 => cVal'
  | 3, 8 => dVal
  | 3, 9 => cVal
  | 3, 10 => dVal
  | 3, 12 => d2Val
  | 4, 7 => dVal
  | 4, 8 => dVal
  | 4, 9 => dVal
  | 4, 10 => eVal
  | 5, 8 => d2Val
  | 5, 12 => -d2Val
  | 6, 9 => d2Val
  | 6, 13 => -d2Val
  | 7, 0 => d2Val
  | 7, 1 => dVal
  | 7, 2 => cellConj cVal
  | 7, 3 => cellConj cVal'
  | 7, 4 => dVal
  | 8, 1 => cellConj cVal
  | 8, 2 => cellConj cVal'
  | 8, 3 => dVal
  | 8, 4 => dVal
  | 8, 5 => d2Val
  | 9, 1 => cellConj cVal'
  | 9, 2 => dVal
  | 9, 3 => cellConj cVal
  | 9, 4 => dVal
  | 9, 6 => d2Val
  | 10, 1 => dVal
  | 10, 2 => dVal
  | 10, 3 => dVal
  | 10, 4 => cellConj eVal
  | 11, 0 => -d2Val
  | 11, 1 => d2Val
  | 12, 3 => d2Val
  | 12, 5 => -d2Val
  | 13, 2 => d2Val
  | 13, 6 => -d2Val
  | _, _ => 0

/-- The scales of the vertical edges. -/
def scaleTable (e : Fin 14) : IndexRing :=
  ![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩,
    ⟨1, 0⟩, ⟨1, 0⟩] e

/-- The weights of the upper graph in the gauge. -/
def gaugeTable (a : Fin 8) : IndexRing :=
  if evenTable a = true then ⟨2, 1⟩ * weightTable a else weightTable a

/-- The scaled data of the connection. -/
noncomputable def data : ComplexScaledData toComplex graph dualGraph where
  E := Fin 14
  s := sourceTable
  t := targetTable
  start_iff := by decide
  S := cellTable
  Δ e := ofIndex (scaleTable e)
  νK a := ofIndex (gaugeTable a)
  νL b := ofIndex (weightTable b)
  k := ofIndex (⟨6, 3⟩ * ⟨2, 1⟩)
  Δ_pos e := toComplex_pos (by
    revert e
    decide)
  νK_pos a := toComplex_pos (by
    revert a
    decide)
  νL_pos b := toComplex_pos (by
    revert b
    decide)
  k_pos := toComplex_pos (by decide)
  herm e e' := by
    rw [conj_toComplex]
    exact congrArg toComplex ((by decide +kernel :
      ∀ e e' : Fin 14, cellConj (cellTable e e') = cellTable e' e) e e')
  supp := by decide +kernel
  hν e e' h h' := by
    have hst := (by decide : ∀ e : Fin 14,
      evenTable (targetTable e) = !evenTable (sourceTable e))
    have hadj := (by decide : ∀ a b : Fin 8, adjTable a b = true →
      evenTable b = !evenTable a)
    simp only [toComplex_ofIndex, Complex.ofReal_re, gaugeTable, weight]
    rw [hst e, hst e', hadj _ _ h]
    have hβ := β_pos.ne'
    cases evenTable (sourceTable e) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, map_mul,
        ← β_mul_self] <;>
      field_simp
  left := by decide +kernel
  right := by decide +kernel
  dim := β
  dim_pos := β_pos
  sum_μ_t a :=
    sum_weight_eq_β_mul (fun e => sourceTable e = a) targetTable a
      (by revert a; decide) (by revert a; decide)
  sum_μ_s b :=
    sum_weight_eq_β_mul (fun e => targetTable e = b) sourceTable b
      (by revert b; decide) (by revert b; decide)
  β_eq := rfl

/-- The connection on the two `2221` graphs. -/
noncomputable def conn : Connection graph dualGraph :=
  data.toConnection

/-- The square of the dimension of the connection. -/
theorem dim_conn_mul_self : conn.dim * conn.dim = (5 + Real.sqrt 21) / 2 :=
  β_mul_self.trans toReal_index

/-- The rotation of the three long arms. -/
def rotEquiv : graph.V ≃ graph.V where
  toFun := (![4, 3, 2, 5, 6, 1, 0, 7] : Fin 8 → Fin 8)
  invFun := (![6, 5, 2, 1, 0, 3, 4, 7] : Fin 8 → Fin 8)
  left_inv := by decide
  right_inv := by decide

/-- The rotation preserves adjacency. -/
theorem adj_rotEquiv : ∀ a b, graph.adj (rotEquiv a) (rotEquiv b) ↔ graph.adj a b := by
  decide

/-- The rotation preserves the initial vertices. -/
theorem start_rotEquiv : ∀ a, graph.start (rotEquiv a) ↔ graph.start a := by
  decide

/-- The rotation preserves the parity and the table of weights. -/
theorem table_rotEquiv : ∀ a : Fin 8,
    evenTable (rotEquiv a) = evenTable a ∧ weightTable (rotEquiv a) = weightTable a := by
  decide

/-- The rotation preserves the weights. -/
theorem μ_rotEquiv (a : graph.V) : graph.μ (rotEquiv a) = graph.μ a := by
  change weight _ = weight _
  rw [weight, weight, (table_rotEquiv a).1, (table_rotEquiv a).2]

/-- The connection of the rotation. -/
noncomputable def rot : Connection graph graph :=
  Connection.ofAut rotEquiv adj_rotEquiv start_rotEquiv μ_rotEquiv

end Izumi2221

end SmallIndexSubfactors
