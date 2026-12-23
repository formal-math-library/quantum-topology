/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Data

/-!
# The table of a field of the `2221` connection

For the connection `α` on the two `2221` graphs and the rotation `σ` of the long arms, a table of
elements of `ℤ[θ][ω][u]` on the pairs of parallel paths of `σ (α ᾱ)` and `α ᾱ`, with the
intertwining equations that make it a flat field in the scaled gauge.

## Main definitions

* `SmallIndexSubfactors.Izumi2221.field`: the field.
* `SmallIndexSubfactors.Izumi2221.Intertwines`: one intertwining equation, with the sums over
  the parallel paths only.
* `SmallIndexSubfactors.Izumi2221.IntertwinesOnLists`: the same in the form that is evaluated.
-/

open Subfactor
open scoped ComplexOrder

namespace SmallIndexSubfactors

namespace Izumi2221

/-- The weights of the upper graph in the gauge, as real numbers. -/
noncomputable abbrev gaugeWeight : graph.V → ℝ :=
  fun a => (toComplex (data.νK a)).re

/-- The gauge weights are positive. -/
theorem gaugeWeight_pos (a : graph.V) : 0 < gaugeWeight a :=
  re_pos_of_pos toComplex (data.νK_pos a)

/-- The gauge weights of the lower graph are positive. -/
theorem dualGaugeWeight_pos (b : dualGraph.V) : 0 < (toComplex (data.νL b)).re :=
  re_pos_of_pos toComplex (data.νL_pos b)

/-- The scaled presentation of `α ᾱ`. -/
noncomputable def algebraScaling :
    ComplexScaling toComplex gaugeWeight gaugeWeight (conn.comp conn.dual) :=
  data.scaling.comp gaugeWeight_pos dualGaugeWeight_pos data.dualScaling

/-- The scaled presentation of `σ (α ᾱ)`. -/
noncomputable def rotAlgebraScaling :
    ComplexScaling toComplex gaugeWeight gaugeWeight (rot.comp (conn.comp conn.dual)) :=
  (ComplexScaling.ofAut rotEquiv adj_rotEquiv start_rotEquiv μ_rotEquiv
    (fun a => congrArg (fun x => (toComplex (ofIndex x)).re)
      (show gaugeTable (rotEquiv a) = gaugeTable a by
        rw [gaugeTable, gaugeTable, (table_rotEquiv a).1, (table_rotEquiv a).2]))
    gaugeWeight_pos).comp gaugeWeight_pos gaugeWeight_pos algebraScaling

/-- The entry of the field at a pair of parallel paths, given by the edges of `α ᾱ` in each. -/
def fieldEntry (f₁ f₂ e₁ e₂ : Fin 14) : CellRing :=
  match f₁.1, f₂.1, e₁.1, e₂.1 with
  | 0, 1, 5, 3 => ⟨⟨⟨2, -1⟩, ⟨2, -1⟩⟩, ⟨⟨-2, 1⟩, ⟨-2, 1⟩⟩⟩
  | 1, 0, 1, 0 => ⟨⟨⟨-2, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, -1⟩, ⟨0, 0⟩⟩⟩
  | 1, 1, 1, 1 => ⟨⟨⟨-3, 1⟩, ⟨0, 0⟩⟩, ⟨⟨3, -1⟩, ⟨0, 0⟩⟩⟩
  | 1, 1, 2, 2 => ⟨⟨⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨3, -1⟩⟩⟩
  | 1, 1, 3, 3 => ⟨⟨⟨3, -1⟩, ⟨3, -1⟩⟩, ⟨⟨-3, 1⟩, ⟨-3, 1⟩⟩⟩
  | 1, 1, 4, 4 => ⟨⟨⟨0, 0⟩, ⟨1, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 2, 2, 1, 1 => ⟨⟨⟨0, 0⟩, ⟨-3, 1⟩⟩, ⟨⟨0, 0⟩, ⟨3, -1⟩⟩⟩
  | 2, 2, 2, 2 => ⟨⟨⟨3, -1⟩, ⟨3, -1⟩⟩, ⟨⟨-3, 1⟩, ⟨-3, 1⟩⟩⟩
  | 2, 2, 3, 3 => ⟨⟨⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨3, -1⟩, ⟨0, 0⟩⟩⟩
  | 2, 2, 4, 4 => ⟨⟨⟨1, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 2, 6, 2, 6 => ⟨⟨⟨2, -1⟩, ⟨2, -1⟩⟩, ⟨⟨-2, 1⟩, ⟨-2, 1⟩⟩⟩
  | 3, 3, 1, 1 => ⟨⟨⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨-3, 1⟩, ⟨-3, 1⟩⟩⟩
  | 3, 3, 2, 2 => ⟨⟨⟨-3, 1⟩, ⟨0, 0⟩⟩, ⟨⟨3, -1⟩, ⟨0, 0⟩⟩⟩
  | 3, 3, 3, 3 => ⟨⟨⟨0, 0⟩, ⟨-3, 1⟩⟩, ⟨⟨0, 0⟩, ⟨3, -1⟩⟩⟩
  | 3, 3, 4, 4 => ⟨⟨⟨-1, -1⟩, ⟨-1, -1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 3, 5, 3, 5 => ⟨⟨⟨0, 0⟩, ⟨-2, 1⟩⟩, ⟨⟨0, 0⟩, ⟨2, -1⟩⟩⟩
  | 4, 4, 1, 1 => ⟨⟨⟨-3, 1⟩, ⟨-3, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 4, 4, 2, 2 => ⟨⟨⟨0, 0⟩, ⟨3, -1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 4, 4, 3, 3 => ⟨⟨⟨3, -1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 5, 3, 6, 2 => ⟨⟨⟨-2, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, -1⟩, ⟨0, 0⟩⟩⟩
  | 6, 2, 0, 1 => ⟨⟨⟨0, 0⟩, ⟨-2, 1⟩⟩, ⟨⟨0, 0⟩, ⟨2, -1⟩⟩⟩
  | 7, 7, 8, 7 => ⟨⟨⟨0, 0⟩, ⟨2, -1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 7, 8, 8, 8 => ⟨⟨⟨2, -1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 7, 8, 12, 12 => ⟨⟨⟨-2, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 7, 9, 8, 9 => ⟨⟨⟨7, -2⟩, ⟨7, -2⟩⟩, ⟨⟨-9, 3⟩, ⟨-9, 3⟩⟩⟩
  | 7, 10, 8, 10 => ⟨⟨⟨2, -1⟩, ⟨2, -1⟩⟩, ⟨⟨-2, 1⟩, ⟨-2, 1⟩⟩⟩
  | 8, 7, 9, 7 => ⟨⟨⟨-7, 2⟩, ⟨0, 0⟩⟩, ⟨⟨9, -3⟩, ⟨0, 0⟩⟩⟩
  | 8, 8, 9, 8 => ⟨⟨⟨-2, 1⟩, ⟨-2, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 8, 9, 9, 9 => ⟨⟨⟨0, 0⟩, ⟨2, -1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 8, 9, 13, 13 => ⟨⟨⟨0, 0⟩, ⟨-2, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 8, 10, 9, 10 => ⟨⟨⟨-2, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, -1⟩, ⟨0, 0⟩⟩⟩
  | 9, 7, 7, 7 => ⟨⟨⟨-2, 1⟩, ⟨-2, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 9, 7, 11, 11 => ⟨⟨⟨2, -1⟩, ⟨2, -1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 9, 8, 7, 8 => ⟨⟨⟨0, 0⟩, ⟨-7, 2⟩⟩, ⟨⟨0, 0⟩, ⟨9, -3⟩⟩⟩
  | 9, 9, 7, 9 => ⟨⟨⟨2, -1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 9, 10, 7, 10 => ⟨⟨⟨0, 0⟩, ⟨-2, 1⟩⟩, ⟨⟨0, 0⟩, ⟨2, -1⟩⟩⟩
  | 10, 7, 10, 7 => ⟨⟨⟨-2, 1⟩, ⟨0, 0⟩⟩, ⟨⟨2, -1⟩, ⟨0, 0⟩⟩⟩
  | 10, 8, 10, 8 => ⟨⟨⟨0, 0⟩, ⟨-2, 1⟩⟩, ⟨⟨0, 0⟩, ⟨2, -1⟩⟩⟩
  | 10, 9, 10, 9 => ⟨⟨⟨2, -1⟩, ⟨2, -1⟩⟩, ⟨⟨-2, 1⟩, ⟨-2, 1⟩⟩⟩
  | 11, 11, 8, 7 => ⟨⟨⟨0, 0⟩, ⟨3, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 12, 12, 9, 8 => ⟨⟨⟨-3, 0⟩, ⟨-3, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | 13, 13, 7, 9 => ⟨⟨⟨3, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
  | _, _, _, _ => 0

/-- The field in the scaled gauge. -/
noncomputable def field (f : (conn.comp conn.dual).E) (e : (rot.comp (conn.comp conn.dual)).E) :
    CellRing :=
  fieldEntry f.1.1 f.1.2 e.1.2.1.1 e.1.2.1.2

/-- The field is supported on the pairs of parallel paths. -/
theorem field_supp : ∀ f e, ¬ ((conn.comp conn.dual).s f = (rot.comp (conn.comp conn.dual)).s e ∧
    (conn.comp conn.dual).t f = (rot.comp (conn.comp conn.dual)).t e) → field f e = 0 := by
  decide +kernel

/-- The thirty-two paths of length two of `α ᾱ`, as pairs of edges. -/
def pathTable (i : Fin 32) : Fin 14 × Fin 14 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 6), (3, 3), (3, 5), (4, 4), (5, 3), (5, 5), (6, 2),
    (6, 6), (7, 7), (7, 8), (7, 9), (7, 10), (8, 7), (8, 8), (8, 9), (8, 10), (9, 7), (9, 8),
    (9, 9), (9, 10), (10, 7), (10, 8), (10, 9), (10, 10), (11, 11), (12, 12), (13, 13)] i

/-- The edge of `α ᾱ` of a path. -/
noncomputable def algebraEdge (i : Fin 32) : (conn.comp conn.dual).E :=
  ⟨pathTable i, (by decide : ∀ i, targetTable (pathTable i).1 = targetTable (pathTable i).2) i⟩

/-- The edge of `σ (α ᾱ)` that continues with a path of `α ᾱ`. -/
noncomputable def rotAlgebraEdge (i : Fin 32) : (rot.comp (conn.comp conn.dual)).E :=
  ⟨(rotEquiv.symm (sourceTable (pathTable i).1), algebraEdge i), rotEquiv.apply_symm_apply _⟩

/-- The paths are all the edges of `α ᾱ`, once each. -/
theorem bijective_algebraEdge : Function.Bijective algebraEdge := by
  refine ⟨fun i j h => ?_, ?_⟩
  · exact (by decide +kernel : ∀ i j, pathTable i = pathTable j → i = j) i j
      (congrArg Subtype.val h)
  · decide +kernel

/-- The paths are all the edges of `σ (α ᾱ)`, once each. -/
theorem bijective_rotAlgebraEdge : Function.Bijective rotAlgebraEdge := by
  refine ⟨fun i j h => bijective_algebraEdge.1 (congrArg (fun e => e.1.2) h), fun e => ?_⟩
  obtain ⟨i, hi⟩ := bijective_algebraEdge.2 e.1.2
  refine ⟨i, Subtype.ext (Prod.ext ?_ hi)⟩
  refine (Equiv.symm_apply_eq rotEquiv).2 (Eq.symm (e.2.trans ?_))
  rw [← hi]
  rfl

/-- Two paths are parallel as a path of `α ᾱ` and a path of `σ (α ᾱ)`. -/
def IsParallel (i k : Fin 32) : Prop :=
  sourceTable (pathTable i).1 = rotEquiv.symm (sourceTable (pathTable k).1) ∧
    sourceTable (pathTable i).2 = sourceTable (pathTable k).2

/-- Parallelism of paths is decidable. -/
instance (i k : Fin 32) : Decidable (IsParallel i k) := by
  unfold IsParallel
  infer_instance

/-- The field vanishes at paths that are not parallel. -/
theorem field_eq_zero_of_not_isParallel : ∀ i k, ¬ IsParallel i k →
    field (algebraEdge i) (rotAlgebraEdge k) = 0 := by
  decide +kernel

/-- One entry of the field is non-zero. -/
theorem exists_field_ne_zero : ∃ f e, toComplex (field f e) ≠ 0 := by
  have h : ∃ i k, field (algebraEdge i) (rotAlgebraEdge k) = ofIndex ⟨3, 0⟩ := by
    decide +kernel
  obtain ⟨i, k, h⟩ := h
  refine ⟨algebraEdge i, rotAlgebraEdge k, fun h0 => ?_⟩
  exact (toComplex_pos (x := ⟨3, 0⟩) (by decide)).ne' ((congrArg toComplex h).symm.trans h0)

/-- The intertwining equation of the field at two paths, with the sums over the parallel paths
only. -/
def Intertwines (i j : Fin 32) : Prop :=
  algebraScaling.κ * ((∑ k ∈ Finset.univ.filter (IsParallel i),
      field (algebraEdge i) (rotAlgebraEdge k) *
        rotAlgebraScaling.S (rotAlgebraEdge k) (rotAlgebraEdge j)) *
      rotAlgebraScaling.D (rotAlgebraEdge j)) =
    rotAlgebraScaling.κ * ∑ l ∈ Finset.univ.filter (fun l => IsParallel l j),
      algebraScaling.S (algebraEdge i) (algebraEdge l) * algebraScaling.D (algebraEdge l) *
        field (algebraEdge l) (rotAlgebraEdge j)

/-- The second paths parallel to a path, as a list. -/
def leftPartners (i : Fin 32) : List (Fin 32) :=
  match i.1 with
  | 1 => [9]
  | 2 => [2]
  | 5 => [5]
  | 7 => [7]
  | 9 => [11]
  | 11 => [1]
  | 13 => [17]
  | 14 => [18, 30]
  | 15 => [19]
  | 16 => [20]
  | 17 => [21]
  | 18 => [22]
  | 19 => [23, 31]
  | 20 => [24]
  | 21 => [13, 29]
  | 22 => [14]
  | 23 => [15]
  | 24 => [16]
  | 25 => [25]
  | 26 => [26]
  | 27 => [27]
  | 28 => [28]
  | 29 => [17]
  | 30 => [22]
  | 31 => [15]
  | 3 | 4 | 6 | 8 => [3, 4, 6, 8]
  | _ => []

/-- The first paths parallel to a path, as a list. -/
def rightPartners (i : Fin 32) : List (Fin 32) :=
  match i.1 with
  | 1 => [11]
  | 2 => [2]
  | 5 => [5]
  | 7 => [7]
  | 9 => [1]
  | 11 => [9]
  | 13 => [21]
  | 14 => [22]
  | 15 => [23, 31]
  | 16 => [24]
  | 17 => [13, 29]
  | 18 => [14]
  | 19 => [15]
  | 20 => [16]
  | 21 => [17]
  | 22 => [18, 30]
  | 23 => [19]
  | 24 => [20]
  | 25 => [25]
  | 26 => [26]
  | 27 => [27]
  | 28 => [28]
  | 29 => [21]
  | 30 => [14]
  | 31 => [19]
  | 3 | 4 | 6 | 8 => [3, 4, 6, 8]
  | _ => []

/-- The lists have the parallel paths, once each. -/
theorem filter_isParallel : ∀ i,
    (Finset.univ.filter (IsParallel i) = (leftPartners i).toFinset ∧ (leftPartners i).Nodup) ∧
      (Finset.univ.filter fun l => IsParallel l i) = (rightPartners i).toFinset ∧
        (rightPartners i).Nodup := by
  decide +kernel

/-- An entry of `α ᾱ`, multiplied by `cellMul`. -/
noncomputable def algebraCell (p q : (conn.comp conn.dual).E) : CellRing :=
  cellMul (data.scaling.S p.1.1 q.1.1) (data.dualScaling.S p.1.2 q.1.2)

/-- An entry of `σ (α ᾱ)`, multiplied by `cellMul`. -/
noncomputable def rotCell (p q : (rot.comp (conn.comp conn.dual)).E) : CellRing :=
  if graph.adj p.1.1 q.1.1 then algebraCell p.1.2 q.1.2 else 0

/-- `algebraCell` is the entry of the scaling. -/
theorem algebraCell_eq (p q : (conn.comp conn.dual).E) : algebraCell p q = algebraScaling.S p q :=
  cellMul_eq _ _

/-- `rotCell` is the entry of the scaling. -/
theorem rotCell_eq (p q : (rot.comp (conn.comp conn.dual)).E) :
    rotCell p q = rotAlgebraScaling.S p q := by
  change _ = (if graph.adj p.1.1 q.1.1 then (1 : CellRing) else 0) * algebraScaling.S p.1.2 q.1.2
  rw [rotCell, algebraCell_eq]
  split_ifs <;> simp

/-- The intertwining equation with `cellMul` and the lists of parallel paths: the same equation
in a form that is quicker to evaluate. -/
def IntertwinesOnLists (i j : Fin 32) : Prop :=
  cellMul algebraScaling.κ (cellMul ((leftPartners i).map fun k =>
      cellMul (field (algebraEdge i) (rotAlgebraEdge k))
        (rotCell (rotAlgebraEdge k) (rotAlgebraEdge j))).sum
      (rotAlgebraScaling.D (rotAlgebraEdge j))) =
    cellMul rotAlgebraScaling.κ ((rightPartners j).map fun l =>
      cellMul (cellMul (algebraCell (algebraEdge i) (algebraEdge l))
        (algebraScaling.D (algebraEdge l))) (field (algebraEdge l) (rotAlgebraEdge j))).sum

/-- The evaluated form of an intertwining equation is decidable. -/
noncomputable instance (i j : Fin 32) : Decidable (IntertwinesOnLists i j) := by
  unfold IntertwinesOnLists
  infer_instance

/-- The evaluated form gives the intertwining equation. -/
theorem intertwines_of_onLists {i j : Fin 32} (h : IntertwinesOnLists i j) : Intertwines i j := by
  rw [Intertwines, (filter_isParallel i).1.1, (filter_isParallel j).2.1,
    List.sum_toFinset _ (filter_isParallel i).1.2, List.sum_toFinset _ (filter_isParallel j).2.2]
  simp only [IntertwinesOnLists, cellMul_eq, algebraCell_eq, rotCell_eq] at h
  with_reducible exact h

end Izumi2221

end SmallIndexSubfactors
