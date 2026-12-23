/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.ComplexScaled
import Canon.Lemmas.SmallIndexSubfactors.SuThree.Graph

/-!
# The connection of the `su(3)₄` graph

The vertical edges go from a weight to the image, under the simple current of triality `2`, of
its products with the fundamental representation. The cells are the matrix of the unitary
solution of the Hecke relation in the basis of paths, `q ^ r / [r]` on the diagonal and
`√([r - 1] [r + 1]) / [r]` off it, for `q = exp (π i / 7)` and the axial distance `r`. In the
scaled gauge of `SmallIndexSubfactors.ComplexScaledData` the entries lie in `ℤ[c][w][ζ]`, and
biunitarity is checked by evaluation.

## Main definitions

* `SmallIndexSubfactors.SuThree.data`, `conn`: the data and the connection, of dimension `[3]`.
-/

open Subfactor
open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

namespace SuThree

open SpinOne (IsPos)

/-- The upper ends of the vertical edges. -/
def sourceTable (e : Fin 20) : Fin 10 :=
  ![0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9] e

/-- The lower ends of the vertical edges. -/
def targetTable (e : Fin 20) : Fin 10 :=
  ![3, 1, 4, 3, 0, 1, 2, 4, 2, 1, 6, 8, 7, 8, 5, 7, 6, 9, 7, 5] e

/-- The scales of the vertical edges, `1` or `c`. -/
def scaleTable (e : Fin 20) : SpinOne.CellRing :=
  if e.1 ∈ ([1, 2, 4, 5, 7, 9, 12, 13, 14, 15, 16, 19] : List ℕ) then ⟨0, 1, 0⟩ else 1

/-- The cells without their scales, as monomials in `w` and `ζ`. -/
def cellMonomial (e e' : Fin 20) : Monomial :=
  match e.1, e'.1 with
  | 0, 10 => ⟨⟨-1, -1, 1⟩, false, 1⟩
  | 0, 11 => ⟨⟨-1, -1, 1⟩, false, 6⟩
  | 1, 10 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 1, 12 => ⟨⟨6, 2, -3⟩, false, 0⟩
  | 1, 14 => ⟨⟨-6, -2, 3⟩, false, 1⟩
  | 1, 15 => ⟨⟨-14, -3, 6⟩, false, 5⟩
  | 1, 16 => ⟨⟨8, 1, -3⟩, false, 3⟩
  | 2, 11 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 2, 12 => ⟨⟨3, 2, -2⟩, false, 2⟩
  | 2, 13 => ⟨⟨3, 2, -2⟩, false, 5⟩
  | 2, 15 => ⟨⟨6, 2, -3⟩, false, 0⟩
  | 3, 10 => ⟨⟨2, -1, 0⟩, false, 4⟩
  | 3, 11 => ⟨⟨-3, 0, 1⟩, false, 2⟩
  | 3, 13 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 3, 16 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 4, 14 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 4, 19 => ⟨⟨-3, 0, 1⟩, false, 3⟩
  | 5, 14 => ⟨⟨8, 1, -3⟩, false, 4⟩
  | 5, 15 => ⟨⟨-6, -2, 3⟩, false, 1⟩
  | 5, 16 => ⟨⟨-6, -2, 3⟩, false, 6⟩
  | 5, 19 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 6, 12 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 6, 17 => ⟨⟨-1, -1, 1⟩, false, 6⟩
  | 6, 18 => ⟨⟨-3, 0, 1⟩, false, 2⟩
  | 7, 12 => ⟨⟨3, 2, -2⟩, false, 5⟩
  | 7, 13 => ⟨⟨2, -1, 0⟩, false, 1⟩
  | 7, 18 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 8, 15 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 8, 17 => ⟨⟨-1, -1, 1⟩, false, 1⟩
  | 8, 18 => ⟨⟨2, -1, 0⟩, false, 4⟩
  | 9, 14 => ⟨⟨-6, -2, 3⟩, false, 6⟩
  | 9, 15 => ⟨⟨8, 1, -3⟩, false, 3⟩
  | 9, 16 => ⟨⟨-6, -2, 3⟩, false, 1⟩
  | 9, 18 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 10, 0 => ⟨⟨1, 1, -1⟩, false, 6⟩
  | 10, 1 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 10, 3 => ⟨⟨-2, 1, 0⟩, false, 3⟩
  | 11, 0 => ⟨⟨1, 1, -1⟩, false, 1⟩
  | 11, 2 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 11, 3 => ⟨⟨3, 0, -1⟩, false, 5⟩
  | 12, 1 => ⟨⟨6, 2, -3⟩, false, 0⟩
  | 12, 2 => ⟨⟨-3, -2, 2⟩, false, 5⟩
  | 12, 6 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 12, 7 => ⟨⟨-3, -2, 2⟩, false, 2⟩
  | 13, 2 => ⟨⟨-3, -2, 2⟩, false, 2⟩
  | 13, 3 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 13, 7 => ⟨⟨-2, 1, 0⟩, false, 6⟩
  | 14, 1 => ⟨⟨6, 2, -3⟩, false, 6⟩
  | 14, 4 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 14, 5 => ⟨⟨-8, -1, 3⟩, false, 3⟩
  | 14, 9 => ⟨⟨6, 2, -3⟩, false, 1⟩
  | 15, 1 => ⟨⟨14, 3, -6⟩, false, 2⟩
  | 15, 2 => ⟨⟨6, 2, -3⟩, false, 0⟩
  | 15, 5 => ⟨⟨6, 2, -3⟩, false, 6⟩
  | 15, 8 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 15, 9 => ⟨⟨-8, -1, 3⟩, false, 4⟩
  | 16, 1 => ⟨⟨-8, -1, 3⟩, false, 4⟩
  | 16, 3 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 16, 5 => ⟨⟨6, 2, -3⟩, false, 1⟩
  | 16, 9 => ⟨⟨6, 2, -3⟩, false, 6⟩
  | 17, 6 => ⟨⟨1, 1, -1⟩, false, 1⟩
  | 17, 8 => ⟨⟨1, 1, -1⟩, false, 6⟩
  | 18, 6 => ⟨⟨3, 0, -1⟩, false, 5⟩
  | 18, 7 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | 18, 8 => ⟨⟨-2, 1, 0⟩, false, 3⟩
  | 18, 9 => ⟨⟨-3, -2, 2⟩, true, 0⟩
  | 19, 4 => ⟨⟨3, 0, -1⟩, false, 4⟩
  | 19, 5 => ⟨⟨3, 0, -1⟩, false, 0⟩
  | _, _ => ⟨0, false, 0⟩

/-- The cells without their scales, in the ring of the cells. -/
def cellTable (e e' : Fin 20) : CellRing :=
  (cellMonomial e e').val

/-- The weight of a vertex in the ring of the cells. -/
def gaugeTable (a : Fin 10) : CellRing :=
  ofReal (weightTable a)

/-- The cells are Hermitian. -/
theorem cellConj_cellTable : ∀ e e' : Fin 20, cellConj (cellTable e e') = cellTable e' e := by
  decide +kernel

/-- The weights of the lower ends add up to `[3]` times that of the upper end. -/
theorem sum_weightTable_target : ∀ a : Fin 10,
    ∑ e, (if sourceTable e = a then weightTable (targetTable e) else 0) =
      three * weightTable a := by
  decide +kernel

/-- The weights of the upper ends add up to `[3]` times that of the lower end. -/
theorem sum_weightTable_source : ∀ b : Fin 10,
    ∑ e, (if targetTable e = b then weightTable (sourceTable e) else 0) =
      three * weightTable b := by
  decide +kernel

/-- The rows and the columns of cells at a pair of ends are orthonormal up to the scales. The
checks for the two halves of the graph are made in one tactic block, so that only one of them runs
at a time. -/
theorem cells_unitary :
    (∀ (e₁ e₂ : Fin 20) (d : Fin 10), 
    sourceTable e₁ = sourceTable e₂ → adjTable (targetTable e₁) d = true →
    adjTable (targetTable e₂) d = true →
    (∑ e', if targetTable e' = d then cellTable e₁ e' * cellTable e' e₂ *
        (ofReal (scaleTable e') * gaugeTable (sourceTable e')) else 0) *
      (ofReal (scaleTable e₁) * gaugeTable (targetTable e₁)) =
      if e₁ = e₂ then ofReal 1 * ofReal 1 else 0) ∧
    (∀ (e₁ e₂ : Fin 20) (a : Fin 10), 
    targetTable e₁ = targetTable e₂ → adjTable a (sourceTable e₁) = true →
    adjTable a (sourceTable e₂) = true →
    (∑ e, if sourceTable e = a then cellTable e₁ e * cellTable e e₂ *
        (ofReal (scaleTable e) * gaugeTable (targetTable e)) else 0) *
      (ofReal (scaleTable e₁) * gaugeTable (sourceTable e₁)) =
      if e₁ = e₂ then ofReal 1 * ofReal 1 else 0) := by
  have left₀ : ∀ (e₁ e₂ : Fin 20) (d : Fin 10), (sourceTable e₁).1 < 5 →
    sourceTable e₁ = sourceTable e₂ → adjTable (targetTable e₁) d = true →
    adjTable (targetTable e₂) d = true →
    (∑ e', if targetTable e' = d then cellTable e₁ e' * cellTable e' e₂ *
        (ofReal (scaleTable e') * gaugeTable (sourceTable e')) else 0) *
      (ofReal (scaleTable e₁) * gaugeTable (targetTable e₁)) =
      if e₁ = e₂ then ofReal 1 * ofReal 1 else 0 := by
    decide +kernel
  have left₁ : ∀ (e₁ e₂ : Fin 20) (d : Fin 10), 5 ≤ (sourceTable e₁).1 →
    sourceTable e₁ = sourceTable e₂ → adjTable (targetTable e₁) d = true →
    adjTable (targetTable e₂) d = true →
    (∑ e', if targetTable e' = d then cellTable e₁ e' * cellTable e' e₂ *
        (ofReal (scaleTable e') * gaugeTable (sourceTable e')) else 0) *
      (ofReal (scaleTable e₁) * gaugeTable (targetTable e₁)) =
      if e₁ = e₂ then ofReal 1 * ofReal 1 else 0 := by
    decide +kernel
  have right₀ : ∀ (e₁ e₂ : Fin 20) (a : Fin 10), (targetTable e₁).1 < 5 →
    targetTable e₁ = targetTable e₂ → adjTable a (sourceTable e₁) = true →
    adjTable a (sourceTable e₂) = true →
    (∑ e, if sourceTable e = a then cellTable e₁ e * cellTable e e₂ *
        (ofReal (scaleTable e) * gaugeTable (targetTable e)) else 0) *
      (ofReal (scaleTable e₁) * gaugeTable (sourceTable e₁)) =
      if e₁ = e₂ then ofReal 1 * ofReal 1 else 0 := by
    decide +kernel
  have right₁ : ∀ (e₁ e₂ : Fin 20) (a : Fin 10), 5 ≤ (targetTable e₁).1 →
    targetTable e₁ = targetTable e₂ → adjTable a (sourceTable e₁) = true →
    adjTable a (sourceTable e₂) = true →
    (∑ e, if sourceTable e = a then cellTable e₁ e * cellTable e e₂ *
        (ofReal (scaleTable e) * gaugeTable (targetTable e)) else 0) *
      (ofReal (scaleTable e₁) * gaugeTable (sourceTable e₁)) =
      if e₁ = e₂ then ofReal 1 * ofReal 1 else 0 := by
    decide +kernel
  exact ⟨fun e₁ e₂ d => (lt_or_ge (sourceTable e₁).1 5).elim (left₀ e₁ e₂ d) (left₁ e₁ e₂ d),
    fun e₁ e₂ a => (lt_or_ge (targetTable e₁).1 5).elim (right₀ e₁ e₂ a) (right₁ e₁ e₂ a)⟩

/-- The scales pass the positivity test. -/
theorem isPos_scaleTable : ∀ e, IsPos (scaleTable e) := by
  decide +kernel

/-- The weights pass the positivity test. -/
theorem isPos_weightTable : ∀ a, IsPos (weightTable a) := by
  decide +kernel

/-- The cells are supported on the pairs of edges with adjacent ends. -/
theorem cellTable_supp : ∀ e e' : Fin 20,
    ¬ (adjTable (sourceTable e) (sourceTable e') = true ∧
      adjTable (targetTable e) (targetTable e') = true) → cellTable e e' = 0 := by
  decide +kernel

/-- The scaled data of the connection. -/
noncomputable def data : ComplexScaledData toComplex graph graph where
  E := Fin 20
  s := sourceTable
  t := targetTable
  start_iff := by decide
  S := cellTable
  Δ e := ofReal (scaleTable e)
  νK := gaugeTable
  νL := gaugeTable
  k := ofReal 1
  Δ_pos e := toComplex_pos (isPos_scaleTable e)
  νK_pos a := toComplex_pos (isPos_weightTable a)
  νL_pos b := toComplex_pos (isPos_weightTable b)
  k_pos := toComplex_pos (by decide)
  herm e e' := by
    rw [conj_toComplex]
    exact congrArg toComplex (cellConj_cellTable e e')
  supp := cellTable_supp
  hν e e' _ _ := by
    simp only [gaugeTable, toComplex_ofReal, Complex.ofReal_re]
    simp only [weight]
    ring
  left e₁ e₂ d h h₁ h₂ := by
    have key := cells_unitary.1 e₁ e₂ d h h₁ h₂
    with_reducible exact key
  right e₁ e₂ a h h₁ h₂ := by
    have key := cells_unitary.2 e₁ e₂ a h h₁ h₂
    with_reducible exact key
  dim := β
  dim_pos := β_pos
  sum_μ_t a := sum_weight_eq (fun e => sourceTable e = a) targetTable a
    (sum_weightTable_target a)
  sum_μ_s b := sum_weight_eq (fun e => targetTable e = b) sourceTable b
    (sum_weightTable_source b)
  β_eq := rfl

/-- The connection of the `su(3)₄` graph. -/
noncomputable def conn : Connection graph graph :=
  data.toConnection

end SuThree

end SmallIndexSubfactors
