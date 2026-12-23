/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.SuThree.FieldTable

/-!
# A flat field of the `su(3)₄` connection

For the connection `α` of the `su(3)₄` graph there is a non-zero flat field from `α (α ᾱ)` to
`α ᾱ`. In the scaled gauge it is a table of elements of `ℤ[c][w][ζ]`, and its intertwining
equations are checked by evaluation.

## Main statements

* `SmallIndexSubfactors.SuThree.exists_mem_flat_ne_zero`: the non-zero flat field.
-/

open Subfactor
open scoped ComplexOrder

namespace SmallIndexSubfactors

namespace SuThree

/-- The intertwining equations at the paths numbered from `22` on, checked in one tactic block so
that only one kernel check runs at a time. -/
theorem intertwines_upper (i : Fin 44) (hi : 22 ≤ i.1) (j : Fin 98) : Intertwines i j := by
  have third : ∀ i : Fin 44, 22 ≤ i.1 → i.1 < 33 → ∀ j, Intertwines i j := by decide +kernel
  have fourth : ∀ i : Fin 44, 33 ≤ i.1 → ∀ j, Intertwines i j := by decide +kernel
  exact (lt_or_ge i.1 33).elim (third i hi · j) (fourth i · j)

/-- The intertwining equations. -/
theorem intertwines (i : Fin 44) (j : Fin 98) : Intertwines i j :=
  (lt_or_ge i.1 22).elim (intertwines_lower i · j) (intertwines_upper i · j)

/-- The cells of `α (α ᾱ)` at the edges of paths. -/
theorem connAlgebraScaling_S (k j : Fin 98) :
    connAlgebraScaling.S (connAlgebraEdge k) (connAlgebraEdge j) = (longPathCell k j).val := by
  rw [longPathCell, pathCell, Monomial.val_mul, Monomial.val_mul]
  simp only [connAlgebraScaling, algebraScaling, ComplexScaling.comp, ComplexScaledData.scaling,
    ComplexScaledData.dualScaling, data, cellTable, connAlgebraEdge, algebraEdge]

/-- The cells of `α ᾱ` at the edges of paths. -/
theorem algebraScaling_S (i l : Fin 44) :
    algebraScaling.S (algebraEdge i) (algebraEdge l) = (pathCell i l).val := by
  rw [pathCell, Monomial.val_mul]
  simp only [algebraScaling, ComplexScaling.comp, ComplexScaledData.scaling,
    ComplexScaledData.dualScaling, data, cellTable, algebraEdge]

/-- The squared scales of `α (α ᾱ)` at the edges of paths. -/
theorem connAlgebraScaling_D (j : Fin 98) :
    connAlgebraScaling.D (connAlgebraEdge j) = ofReal (longPathScale j) := by
  simp only [longPathScale, pathScale, ofReal_mul]
  simp only [connAlgebraScaling, algebraScaling, ComplexScaling.comp, ComplexScaledData.scaling,
    ComplexScaledData.dualScaling, data, gaugeTable, connAlgebraEdge, algebraEdge]

/-- The squared scales of `α ᾱ` at the edges of paths. -/
theorem algebraScaling_D (l : Fin 44) :
    algebraScaling.D (algebraEdge l) = ofReal (pathScale l) := by
  simp only [pathScale, ofReal_mul]
  simp only [algebraScaling, ComplexScaling.comp, ComplexScaledData.scaling,
    ComplexScaledData.dualScaling, data, gaugeTable, algebraEdge]

/-- **The flat field.** A non-zero flat field from `α (α ᾱ)` to `α ᾱ`. -/
theorem exists_mem_flat_ne_zero :
    ∃ c, c ∈ Connection.Flat (conn.comp (conn.comp conn.dual)) (conn.comp conn.dual) ∧ c ≠ 0 := by
  obtain ⟨f₀, e₀, h₀⟩ := exists_field_ne_zero
  obtain ⟨hr, hc, -, hs⟩ := support_spec
  refine exists_mem_flat_ne_zero_of_complexScaling toComplex
    (γ := conn.comp (conn.comp conn.dual)) (γ' := conn.comp conn.dual) connAlgebraScaling
    algebraScaling field field_supp connAlgebraEdge algebraEdge bijective_connAlgebraEdge
    bijective_algebraEdge (fun i k => k ∈ rowSupport i) field_eq_zero_of_notMem
    (fun i j => ?_) f₀ e₀ h₀
  have hrow : Finset.univ.filter (fun k => k ∈ rowSupport i) = (rowSupport i).toFinset :=
    Finset.ext fun k => by simp
  have hcol : Finset.univ.filter (fun l => j ∈ rowSupport l) = (colSupport j).toFinset :=
    Finset.ext fun l => by simp [(hs l j).1]
  have h1 : algebraScaling.κ = 1 := by
    change ofReal 1 * ofReal 1 = 1
    rw [← ofReal_mul, one_mul]
    rfl
  have h2 : connAlgebraScaling.κ = 1 := by
    change ofReal 1 * algebraScaling.κ = 1
    rw [h1, mul_one]
    rfl
  have hl : ∀ k, (((pathEntry i k).mul (longPathCell k j)).scale (longPathScale j)).val =
      field (algebraEdge i) (connAlgebraEdge k) *
        connAlgebraScaling.S (connAlgebraEdge k) (connAlgebraEdge j) *
        connAlgebraScaling.D (connAlgebraEdge j) := fun k => by
    rw [Monomial.val_scale, Monomial.val_mul, field_edge, connAlgebraScaling_S,
      connAlgebraScaling_D, mul_comm]
  have hr' : ∀ l, (((pathCell i l).scale (pathScale l)).mul (pathEntry l j)).val =
      algebraScaling.S (algebraEdge i) (algebraEdge l) * algebraScaling.D (algebraEdge l) *
        field (algebraEdge l) (connAlgebraEdge j) := fun l => by
    rw [Monomial.val_mul, Monomial.val_scale, field_edge, algebraScaling_S, algebraScaling_D]
    ring
  have h := intertwines i j
  unfold Intertwines at h
  simp only [hl, hr'] at h
  rw [List.sum_map_mul_right] at h
  rw [hrow, hcol, List.sum_toFinset _ (hr i), List.sum_toFinset _ (hc j), h1, h2, one_mul,
    one_mul]
  with_reducible exact h

end SuThree

end SmallIndexSubfactors
