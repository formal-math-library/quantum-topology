/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.FieldRows.Eight
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.FieldRows.Sixteen
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.FieldRows.TwentyFour
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.FieldRows.Zero

/-!
# A flat field of the `2221` connection

For the connection `α` on the two `2221` graphs and the rotation `σ` of the long arms there is a
non-zero flat field from `σ (α ᾱ)` to `α ᾱ`. In the scaled gauge it is a table of elements of
`ℤ[θ][ω][u]`, and its intertwining equations, each with sums over the few parallel paths, are
checked by evaluation.

## Main statements

* `SmallIndexSubfactors.Izumi2221.exists_mem_flat_ne_zero`: the non-zero flat field.
-/

open Subfactor

namespace SmallIndexSubfactors

namespace Izumi2221

/-- **The flat field.** A non-zero flat field from `σ (α ᾱ)` to `α ᾱ`. -/
theorem exists_mem_flat_ne_zero :
    ∃ c, c ∈ Connection.Flat (rot.comp (conn.comp conn.dual)) (conn.comp conn.dual) ∧ c ≠ 0 := by
  obtain ⟨f₀, e₀, h₀⟩ := exists_field_ne_zero
  refine exists_mem_flat_ne_zero_of_complexScaling toComplex (γ := rot.comp (conn.comp conn.dual))
    (γ' := conn.comp conn.dual) rotAlgebraScaling algebraScaling field field_supp rotAlgebraEdge
    algebraEdge bijective_rotAlgebraEdge bijective_algebraEdge IsParallel
    field_eq_zero_of_not_isParallel ?_ f₀ e₀ h₀
  intro i j
  have h : Intertwines i j := by
    by_cases h0 : i.1 < 4
    · exact intertwines_rows_zero.1 i (by omega) h0 j
    by_cases h1 : i.1 < 8
    · exact intertwines_rows_zero.2 i (by omega) h1 j
    by_cases h2 : i.1 < 12
    · exact intertwines_rows_eight.1 i (by omega) h2 j
    by_cases h3 : i.1 < 16
    · exact intertwines_rows_eight.2 i (by omega) h3 j
    by_cases h4 : i.1 < 20
    · exact intertwines_rows_sixteen.1 i (by omega) h4 j
    by_cases h5 : i.1 < 24
    · exact intertwines_rows_sixteen.2 i (by omega) h5 j
    by_cases h6 : i.1 < 28
    · exact intertwines_rows_twentyFour.1 i (by omega) h6 j
    exact intertwines_rows_twentyFour.2 i (by omega) (by omega) j
  unfold Intertwines at h
  with_reducible exact h

end Izumi2221

end SmallIndexSubfactors
