/-
The cube as a handlebody of genus zero, upright and upside down.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The handlebody of genus zero

The handlebody of genus zero is a box under the square.  Moved up, or turned over and moved down, it
is the standard cube.

## Main results

* `StatementNotions.image_standardHandlebody_zero`, `StatementNotions.image_mirror_standardHandlebody_zero`
-/

open FiniteTypeFoundations Set

namespace StatementNotions

theorem mem_standardHandlebody_zero {q : Space} :
    q ∈ standardHandlebody 0 ↔ |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 ∈ Icc (-2 : ℝ) 0 := by
  refine and_congr_right' (and_congr_right' (or_iff_left ?_))
  rintro ⟨-, i, -⟩
  exact i.elim0

/-- Moved up, the handlebody of genus zero is the cube. -/
theorem image_standardHandlebody_zero :
    (fun q => q + vertical) '' standardHandlebody 0 = standardCube := by
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h0, h1, h2⟩ := mem_standardHandlebody_zero.1 hq
    refine ⟨by simpa [vertical] using h0, by simpa [vertical] using h1, abs_le.2 ?_⟩
    simp only [vertical, PiLp.add_apply]
    constructor <;> simp <;> linarith [h2.1, h2.2]
  · rintro ⟨h0, h1, h2⟩
    have h2 := abs_le.1 h2
    refine ⟨q - vertical, mem_standardHandlebody_zero.2 ⟨by simpa [vertical] using h0,
      by simpa [vertical] using h1, ?_⟩, sub_add_cancel _ _⟩
    simp only [vertical, PiLp.sub_apply]
    constructor <;> simp <;> linarith [h2.1, h2.2]

/-- Turned over and moved down, the handlebody of genus zero is the cube. -/
theorem image_mirror_standardHandlebody_zero :
    (fun q : Space => (!₂[q 0, q 1, -q 2] : Space) - vertical) '' standardHandlebody 0 =
      standardCube := by
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h0, h1, h2⟩ := mem_standardHandlebody_zero.1 hq
    refine ⟨by simpa [vertical] using h0, by simpa [vertical] using h1, abs_le.2 ?_⟩
    simp only [vertical, PiLp.sub_apply]
    constructor <;> simp <;> linarith [h2.1, h2.2]
  · rintro ⟨h0, h1, h2⟩
    have h2 := abs_le.1 h2
    refine ⟨!₂[q 0, q 1, -q 2 - 1], mem_standardHandlebody_zero.2 ⟨h0, h1, ?_⟩, ?_⟩
    · constructor <;> simp <;> linarith [h2.1, h2.2]
    · ext k
      fin_cases k <;> simp [vertical]

end StatementNotions
