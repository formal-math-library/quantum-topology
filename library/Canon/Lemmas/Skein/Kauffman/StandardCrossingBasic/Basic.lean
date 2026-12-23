/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.StandardCrossing.Basic

/-!
# Points of space, and the height of the hill

* `Skein.KauffmanSphere.ext3`: two points of `ℝ³` with the same three coordinates are equal.
* `Skein.KauffmanSphere.abs_hill_le`: the height of the hill is between `0` and `1`.
* `Skein.KauffmanSphere.hill_zero`: the hill has height `1` at the origin.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {q₀ : E3} {ε η : ℝ}

/-- Two points of `ℝ³` with the same three coordinates are equal. -/
theorem ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The height of the hill is between `0` and `1`. -/
theorem abs_hill_le (x : ℝ) : |hill x| ≤ 1 := by
  rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The hill has height `1` at the origin. -/
theorem hill_zero : hill 0 = 1 := by
  rw [hill]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

end KauffmanSphere

end Skein
