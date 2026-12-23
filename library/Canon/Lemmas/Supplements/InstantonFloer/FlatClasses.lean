/-
The marked circle of the flat three-torus in coordinates.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusLink

/-!
# The marked circle of the three-torus

The circle marked in the flat three-torus, which is given as an image of lines, is the set where
two coordinates vanish.

## Main results

* `Supplements.InstantonFloer.dualCircle_eq`: the circle in coordinates.
-/

open GaugeAnalysis.TwistedTorus (dualCircle mem_dualCircle_proj)

namespace Supplements.InstantonFloer

/-- The marked circle is the third coordinate circle. -/
theorem dualCircle_eq : dualCircle = {q : Manifold.FlatTorus 3 | q 0 = 0 ∧ q 1 = 0} := by
  ext q
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  have key (r : ℝ) : (r : AddCircle (1 : ℝ)) = 0 ↔ ∃ n : ℤ, r = n :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).trans (exists_congr fun n => by simp [eq_comm])
  rw [mem_dualCircle_proj, ← key, ← key]
  rfl

end Supplements.InstantonFloer
