import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair

/-!
# Linear maps and the pattern

A linear map commutes with passing to the next cell of the pattern.

## Main results

* `SkeinStructure.PlaneCurve.map_goodNext`.
-/

open Module

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A linear map commutes with the pattern. -/
theorem map_goodNext {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {μ : YoungDiagram} (φ : V →ₗ[ℂ] W) (b : μ.cells → V) (p : μ.cells) :
    φ (goodNext μ b p) = goodNext μ (fun q => φ (b q)) p := by
  unfold goodNext
  split_ifs <;> simp

end SkeinStructure.PlaneCurve

end
