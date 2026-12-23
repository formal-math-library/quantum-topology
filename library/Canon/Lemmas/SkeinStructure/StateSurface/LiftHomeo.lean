/-
Space as the product of the plane and the vertical line.
-/
import Canon.Knot.StateSurface

/-!
# Space over the plane

The map that sends a point of the plane and a height to the point of space over it at that height
is a homeomorphism.

## Main definitions

* `SkeinStructure.StateSurface.liftHomeo`: the homeomorphism.
-/

noncomputable section

open Diagram Diagram.PlaneDiagram

namespace SkeinStructure.StateSurface

/-- Space as the product of the plane and the vertical line. -/
def liftHomeo : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := lift p.1 p.2
  invFun p := (vertProj p, p 2)
  left_inv p := Prod.ext (by ext i; fin_cases i <;> simp [lift, vertProj]) (by simp [lift])
  right_inv p := by ext i; fin_cases i <;> simp [lift, vertProj]
  continuous_toFun := by
    unfold lift
    fun_prop
  continuous_invFun := by
    unfold vertProj
    fun_prop

end SkeinStructure.StateSurface
