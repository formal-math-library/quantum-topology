import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.YModels

/-!
# The two definitions of a `Y_n`-surgery agree

Surgery of degree `n` on a closed oriented 3-manifold is surgery on a connected allowable graph
clasper with `n` nodes. `Clasper.IsYSurgery` uses graph claspers over star charts,
`Canon.IsYSurgery` graph claspers over box charts. The two relations are the same.
-/

namespace SharedLemmasB

/-- The surgeries of degree `n` on claspers over box charts and over star charts relate the same
manifolds. -/
theorem isYSurgery_toOther_iff {n : ℕ} {M N : BordismB.ClosedOrientedManifold 3} :
    Canon.IsYSurgery n M.toOther N.toOther ↔ Clasper.IsYSurgery n M N :=
  let ⟨_, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  ⟨fun h => Clasper.StarModel.isYSurgery hψ h,
    fun h => Clasper.ModelBridge.forthModel.isYSurgery h⟩

end SharedLemmasB
