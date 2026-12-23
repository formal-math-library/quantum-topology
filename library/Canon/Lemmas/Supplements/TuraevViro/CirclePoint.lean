/-
The circles of a cobordism with collapsed sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.SourcePush
import Canon.TuraevViro.Extended.RelativeTriangulation.Tubes

/-!
# The circles of a cobordism with collapsed sides

The circles are embedded in the cobordism with its sides collapsed, where the segment over a point
of the circles becomes one point.
-/

open BordismB ShortProofs.TuraevViroExtended Function

namespace Supplements.Tubes

variable {N : ClosedOrientedManifold 1} {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  (W : TwoBordism S S')

/-- A point of the circles is the class of every point of its segment. -/
theorem circlePoint_eq (u : unitInterval) (y : N.carrier) :
    circlePoint W y = Quot.mk _ (sidePoint W u y) := by
  rw [mk_sidePoint W u 0 y, circlePoint, zero_eq_halfLineMk]
  rfl

theorem circlePoint_injective : Injective (circlePoint W) := by
  intro y y' h
  rw [circlePoint_eq W 0, circlePoint_eq W 0] at h
  rcases (collapsed_mk_eq_iff W).1 h with h | ⟨_, u, u', h, h'⟩
  · exact (sidePoint_injective W h).2
  · exact (sidePoint_injective W h).2.trans (sidePoint_injective W h').2.symm

theorem continuous_circlePoint : Continuous (circlePoint W) := by
  refine continuous_quot_mk.comp ?_
  exact W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp (continuous_const.prodMk
    ((cylinderDiffeomorph N).symm.continuous.comp (continuous_const.prodMk continuous_id)))

/-- The circles lie in the target. -/
theorem circlePoint_eq_targetCollar (y : N.carrier) : circlePoint W y =
    Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, S'.outCollar (⟨0, le_rfl⟩, y))) := by
  rw [zero_eq_halfLineMk, targetCollar_corner, ← circlePoint_eq]

end Supplements.Tubes
