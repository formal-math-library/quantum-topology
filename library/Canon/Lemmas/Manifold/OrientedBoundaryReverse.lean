/-
Reversing the orientations of a manifold and of its boundary.
-/
import Canon.Manifold.OrientedBoundary

/-!
# Reversed oriented boundaries

If a manifold is the oriented boundary of another one, then after reversing both orientations it
still is.
-/

open scoped Manifold
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- With both orientations reversed an oriented boundary is an oriented boundary. -/
theorem Orientation.IsBoundary.reverse {oM : Orientation I M} {oW : Orientation J W} {j : M → W}
    (h : oM.IsBoundary j oW) : (-oM).IsBoundary j (-oW) := by
  obtain ⟨hj, hemb, hrange, hinj, hd, hor⟩ := h
  refine ⟨hj, hemb, hrange, hinj, hd, fun x b c hc0 hci => ?_⟩
  show b.orientation = -oM.toFun x ↔ c.orientation = -oW.toFun (j x)
  have e1 : b.orientation = -oM.toFun x ↔ oM.toFun x = -b.orientation :=
    ⟨fun h => by rw [h]; exact (_root_.neg_neg (oM.toFun x)).symm,
      fun h => by rw [h]; exact (_root_.neg_neg b.orientation).symm⟩
  have e2 : c.orientation = -oW.toFun (j x) ↔ oW.toFun (j x) = -c.orientation :=
    ⟨fun h => by rw [h]; exact (_root_.neg_neg (oW.toFun (j x))).symm,
      fun h => by rw [h]; exact (_root_.neg_neg c.orientation).symm⟩
  rw [e1, e2, ← b.orientation_ne_iff_eq_neg, ← c.orientation_ne_iff_eq_neg, ne_comm,
    ne_comm (a := oW.toFun (j x))]
  exact not_congr (hor x b c hc0 hci)

end Manifold
