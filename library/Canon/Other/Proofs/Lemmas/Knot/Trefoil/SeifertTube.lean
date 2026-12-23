import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.TubeCoordinates

/-!
# A tube about the trefoil with the orbits of a circle action on its boundary

The meridian and longitude classes of the tube about the trefoil in the coordinates of the orbits,
and its orientation.
-/

noncomputable section

open Topology

namespace Canon.KnotExample

theorem torusClass_meridian : torusClass 1 0 = isTube_trefoilTube.meridianClass := by
  refine mapOfEq_eq_curveClass (γ' := isTube_trefoilTube.meridianLoop) ?_ _
  ext z : 1
  simp [IsTube.meridianLoop, torusCurve]
  rfl

theorem torusClass_longitude : torusClass 0 1 = isTube_trefoilTube.longitudeClass := by
  refine mapOfEq_eq_curveClass (γ' := isTube_trefoilTube.longitudeLoop) ?_ _
  ext z : 1
  simp [IsTube.longitudeLoop, torusCurve]
  rfl

theorem longitudeClass_eq : isTube_trefoilTube.longitudeClass =
    torusClass 6 1 * (torusClass 1 0 ^ 6)⁻¹ := by
  rw [← torusClass_longitude, torusClass_zero_one]

theorem isOrientationPreservingTube_trefoilTube : IsOrientationPreservingTube trefoilTube :=
  ⟨trefoilTubeMap, isOpenEmbedding_trefoilTubeMap, fun _ => rfl,
    fun v _ => isOrientationPreservingAt_trefoilTubeMap v⟩

end Canon.KnotExample

end
