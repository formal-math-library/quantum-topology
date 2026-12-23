/-
The orientation of a tube with a dual tube, and its two-handle.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.SurgeryTriangle

/-!
# Tubes with dual tubes

The identification of the surgered manifold off the dual knot preserves orientation, and so does the
tube of the dual knot.  In the tubes it exchanges meridians and longitudes, so the tube of the knot
preserves orientation as well.  Hence the two manifolds are the ends of a two-handle along the tube.

## Main results

* `RefinedNotions.ClosedTwist.preservesOrientation_of_dualTube`: the orientation.
* `RefinedNotions.ClosedTwist.exists_isTwoHandle`: the two-handle.
-/

open Set Function FloerAnalysis Manifold3 Knot.Tube
open scoped Manifold ContDiff Topology

namespace RefinedNotions.ClosedTwist

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  (E : DualTube X X' T)
include E

/-- **A tube with a dual tube** preserves orientation. -/
theorem preservesOrientation_of_dualTube : T.PreservesOrientation X.orientation := fun i => by
  obtain rfl := Subsingleton.elim i 0
  have hp : ((0, 1) : ℝ × ℂ).2 ≠ 0 := one_ne_zero
  refine (T.preserves_or_preserves_neg 0 X.orientation _).resolve_right fun h => ?_
  have h1 := (T.contMDiffAt_dualTurnMap_and_preservesAt (o := -X.orientation)
    (fun j => Subsingleton.elim j 0 ▸ h) hp).2
  have h2 : T.dualTurnMap =ᶠ[𝓝 (0, 1)] E.toBase ∘ E.tube 0 := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp] with q hq
    obtain ⟨q, rfl⟩ : ∃ r, dualPolarMap r = q := ⟨_, dualPolarMap_log hq⟩
    rw [T.dualTurnMap_dualPolarMap, comp_apply, E.toBase_dualPolarMap]
  have h3 : E.tube 0 (0, 1) ∉ range (E.knot 0) := fun h => hp (E.tube.apply_mem_range_core_iff.1 h)
  have h4 := (E.preservesAt_toBase _ h3).comp (E.preservesOrientation 0 (0, 1))
    ((E.contMDiffAt_toBase _ h3).mdifferentiableAt (by simp))
    ((E.tube.contMDiff_self 0).mdifferentiableAt (by simp))
  exact (h4.congr_of_eventuallyEq h2.symm).not_neg h1

/-- **The two-handle of a surgery** along a tube: off the tube its ends are identified as the two
manifolds are. -/
theorem exists_isTwoHandle (hw : X.basepoint ∉ T.closedTube) :
    ∃ (W : BasedCobordism X X') (c : X.carrier × unitInterval → W.bordism.carrier),
      W.IsTwoHandle T c ∧ ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1) :=
  ⟨_, _, isTwoHandle_traceCobordism E (preservesOrientation_of_dualTube E) hw, fun y hy =>
    (traceBordism_outEnd _ E y).trans (traceOut_of_notMem_closedTube _ E fun h =>
      hy ((E.toBase_mem_closedTube_iff y).2 h))⟩

end RefinedNotions.ClosedTwist
