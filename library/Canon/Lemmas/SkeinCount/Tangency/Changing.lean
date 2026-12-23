/-
The discs about a framing change, as a family.
-/
import Canon.Lemmas.SkeinCount.CurveFamily
import Canon.Lemmas.SkeinCount.Magnetic.Topology
import Canon.Lemmas.SkeinCount.SmoothFamily
import Canon.Lemmas.SkeinCount.StableMaps
import Canon.Lemmas.SkeinCount.Tangency.Magnet

/-!
# The family of a framing change

## Main definition

* `SkeinsOnBranes.Tangency.changing`: discs whose boundary becomes tangent to the vector field, as a
  family of stable maps.
-/

open Set
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Tangency

/-- No two of the discs are isomorphic. -/
theorem eq_of_isomorphic (s s' : ℝ) (h : (placed s).Isomorphic (placed s')) : s = s' := by
  obtain ⟨e, -, he, -⟩ := MagneticTerm.isomorphicWithNodes_lift_iff.1 h
  let p : Surface := ⟨Complex.I, mem_closedBall_zero_iff.2 Complex.norm_I.le⟩
  have h1 : formula s' (val (e p)) = formula s (val p) := he p
  rw [eq_of_disc h1] at h1
  have h2 : height (val p) = 0 := by simp [height, show val p = Complex.I from rfl]
  rw [formula_boundary _ h2, formula_boundary _ h2] at h1
  have h3 := congrFun (congrArg WithLp.ofLp (Flat.real_injective h1)) 1
  simp [realCurve, show val p = Complex.I from rfl, scaleN] at h3
  rcases h3 with h3 | h3
  · exact h3.symm
  · norm_num at h3

/-- The disc with the parameter `s`, for each `s`. -/
abbrev changing : CurveFamily magnet.brane tangencyClass where
  Label := ℝ
  curve := placed
  eq_of_isomorphic := eq_of_isomorphic
  hasCurveTopology := MagneticTerm.hasCurveTopology_lift
    (fun s p => formula_mem_space s (norm_val_le p)) (hasCurveTopology_withMap (disc 0) _
      (continuous_tangentMap_comp (Φ := fun q => formula q.1 q.2) contDiff_formula
        Disc.contMDiff_val))
  Param := ℝ
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli s := {s}
  isCurveAt s := ⟨0, isCurveAt_placed s⟩
  isCurveAt_time _ s _ := isCurveAt_placed s

theorem isEmbedded_map {s : ℝ} (h : s ∈ Ioo (-small) small) (h0 : s ≠ 0) :
    (changing.map (changing.point s)).IsEmbedded ∧
      (changing.map (changing.point s)).IsTransverse magnet.brane.toBraneFamily 0 :=
  (congrArg (fun u : NodalMap _ _ => u.IsEmbedded ∧ u.IsTransverse magnet.brane.toBraneFamily 0)
    (changing.map_point s)).mpr ⟨MagneticTerm.isEmbedded_lift (isEmbedded_disc s),
      MagneticTerm.isTransverseOff_lift (isTransverse_disc (abs_lt.2 h) h0)⟩

end SkeinsOnBranes.Tangency
