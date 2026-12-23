/-
First lemmas: cut-off functions of small tubes.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode

/-!
# Cut-off functions of small tubes: first lemmas
-/

open Complex Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (meanNorm meanNorm_add_le  meanNorm_sq)
open scoped ContDiff Manifold Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) {r : ℝ} {p : ℝ × ℂ} {y : Y}

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
include he

section Mean

variable {W : Type*} [NormedAddCommGroup W] {f : ℝ × ℂ → W} {d : ℝ}

/-- The extension of a continuous function that vanishes near the boundary is continuous. -/
theorem continuous_extend (hf : Continuous f) (hl : ∀ t z, f (t + T.period, z) = f (t, z))
    (hd : d < T.radius) (h0 : ∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → f p = 0) : Continuous (T.extend f) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ T '' {p | ‖p.2‖ ≤ d}
  · obtain ⟨p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ < T.radius := lt_of_le_of_lt hp hd
    obtain ⟨Φ, h1, h2⟩ := isLocalDiffeomorphAt he hp'
    have h3 : Filter.map T (𝓝 p) = 𝓝 (T p) := by
      rw [h2 h1]
      refine (Filter.map_congr ?_).trans (Φ.toOpenPartialHomeomorph.map_nhds_eq h1)
      filter_upwards [Φ.open_source.mem_nhds h1] with p' hp'
      exact h2 hp'
    rw [ContinuousAt, ← h3, Filter.tendsto_map'_iff, T.extend_apply hl hp']
    refine Filter.Tendsto.congr' ?_ hf.continuousAt
    filter_upwards [eventually_lt hp'] with p' hp'
    exact (T.extend_apply hl hp').symm
  · refine continuousAt_const.congr (T.eventuallyEq_zero hd (fun y hy => ?_) hy).symm
    by_cases hy' : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := hy'
      rw [T.extend_apply hl hp]
      exact h0 p (not_lt.1 fun h => hy ⟨p, h, rfl⟩)
    · exact T.extend_eq_zero hy'

end Mean

end SeibergWitten.VortexLine.LinearTube
