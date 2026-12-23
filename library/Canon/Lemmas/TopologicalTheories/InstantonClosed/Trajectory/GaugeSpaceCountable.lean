/-
The gauge distance has a countable base.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A countable base for the gauge distance

The continuous functions on a compact manifold have a countable base for the supremum distance and
the gauge distance is at most that distance, so the space of classes of connections has one too.
-/

open scoped Manifold ContDiff Quaternion Topology
open InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The classes of connections have a countable base for the gauge distance. -/
instance secondCountableTopology_gaugeSpace :
    SecondCountableTopology (SeparationQuotient (GaugeSpace e)) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let S := {f : Fin 3 → C(M, ℍ[ℝ]) // IsConnection fun a => ⇑(f a)}
  let φ : S → SeparationQuotient (GaugeSpace e) := fun f => GaugeSpace.point _ f.2
  have hφ : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul]
    refine GaugeSpace.dist_point_le f.2 g.2 dist_nonneg fun a x => ?_
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans (dist_le_pi_dist f.1 g.1 a)
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨⟨A, hA⟩, rfl⟩ := SeparationQuotient.surjective_mk q
    exact ⟨⟨fun a => ⟨A a, (hA a).1.continuous⟩, hA⟩, rfl⟩
  have := hsurj.denseRange.separableSpace hφ.continuous
  exact UniformSpace.secondCountable_of_separable _

end FarTopology.InstantonClosed

end
