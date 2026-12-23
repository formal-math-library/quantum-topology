import Canon.Lemmas.Topology.Pseudogroup.SmoothCharts
import Canon.Topology.Pseudogroup.Taut

/-!
# Smooth charts of foliations

* `Topology.Pseudogroup.isLeafwiseC1Chart_of_contMDiffOn`: a smooth chart with smooth inverse is
  `C¹` along the leaves.
* `Topology.Pseudogroup.IsSmoothFoliation.hasContinuousTangentField`: a smooth foliation has `C¹`
  leaves and a continuous tangent plane field.
-/

namespace Topology.Pseudogroup

open scoped _root_.Manifold _root_.Topology ContDiff
open Bundle

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ V H} [ChartedSpace H M] [IsManifold I 1 M]
  {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- A chart that is differentiable, with continuously differentiable inverse, is `C¹` along the
leaves. -/
theorem isLeafwiseC1Chart_of_contMDiffOn {φ : OpenPartialHomeomorph M (E × N)}
    (hφ : ContMDiffOn I 𝓘(ℝ, E × N) 1 φ φ.source)
    (hψ : ContMDiffOn 𝓘(ℝ, E × N) I 1 φ.symm φ.target) : IsLeafwiseC1Chart I φ :=
  plaques_immersed_of_contMDiffOn hφ hψ

/-- A smooth foliation has `C¹` leaves and a continuous tangent plane field. -/
theorem IsSmoothFoliation.hasContinuousTangentField [IsManifold I ∞ M]
    {F : (horizontal E N).Manifold M} (h : IsSmoothFoliation I F) :
    HasContinuousTangentField I F := fun x => by
  obtain ⟨φ, hφ, hx, h1, h2⟩ := h x
  exact ⟨φ, hφ, hx, isLeafwiseC1Chart_of_contMDiffOn (h1.of_le (by simp)) (h2.of_le (by simp))⟩

end Topology.Pseudogroup
