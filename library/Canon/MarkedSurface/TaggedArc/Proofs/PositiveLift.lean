/-
A bordered surface has a positively oriented lift to a Farey set.
-/
import Canon.Lemmas.FareySet.OfSurface
import Canon.MarkedSurface.TaggedArc.Proofs.BaseRealisation
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationLift

/-!
# Positively oriented lifts of bordered surfaces

The triangles of a realisation of some arcs of a bordered surface lift to a Farey set: this is
the setting in which the arcs of the surface are studied as orbits of pairs of cusps.

## Main result

* `MarkedSurface.IsBordered.exists_isPositiveLift`.
-/

open Filter
open scoped Manifold ContDiff

namespace MarkedSurface

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- A bordered surface has a Farey set with a positively oriented lifted triangulation. -/
theorem IsBordered.exists_isPositiveLift {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (h : IsBordered o M) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → {x : S // x ∉ (↑M : Set S)}) (cusp : C → Filter E) (ι : Type)
      (T : FareySet.IdealTriangulation G p cusp ι), IsPositiveLift o T := by
  obtain ⟨n, A, ⟨R⟩⟩ := h.exists_realisation
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (Fin n ⊕ Fin R.segmentCount) := R.triangulation
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₀
  exact ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, _, T, R.faceCount, T₀, π, hπ, hL, R.positive⟩

end MarkedSurface
