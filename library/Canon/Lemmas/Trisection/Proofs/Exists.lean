/-
Every trisection diagram is one of an oriented four-manifold.
-/
import Canon.Lemmas.Trisection.Proofs.Existence.System

/-!
# The existence of the 4-manifold of a trisection diagram

## Main result

* `Trisection.exists_isDiagramOf`: every trisection diagram is one of an oriented 4-manifold.
-/

open scoped Manifold ContDiff

namespace Trisection

/-- **The 4-manifold of a trisection diagram.**  Every trisection diagram is a diagram of an
oriented 4-manifold. -/
theorem exists_isDiagramOf (T : Diagram) :
    ∃ X : Manifold.OrientedManifold.{0} (𝓡 4), IsDiagramOf T X := by
  have := HandleCalculus.compactSpace_diagramSurface T
  have := HandleCalculus.DiagramModels.connectedSpace_surface T
  obtain ⟨G, hP, hK, hD⟩ := exists_cornerSystem T
  obtain ⟨X, F, Φ, h⟩ := G.exists_isGluing
  exact ⟨X, isDiagramOf_of_isGluing h hP hK hD⟩

end Trisection
