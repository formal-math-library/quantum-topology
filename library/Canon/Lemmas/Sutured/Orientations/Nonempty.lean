/-
Coherent orientation systems of balanced diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.Sutured.Orientations.FramedTori
import Canon.Lemmas.Sutured.Orientations.TamedPaths

/-!
# Orientations of balanced diagrams

The paths of the data of a balanced diagram are tamed for its tori and the tori are framed, so the
data have a coherent system of orientations.

## Main results

* `Sutured.SurfaceFloerData.nonempty_orientations`: coherent systems of orientations exist.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Orientation

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- **Coherent systems of orientations exist** for the data of a balanced diagram. -/
theorem nonempty_orientations (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    Nonempty T.Orientations := by
  obtain ⟨F, hF⟩ := BalancedDiagram.exists_framedTori D
  exact nonempty_coherentOrientation hF fun J hJ => isTamedPath hJ

end Sutured.SurfaceFloerData
