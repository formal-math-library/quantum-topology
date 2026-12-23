/-
The skein element of an admissibly coloured banded graph.
-/
import Canon.Lemmas.Skein.StripGraph.StateUnique

/-!
# The element of a coloured banded graph exists and is unique

For every choice of diagrams a state exists, and any two framed links over states with the same
diagrams have the same class; so the sum defining the element of the graph has exactly one value.

## Main results

* `Skein.StripGraph.existsUnique_isColouredSkein`: there is exactly one element of the coloured
  graph.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ}

/-- An admissibly coloured banded graph has exactly one skein element. -/
theorem existsUnique_isColouredSkein (G : StripGraph F nV nE)
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (colour : Fin nE → ℕ)
    (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1)) :
    ∃! x, G.IsColouredSkein o A colour x :=
  (homotopyInvariant o ℂ A).existsUnique_isColouredSkein G colour hadm heven

end Skein.StripGraph
