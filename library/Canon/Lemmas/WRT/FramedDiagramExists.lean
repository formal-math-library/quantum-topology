/-
Every framed link in the 3-sphere has a diagram.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.FramedOfPresents

/-!
# Diagrams of framed links in the 3-sphere

## Main results

* `WRT.exists_isFramedDiagramOfSphere`: every framed link in the 3-sphere has a diagram.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

open Diagram

variable {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- Every framed link in the 3-sphere has a diagram. -/
theorem exists_isFramedDiagramOfSphere :
    ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ), D.IsFramedDiagramOfSphere o f L := by
  obtain ⟨D, o, h⟩ := PD.exists_isDiagramOfSphere_link L.toLink
  obtain ⟨f, hf⟩ := h.exists_isFramedDiagramOfSphere
  exact ⟨D, o, f, hf⟩

end WRT
