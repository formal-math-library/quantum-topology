/-
Diagrams of framed links are numbered diagrams with the framings on the components.
-/
import Canon.Diagram.FramedDiagram
import Canon.Diagram.NumberedDiagram
import Canon.Lemmas.Knot.Sphere

/-!
# Framed diagrams and numbered diagrams

A diagram of a framed link carries an integer on each component, a numbered diagram a number of the
component of the link that it draws.  A code with integers is a diagram of a framed link exactly
when it is a numbered diagram of the link for which the integers are the framings.

## Main results

* `SharedLemmasB.isFramedDiagramOfSphere_iff`
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

open Diagram

/-- **Framed diagrams by numbered diagrams.** -/
theorem isFramedDiagramOfSphere_iff {k : ℕ} {P : PD} {o : P.Orientation} {f : P.Component → ℤ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} :
    P.IsFramedDiagramOfSphere o f L ↔
      ∃ e, P.IsNumberedDiagramOfSphere o L.toLink e ∧ ∀ s, f s = L.framing (e s) := by
  constructor
  · rintro ⟨K, D, comp, par, e, hK, hD, hP, he, hf⟩
    exact ⟨e, ⟨K, D, comp, par, hK, ⟨K, .refl K, hD⟩, hP, he⟩, hf⟩
  · rintro ⟨e, ⟨K, D, comp, par, hK, ⟨K', hK', hD⟩, hP, he⟩, hf⟩
    exact ⟨K', D, comp, par, e, hK.trans hK'.toSphere, hD, hP, he, hf⟩

end SharedLemmasB
