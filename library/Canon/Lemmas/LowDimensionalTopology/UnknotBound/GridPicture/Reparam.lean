/-
Reparametrised diagrams are plane isotopic.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Knot.SmoothAmbientIsotopic

/-!
# Reparametrised diagrams

* `LowDimensionalTopology.GridPicture.planeIsotopic_of_reparam`: a diagram whose curves are those of another
  after changes of parameter, with the same overcrossings at the double points, is plane isotopic
  to it.
* `LowDimensionalTopology.GridPicture.diagram_eq_of_same_order`: two projections with the same curves whose
  links lie in the same order at every double point are one diagram.
-/

open scoped Manifold ContDiff

namespace LowDimensionalTopology.GridPicture

open Diagram

variable {k : ℕ}

/-- **A reparametrised diagram is plane isotopic to the diagram.** -/
theorem planeIsotopic_of_reparam {D E : PlaneDiagram k} {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) (hE : ∀ i t, E i t = D i (φ i t))
    (hover : ∀ i j s t, E i s = E j t → ¬ SameParam i j s t →
      (E.IsOver i s ↔ D.IsOver i (φ i s))) : D.PlaneIsotopic E := by
  have same : ∀ {i j s t}, SameParam i j s t → SameParam i j (φ i s) (φ j t) := by
    rintro i j s t ⟨rfl, m, hm⟩
    refine ⟨rfl, m, ?_⟩
    rw [show s = t + m * (2 * Real.pi) by linarith, (hφ i).add_int_mul]
    ring
  refine PlaneDiagram.NumberedIsotopic.planeIsotopic ⟨φ, hφ, ?_, fun i s => ⟨fun ho => ?_,
    fun ho => ?_⟩⟩
  · rw [show (fun x : Fin k × ℝ => E x.1 x.2) = fun x : Fin k × ℝ => D x.1 (φ x.1 x.2) from
      funext fun x => hE x.1 x.2]
    exact Knot.SmoothAmbientIsotopic.refl _
  · obtain ⟨j, t, h1, h2⟩ := E.isOver_crossing ho
    exact (hover i j s t h1 h2).1 ho
  · obtain ⟨j, t', h1, h2⟩ := D.isOver_crossing ho
    obtain ⟨t, rfl⟩ := (hφ j).surjective t'
    have h1' : E i s = E j t := by rw [hE, hE, h1]
    exact (hover i j s t h1' fun h => h2 (same h)).2 ho

/-- **Projections with the same curves and the same order of heights are one diagram.** -/
theorem diagram_eq_of_same_order {D E : PlaneDiagram k}
    {L M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.IsProjectionOf L) (hE : E.IsProjectionOf M) (hcurve : ∀ i t, D i t = E i t)
    (horder : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (L j t 2 < L i s 2 ↔ M j t 2 < M i s 2)) : D = E := by
  refine PlaneDiagram.ext hcurve fun i s => ⟨fun ho => ?_, fun ho => ?_⟩
  · obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing ho
    exact (hE.2 i j s t (by rw [← hcurve, ← hcurve, h1]) h2).2
      ((horder i j s t h1 h2).1 ((hD.2 i j s t h1 h2).1 ho))
  · obtain ⟨j, t, h1, h2⟩ := E.isOver_crossing ho
    have h1' : D i s = D j t := by rw [hcurve, hcurve, h1]
    exact (hD.2 i j s t h1' h2).2 ((horder i j s t h1' h2).2 ((hE.2 i j s t h1 h2).1 ho))

end LowDimensionalTopology.GridPicture
