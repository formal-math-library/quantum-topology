/-
Numbered diagrams of the mirror image of a link in space with a tube.
-/
import Canon.Bridge.Proofs.Hennings.DiagramExists
import Canon.Diagram.NumberedDiagram
import Canon.Knot.SphereMirror
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.MarkingLinking

/-!
# Diagrams of links with tubes

Every link in space with a tube has a diagram of its mirror image in which the writhe of each
component is minus the linking number of the component with its parallel.

## Main results

* `RefinedNotions.exists_numberedDiagram_of_tube`: the diagram.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions

variable {n : ℕ}

/-- The writhe of a component of a plane diagram is the signed number of the crossings at which it
passes over itself. -/
theorem selfWrithe_eq_finsum_overCrossings (D : PlaneDiagram n) (i : Fin n) :
    D.selfWrithe i = ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p := by
  refine finsum_mem_congr (Set.ext fun p => ⟨?_, ?_⟩) fun _ _ => rfl
  · rintro ⟨s, t, hs, ht, h⟩
    have hx := D.isOver_xor (hs.trans ht.symm) h
    by_cases ho : D.IsOver i s
    · exact ⟨s, t, hs, ht, ho, hx.1 ho⟩
    · exact ⟨t, s, ht, hs, not_not.1 fun h' => ho (hx.2 h'), ho⟩
  · rintro ⟨s, t, hs, ht, ho, hu⟩
    exact ⟨s, t, hs, ht, fun h => hu ((D.over_iff_of_sameParam h).1 ho)⟩

/-- **Diagrams of framed links.** Every link in space with a tube has a diagram of its mirror image,
its components being numbered as in the link, in which the writhe of each component is minus the
linking number of the component with its parallel in the tube. -/
theorem exists_numberedDiagram_of_tube {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (Θ : Knot.Tube L) : ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin n),
      P.IsNumberedDiagramOfSphere o L.toSphere.sphereMirror e ∧
        ∀ i, P.linking o (e.symm i) (e.symm i) = -(Θ.corePair i).linkingNumber 0 1 := by
  obtain ⟨K, D, hK, hD, hw⟩ := Hennings.exists_selfWrithe_eq_framing
    ⟨L.toSphere.sphereMirror, fun i => -(Θ.corePair i).linkingNumber 0 1⟩
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents D
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  refine ⟨P, o, e, ⟨K, D, comp, par, hK, hD.isDiagramOf, hm, he⟩, fun i => ?_⟩
  rw [hm.linking_symm_self e he, ← selfWrithe_eq_finsum_overCrossings, hw]

end RefinedNotions
