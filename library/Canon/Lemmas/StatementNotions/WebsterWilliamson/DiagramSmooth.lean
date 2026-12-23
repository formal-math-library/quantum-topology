import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiagramQuotient
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SmoothSpace

/-!
# The space of a labelled diagram is smooth

## Main results

* `WebsterWilliamson.diagramStack.hasSmoothSpace`
-/

namespace WebsterWilliamson

instance diagramStack.hasSmoothSpace {k : Type} [Field k] (D : LabelledDiagram) :
    Fact (diagramStack D k).HasSmoothSpace := by
  have := D.finite
  have : Finite (D.Mark ⊕ D.Crossing) := .of_injective
    (fun v ↦ D.ending (v.map id fun c ↦ (c, 0))) (D.ending.injective.comp
      (Sum.map_injective.2 ⟨fun _ _ ↦ id, fun _ _ ↦ congrArg Prod.fst⟩))
  obtain ⟨A, _, -, ⟨h⟩⟩ := exists_corepresentableBy_generalLinear D.rank k
    (X := (diagramStack D k).space) (fun _ ↦ .refl _) fun _ _ _ _ _ ↦ rfl
  exact ⟨_, smooth_algSpec A, ⟨isoAlgSpec h⟩⟩

end WebsterWilliamson
