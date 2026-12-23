/-
The value of a family of maps on the vertex.
-/
import Canon.Lemmas.WFoam.VertexOntoWen
import Canon.Lemmas.WFoam.VertexPushWen

/-!
# The value on the vertex

Arrow diagrams on the skeleton of a vertex are arrow diagrams on two strands, so a family of maps
from w-tangled foams to arrow diagrams has a value on the vertex in the completed algebra of arrow
diagrams on two strands, and only one.

## Main results

* `WFoamB.ArrowSpace.existsUnique_isVertexValue`
-/

noncomputable section

namespace WFoamB.ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- **Every family of maps has exactly one value on the vertex**, with and without wens: relations
among arrow diagrams on the vertex do not identify different diagrams on two strands. -/
theorem existsUnique_isVertexValue
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) :
    ∃! V : GradedCompletion (ArrowAlgebra.degreePart K 2), IsVertexValue K o Z V := by
  obtain ⟨V, hV⟩ : ∃ V, IsVertexValue K o Z V := by
    cases o
    exacts [exists_isVertexValue_wen K Z, exists_isVertexValue K Z]
  refine ⟨V, hV, fun V' hV' => GradedCompletion.ext fun m => ?_⟩
  obtain ⟨Φ, hΦ, hp⟩ : ∃ Φ : (Diagram Unit →₀ K) →ₗ[K] ArrowAlgebra K 2,
      ideal K o ≤ LinearMap.ker Φ ∧ ∀ x : MonoidAlgebra K (StrandDiagram 2),
        Φ (Finsupp.mapDomain (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1])
          x.coeff) = ArrowAlgebra.mk K 2 x := by
    rw [ideal_eq_span]
    cases o
    · obtain ⟨Φ, h, h'⟩ := exists_vertexPush_wen K
      exact ⟨Φ, Submodule.span_le.2 h, h'⟩
    · obtain ⟨Φ, h, h'⟩ := exists_vertexPush K
      exact ⟨Φ, Submodule.span_le.2 h, h'⟩
  obtain ⟨x, hx, e⟩ := hV m
  obtain ⟨x', hx', e'⟩ := hV' m
  rw [← hx, ← hx', ← hp, ← hp, ← sub_eq_zero, ← map_sub]
  exact hΦ ((Submodule.Quotient.eq _).1 (e'.trans e.symm))

end WFoamB.ArrowSpace

end
