import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxesOver
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Choices

/-!
# Values on pieces inverting maps of boxes and unions

Conditions on values on the pieces of framed bordisms under which the choices over a bordism
exist and form a contractible space: maps of boxes with the same index, and uniting the pieces
along maps of finite pointed sets, give equivalences. Choices consist of algebras when also
boxes map by equivalences to their parts under inert maps of indices.

## Main definitions

* `Canon.Bordism.PieceValues.InvertsOverIdentities`, `Canon.Bordism.PieceValues.InvertsMerging`,
  `Canon.Bordism.PieceValues.InvertsInert`
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace Canon.Bordism.PieceValues

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- The values send maps of boxes with invertible maps of indices to equivalences, at the
identity of the finite pointed set. -/
def InvertsOverIdentities (V : PieceValues n S) : Prop :=
  ∀ {m : SegalGamma} {k : MultiSimplex n} {a : SimplexCategory}
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)
    {c c' : FamilyBoxes k b.family.intervals} (u : c ⟶ c'), IsIso u.index →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((V.value b).app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (c, Under.mk (𝟙 m))) (X₁ := (c', Under.mk (𝟙 m))) (u, 𝟙 _))))

/-- The values at united pieces are those at the pieces, united: uniting along a map out of the
finite pointed set gives an equivalence. -/
def InvertsMerging (V : PieceValues n S) : Prop :=
  ∀ {m : SegalGamma} {k : MultiSimplex n} {a : SimplexCategory}
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)
    (c : FamilyBoxes k b.family.intervals) (h : Under m),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((V.value b).app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (c, Under.mk (𝟙 m))) (X₁ := (c, h))
        (𝟙 c, Under.mkIdInitial.to h))))

/-- The values send the arrows from boxes to their parts under inert maps of indices to
equivalences, at the identity of the finite pointed set. -/
def InvertsInert (V : PieceValues n S) : Prop :=
  ∀ {m : SegalGamma} {k : MultiSimplex n} {a : SimplexCategory}
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)
    (c : FamilyBoxes k b.family.intervals) {index : MultiSimplex n} {θ : index ⟶ c.index}
    (hθ : MultiSimplex.IsInert θ),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((V.value b).app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (c, Under.mk (𝟙 m))) (X₁ := (c.inertPart hθ, Under.mk (𝟙 m)))
        (c.toInertPart hθ, 𝟙 _))))

end Canon.Bordism.PieceValues
