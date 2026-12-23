import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Marks

/-!
# The part of a marked code inside a disc

A marked code of a link contains a tangle code when the crossings marked as seams lie in order on
a circle and the crossings marked as inner, with the edges between these and the inner sides of
the seams, make up that code.
-/

namespace Canon

/-- Where a crossing of a closed-up tangle lies: inside the disc, outside it, or on its rim at
one of the boundary points. -/
inductive TangleMark (b : ℕ) where
  /-- Inside the disc. -/
  | inner
  /-- Outside the disc. -/
  | outer
  /-- On the rim, at a boundary point. -/
  | seam (i : Fin b)

namespace MarkedCode

variable {b : ℕ} (X : MarkedCode (TangleMark b))

/-- The slot on the inner side of a seam: the column leaves it for `true` and enters otherwise. -/
def seamSlot (inward : Bool) : Fin 4 := if inward then 2 else 0

/-- The slots of `X` that stand for the places of the tangle code `D`. -/
def innerPlace (D : VirtualTangleDiagram b) (ι : Fin D.numCrossings → Fin X.diagram.numCrossings)
    (σ : Fin b → Fin X.diagram.numCrossings) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin b → Fin X.diagram.numCrossings × Fin 4 :=
  Sum.elim (Prod.map ι id) fun i => (σ i, seamSlot (D.isInward i))

/-- `D` is the inner part of `X`: `ι` places its crossings on the inner ones, `σ` its boundary
points on the seams, the edges agree, the seams follow each other round the rim, and the rim is
the one further free circle when there are no seams. -/
def IsInnerPart (D : VirtualTangleDiagram b) : Prop :=
  ∃ (ι : Fin D.numCrossings → Fin X.diagram.numCrossings)
    (σ : Fin b → Fin X.diagram.numCrossings),
    Function.Injective ι ∧ (∀ c, X.mark c = .inner ↔ c ∈ Set.range ι) ∧
      (∀ c i, X.mark c = .seam i ↔ c = σ i) ∧
      (∀ c, X.diagram.isPositive (ι c) = D.isPositive c) ∧
      (∀ x, X.diagram.edge (X.innerPlace D ι σ x) = X.innerPlace D ι σ (D.edge x)) ∧
      (∀ i j : Fin b, D.turn (Sum.inr i) = Sum.inr j →
        X.diagram.edge (σ i, seamSlot (D.isInward i) + 1) =
          (σ j, seamSlot (D.isInward j) + 3)) ∧
      D.numFreeCircles + (if b = 0 then 1 else 0) = X.diagram.numFreeCircles

end MarkedCode

end Canon
