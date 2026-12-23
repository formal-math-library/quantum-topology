import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Spliced diagrams

Two oriented diagrams are spliced by cutting an edge of each and joining the four ends in pairs,
the ends of one diagram to those of the other. This is the code of a diagram of a connected sum
drawn as the two summands side by side.
-/

namespace Canon.LinkDiagram

variable {D D₁ D₂ : LinkDiagram}

/-- A slot of the first diagram as a slot of the spliced one. -/
def spliceSlot₁ (e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings)
    (x : Fin D₁.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  (e (.inl x.1), x.2)

/-- A slot of the second diagram as a slot of the spliced one. -/
def spliceSlot₂ (e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings)
    (x : Fin D₂.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  (e (.inr x.1), x.2)

/-- `D` has the crossings of `D₁` and `D₂` with their signs, and all their edges except the two
at `x₁` and `x₂`, which are cut and joined crosswise. -/
structure IsSpliceVia (D D₁ D₂ : LinkDiagram)
    (e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings)
    (x₁ : Fin D₁.numCrossings × Fin 4) (x₂ : Fin D₂.numCrossings × Fin 4) : Prop where
  isPositive₁ : ∀ c, D.isPositive (e (.inl c)) = D₁.isPositive c
  isPositive₂ : ∀ c, D.isPositive (e (.inr c)) = D₂.isPositive c
  edge₁ : D.edge (spliceSlot₁ e x₁) = spliceSlot₂ e (D₂.edge x₂)
  edge₂ : D.edge (spliceSlot₂ e x₂) = spliceSlot₁ e (D₁.edge x₁)
  edge_of_ne₁ : ∀ x, x ≠ x₁ → x ≠ D₁.edge x₁ →
    D.edge (spliceSlot₁ e x) = spliceSlot₁ e (D₁.edge x)
  edge_of_ne₂ : ∀ x, x ≠ x₂ → x ≠ D₂.edge x₂ →
    D.edge (spliceSlot₂ e x) = spliceSlot₂ e (D₂.edge x)

/-- `D` is a splice of `D₁` and `D₂` at some edge of each. -/
def IsSplice (D D₁ D₂ : LinkDiagram) : Prop :=
  ∃ e x₁ x₂, IsSpliceVia D D₁ D₂ e x₁ x₂

namespace IsSpliceVia

variable {e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings}
  {x₁ : Fin D₁.numCrossings × Fin 4} {x₂ : Fin D₂.numCrossings × Fin 4}

/-- The writhe of a splice is the sum of the writhes. -/
theorem writhe_eq (h : IsSpliceVia D D₁ D₂ e x₁ x₂) :
    D.writhe = D₁.writhe + D₂.writhe := by
  simp only [writhe]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [sign, h.isPositive₁, h.isPositive₂]

end IsSpliceVia

/-- The writhe of a splice is the sum of the writhes. -/
theorem IsSplice.writhe_eq (h : IsSplice D D₁ D₂) : D.writhe = D₁.writhe + D₂.writhe :=
  let ⟨_, _, _, hv⟩ := h
  hv.writhe_eq

end Canon.LinkDiagram
