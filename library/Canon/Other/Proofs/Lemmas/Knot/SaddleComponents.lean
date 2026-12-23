import Canon.Other.Proofs.Lemmas.Knot.Band.Shading
import Canon.Other.Proofs.Lemmas.LinkHomology.AlternatingOrientation

/-!
# A saddle move changes the number of components by one

The components are the classes of the two involutions that follow an edge and pass straight
through a crossing, and the directions of a diagram make them cycles of a permutation. A band
between two edges multiplies it by a transposition.
-/

namespace Canon.LinkDiagram

open LinkHomology

/-- A saddle move along any band joins two components or splits one. -/
theorem numComponents_saddle (D : LinkDiagram) (b : D.SaddleBand) :
    (D.saddle b).numComponents + 1 = D.numComponents ∨
      (D.saddle b).numComponents = D.numComponents + 1 := by
  classical
  cases b with
  | betweenEdges x u hx hu ne h =>
    set b : D.SaddleBand := .betweenEdges x u hx hu ne h
    obtain ⟨hex, heu, heq⟩ := edge_saddle_betweenEdges hx hu ne h
    set e' : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
      ⇑(b.rewire * D.edge)
    have hswap : ∀ g : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4,
        generatedSetoid g D.opposite = generatedSetoid D.opposite g := fun g =>
      le_antisymm
        (generatedSetoid_le_iff.2 ⟨generatedSetoid_apply_right _ g, generatedSetoid_apply_left _ g⟩)
        (generatedSetoid_le_iff.2 ⟨generatedSetoid_apply_right g _, generatedSetoid_apply_left g _⟩)
    have hinv : Function.Involutive e' := b.rewire_edge_rewire_edge
    have hout : ∀ y, D.isOutgoing (e' y) = !D.isOutgoing y := fun y =>
      (b.isOutgoing_rewire (D.edge y)).trans (D.edge_outgoing y)
    have hf := D.toUnorientedDiagram.opposite_involutive
    have h₁ : numClassesUnder D.edge D.opposite =
        Nat.card (Quotient (generatedSetoid D.opposite D.edge)) := by
      rw [numClassesUnder_eq_card_quotient D.edge.injective hf.injective, hswap]
    have h₂ : numClassesUnder e' D.opposite =
        Nat.card (Quotient (generatedSetoid D.opposite e')) := by
      rw [numClassesUnder_eq_card_quotient hinv.injective hf.injective, hswap]
    have hc : (D.saddle b).numComponents = numClassesUnder e' D.opposite + D.numFreeCircles := rfl
    have hc₀ : D.numComponents = numClassesUnder D.edge D.opposite + D.numFreeCircles := rfl
    rw [hc, hc₀, h₁, h₂]
    rcases isMerge_or_isMerge_of_alternating D.isOutgoing hf D.edge_edge D.isOutgoing_opposite
      D.isOutgoing_edge (g' := e') hinv hout hx hu ne hex heu heq with ⟨-, hm⟩ | ⟨-, hm⟩
    · exact .inl (by rw [hm.card_quotient]; omega)
    · exact .inr (by rw [hm.card_quotient]; omega)
  | edgeCircle x i =>
    exact .inl (by
      show numClassesUnder D.edge D.opposite + (D.numFreeCircles - 1) + 1 =
        numClassesUnder D.edge D.opposite + D.numFreeCircles
      have := i.pos
      omega)
  | onEdge x => exact .inr (Nat.add_assoc _ _ _).symm
  | betweenCircles i j ne =>
    exact .inl (by
      show numClassesUnder D.edge D.opposite + (D.numFreeCircles - 1) + 1 =
        numClassesUnder D.edge D.opposite + D.numFreeCircles
      have := i.pos
      omega)
  | onCircle i => exact .inr (Nat.add_assoc _ _ _).symm

end Canon.LinkDiagram
