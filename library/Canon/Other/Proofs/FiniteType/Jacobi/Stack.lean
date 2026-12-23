import Canon.Other.Proofs.FiniteType.JacobiSpace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Stacking of Jacobi diagrams

Two diagrams on vertical strands are stacked. Without strands this is the disjoint union of open
diagrams.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {m : ℕ} {C : Type*}

/-- The ends of two diagrams on strands, as ends of the stacked diagram with the first on top. -/
def stackEnd (D D' : JacobiDiagram (Skeleton.strands m) C) :
    D.Ends ⊕ D'.Ends → End (D.numVertices + D'.numVertices)
      (fun c => D'.numPoints c + D.numPoints c) (D.numLegs + D'.numLegs)
  | .inl (.inl (w, i)) => vertexEnd (w.castAdd _) i
  | .inl (.inr (.inl ⟨c, p⟩)) => pointEnd c (p.natAdd _)
  | .inl (.inr (.inr j)) => legEnd (j.castAdd _)
  | .inr (.inl (w, i)) => vertexEnd (w.natAdd _) i
  | .inr (.inr (.inl ⟨c, p⟩)) => pointEnd c (p.castAdd _)
  | .inr (.inr (.inr j)) => legEnd (j.natAdd _)

theorem stackEnd_bijective (D D' : JacobiDiagram (Skeleton.strands m) C) :
    Function.Bijective (D.stackEnd D') := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ((⟨w, i⟩ | ⟨c, p⟩ | j) | (⟨w, i⟩ | ⟨c, p⟩ | j))
      ((⟨w', i'⟩ | ⟨c', p'⟩ | j') | (⟨w', i'⟩ | ⟨c', p'⟩ | j')) h
    all_goals replace h := congrArg (Sum.map id (Sum.map (fun q => (q.1, (q.2 : ℕ))) id)) h
    all_goals simp [stackEnd, Fin.ext_iff] at h ⊢
    all_goals first
      | grind
      | (obtain ⟨rfl, h⟩ := h; exact ⟨rfl, heq_of_eq (Fin.ext (by omega))⟩)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_add_distrib]
    omega

/-- The diagram `D` stacked on top of `D'`: along each upward strand the vertices of `D'` come
first, then those of `D`, and the legs of both keep their colours. Without strands this is the
product of open diagrams, their disjoint union; the induced product of the spaces of diagrams is
`JacobiSpace.stackProduct`.


-/
def stack (D D' : JacobiDiagram (Skeleton.strands m) C) : JacobiDiagram (Skeleton.strands m) C :=
  ofBijection (Fin.append D.colour D'.colour) (Sum.map D.mate D'.mate)
    (fun e => by rcases e with e | e <;> simp)
    (fun e => by
      rcases e with e | e
      · simp [D.mate_ne e]
      · simp [D'.mate_ne e])
    (D.stackEnd D') (D.stackEnd_bijective D')

/-- The diagram on strands with no vertices and no legs. -/
def bare (m : ℕ) (C : Type*) : JacobiDiagram (Skeleton.strands m) C where
  numVertices := 0
  numPoints _ := 0
  numLegs := 0
  colour := Fin.elim0
  mate := id
  mate_involutive _ := rfl
  mate_ne := by rintro (⟨w, _⟩ | ⟨_, p⟩ | j) <;> exact Fin.elim0 ‹_›

end Canon.FiniteType.JacobiDiagram
