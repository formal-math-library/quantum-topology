import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Small diagram codes

Standard diagrams as codes, for tests and examples: the curl, the Hopf link, the trefoil and the
figure eight as closed braids, two separate curls, and two codes of virtual diagrams.
-/

namespace Canon.LinkDiagram

/-- The closure of the braid `σ₁ⁿ` on two strands. -/
def twoBraid (n : ℕ) [NeZero n] : LinkDiagram where
  numCrossings := n
  numFreeCircles := 0
  edge :=
    { toFun := fun x => ![(x.1 - 1, 1), (x.1 + 1, 0), (x.1 + 1, 3), (x.1 - 1, 2)] x.2
      invFun := fun x => ![(x.1 - 1, 1), (x.1 + 1, 0), (x.1 + 1, 3), (x.1 - 1, 2)] x.2
      left_inv := by rintro ⟨c, s⟩; fin_cases s <;> simp
      right_inv := by rintro ⟨c, s⟩; fin_cases s <;> simp }
  edge_edge := by rintro ⟨c, s⟩; fin_cases s <;> simp
  edge_ne := by rintro ⟨c, s⟩; fin_cases s <;> simp
  isPositive _ := true
  edge_outgoing := by rintro ⟨c, s⟩; fin_cases s <;> simp

/-- The positive curl: an unknot with one crossing. -/
def curl : LinkDiagram := twoBraid 1

/-- The positive Hopf link. -/
def hopfLink : LinkDiagram := twoBraid 2

/-- The trefoil of writhe `3`. -/
def trefoil : LinkDiagram := twoBraid 3

/-- The slots that the edges of `figureEight` join to those of each crossing. -/
def figureEightEdge (x : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  ![![(3, 3), (1, 0), (2, 3), (2, 2)], ![(0, 1), (3, 2), (3, 1), (2, 0)],
    ![(1, 3), (3, 0), (0, 3), (0, 2)], ![(2, 1), (1, 2), (1, 1), (0, 0)]] x.1 x.2

/-- The figure eight knot, as the closure of `σ₁σ₂⁻¹σ₁σ₂⁻¹`. -/
def figureEight : LinkDiagram where
  numCrossings := 4
  numFreeCircles := 0
  edge := ⟨figureEightEdge, figureEightEdge, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := ![true, false, true, false]
  edge_outgoing := by decide

/-- Two curls drawn apart. -/
def twoCurls : LinkDiagram where
  numCrossings := 2
  numFreeCircles := 0
  edge :=
    { toFun := fun x => (x.1, ![1, 0, 3, 2] x.2)
      invFun := fun x => (x.1, ![1, 0, 3, 2] x.2)
      left_inv := by rintro ⟨c, s⟩; fin_cases s <;> simp
      right_inv := by rintro ⟨c, s⟩; fin_cases s <;> simp }
  edge_edge := by rintro ⟨c, s⟩; fin_cases s <;> simp
  edge_ne := by rintro ⟨c, s⟩; fin_cases s <;> simp
  isPositive _ := true
  edge_outgoing := by rintro ⟨c, s⟩; fin_cases s <;> simp

/-- The slots that the edges of `kinkPair` join to those of each crossing. -/
def kinkPairEdge (x : Fin 2 × Fin 4) : Fin 2 × Fin 4 :=
  ![![(1, 3), (1, 0), (0, 3), (0, 2)], ![(0, 1), (1, 2), (1, 1), (0, 0)]] x.1 x.2

/-- An unknot with a positive and a negative kink, at both of which it passes under first. -/
def kinkPair : LinkDiagram where
  numCrossings := 2
  numFreeCircles := 0
  edge := ⟨kinkPairEdge, kinkPairEdge, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := ![true, false]
  edge_outgoing := by decide

/-- The virtual Hopf link: two circles that cross once. -/
def virtualHopfLink : LinkDiagram where
  numCrossings := 1
  numFreeCircles := 0
  edge :=
    { toFun := fun x => (x.1, x.2 + 2)
      invFun := fun x => (x.1, x.2 + 2)
      left_inv := by rintro ⟨c, s⟩; fin_cases s <;> simp
      right_inv := by rintro ⟨c, s⟩; fin_cases s <;> simp }
  edge_edge := by rintro ⟨c, s⟩; fin_cases s <;> simp
  edge_ne := by rintro ⟨c, s⟩; fin_cases s <;> simp
  isPositive _ := true
  edge_outgoing := by rintro ⟨c, s⟩; fin_cases s <;> simp

end Canon.LinkDiagram
