import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Small diagram codes

Standard diagrams as codes, for tests and examples: the curl, the Hopf link, the trefoil and the
figure eight as closed braids, two separate curls, and two codes of virtual diagrams.
-/

namespace Port.LinkDiagram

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

end Port.LinkDiagram
