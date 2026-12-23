/-
The smooth saddle of a crossing as the zero set of one pair of equations.
-/
import Canon.InstantonFloer.ResolutionCube
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle

/-!
# The smooth saddle of a crossing

The saddle of `SingularInstanton.crossingSaddle` is the product of a pair of arcs at early times and
that of another pair at late times.  The equations that give it in between hold at all times.

## Main results

* `Supplements.mem_crossingArcs_iff`: the arcs are those of the links of the example.
* `Supplements.crossingSaddle_eq`: the saddle is the zero set of one pair of equations.
-/

open SingularInstanton InstantonFloer.CubeExample

namespace Supplements

/-- In the ball the smooth arcs with the number `j` are the link `j` of the example. -/
theorem mem_crossingArcs_iff (j : ZMod 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) :
    p ∈ crossingArcs j ↔ p ∈ exampleSet j := by
  have h : crossingArcs j = Knot.saddleTurn j '' innerArcs := by
    ext p
    rw [mem_image_innerArcs]
    rfl
  rw [h, ← exampleSet_inter_closedBall]
  simp [hp]

/-- The smooth saddle is the zero set in the closed ball of one pair of equations, at all times. -/
theorem crossingSaddle_eq (j : ZMod 3) :
    crossingSaddle j = {x | ‖x.1‖ ≤ 1 ∧ turnEquation j (x.2, x.1) = 0} := by
  ext ⟨p, t⟩
  show (if t ≤ 1 / 8 then p ∈ crossingArcs j else if 7 / 8 ≤ t then p ∈ crossingArcs (j - 1)
    else ‖p‖ ≤ 1 ∧ turnEquation j (t, p) = 0) ↔ ‖p‖ ≤ 1 ∧ turnEquation j (t, p) = 0
  by_cases hp : ‖p‖ ≤ 1
  · have h : turnEquation j (t, p) = 0 ↔ (t, p) ∈ exampleSurface j :=
      (mem_exampleSurface_iff_inner j (by dsimp only; nlinarith [norm_nonneg p])).symm
    split_ifs with h1 h2
    · rw [h, mem_crossingArcs_iff _ hp, mem_exampleSurface_of_le j h1 p, and_iff_right hp]
    · rw [h, mem_crossingArcs_iff _ hp, mem_exampleSurface_of_ge j h2 p, and_iff_right hp]
    · rfl
  · have hn (k : ZMod 3) : p ∉ crossingArcs k := fun h => hp h.1
    simp [hp, hn]

end Supplements
