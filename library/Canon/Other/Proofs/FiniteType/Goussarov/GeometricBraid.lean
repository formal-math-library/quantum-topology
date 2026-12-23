import Canon.Other.Proofs.Braid.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Braids in space

A braid word is drawn in space as a set of smooth strands, each a graph over the height. The
letters occupy horizontal layers of equal thickness, the first one at the top; the two strands
that a letter moves change places while one passes in front of the other.
-/

noncomputable section

namespace Canon

namespace BraidWord

open Real (smoothTransition)

variable {n : ℕ}

/-- A smooth function that vanishes outside `(0, 1)`, lies in `[0, 1]` and is `1` at `1 / 2`. -/
def layerBump (u : ℝ) : ℝ := smoothTransition (2 * u) * smoothTransition (2 - 2 * u)

/-- The horizontal coordinate of the strand that starts at the top in position `p`, at depth `u`
below the top, one letter to each unit of depth. -/
def strandX : BraidWord n → Fin n → ℝ → ℝ
  | [], p, _ => (p : ℝ) + 1
  | l :: w, p, u =>
    let q := Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) p
    strandX w q (u - 1) + ((p : ℝ) - (q : ℝ)) * (1 - smoothTransition u)

/-- The coordinate towards the back of the strand that starts at the top in position `p`, at
depth `u`: in the layer of a letter `σ i` the strand from the top right passes in front. -/
def strandY : BraidWord n → Fin n → ℝ → ℝ
  | [], _, _ => 0
  | l :: w, p, u =>
    let q := Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) p
    strandY w q (u - 1) +
      (if p = BraidGroup.left l.1 then (if l.2 then 1 else -1)
        else if p = BraidGroup.right l.1 then (if l.2 then -1 else 1) else 0) * (layerBump u / 2)

/-- The strand of a word that starts at the top in position `p`, as a curve parametrised by its
height `z`. -/
def strand (w : BraidWord n) (p : Fin n) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[strandX w p (w.length * (1 - z)), strandY w p (w.length * (1 - z)), z]

/-- The geometric braid of a word: `n` smooth strands, each meeting every horizontal plane
between `z = 0` and `z = 1` once, which join the points `(p + 1, 0, 1)` to the points
`(p + 1, 0, 0)` according to the word.


-/
def geometricBraid (w : BraidWord n) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ p, strand w p '' Set.Icc 0 1

/-- The box `[0, n + 1] × [-1, 1] × [0, 1]` around the geometric braids on `n` strands; the strands
lie in its interior except for their end points on the top and bottom faces. -/
def box (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (n + 1) ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 2 ∈ Set.Icc (0 : ℝ) 1}

end BraidWord

end Canon
