/-
Interval bundles made of blocks glued along vertical rectangles.
-/
import Canon.Manifold3.ProductDisc
import Mathlib.Analysis.Complex.Circle

/-!
# Interval bundles made of blocks

A block is a product of a closed disc with the interval, with exactly its two ends in `P`.  Arcs on
the rims of the discs are given affinely in the angle and matched in pairs; the rectangles over
two matched arcs are glued by the identity of the arcs, the interval kept or turned, so that the
blocks are oriented coherently.  The rest of the rim is either marked, its lines in the boundary
of `X` and in the interior of the union, or unmarked, its lines in the frontier.

This is the form in which a normal interval bundle piece is handed to the construction of
spanning families of product discs: the rectangles are its meetings with the middle discs and the
product discs that are to be kept.

## Main definitions

* `SkeinStructure.Guts.PreBlocks`: the blocks and the pairs of arcs.
* `SkeinStructure.Guts.Blocks`: the same, the blocks oriented coherently.
* `SkeinStructure.Guts.Blocks.rectangle`: the rectangle over a pair.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The point of the rim of the closed disc of angle `θ`. -/
def anglePoint (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- The point of parameter `t` on the arc of the rim from the angle `a` to the angle `b`. -/
def rimArc (a b : ℝ) (t : I) : closedBall (0 : ℂ) 1 :=
  anglePoint (a + t * (b - a))

/-- The height `s`, kept or turned. -/
def turnHeight (f : Bool) (s : I) : I :=
  if f then unitInterval.symm s else s

/-- An arc of the rim is continuous. -/
theorem continuous_rimArc (a b : ℝ) : Continuous (rimArc a b) :=
  Continuous.subtype_mk (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))) _

/-- Turning twice keeps the height. -/
@[simp] theorem turnHeight_turnHeight (f : Bool) (s : I) : turnHeight f (turnHeight f s) = s := by
  cases f <;> simp [turnHeight]

/-- Turning the height is continuous. -/
theorem continuous_turnHeight (f : Bool) : Continuous (turnHeight f) := by
  cases f
  · exact continuous_id
  · exact unitInterval.continuous_symm

/-- The other arc of the pair of an arc. -/
def otherArc {k : ℕ} (j : Fin k × Bool) : Fin k × Bool :=
  (j.1, !j.2)

/-- The union `W` of `b` blocks glued along `k` pairs of vertical rectangles, the blocks oriented
at will. -/
structure PreBlocks {X : Type*} [TopologicalSpace X] (P W : Set X) (b k : ℕ) where
  /-- The blocks. -/
  block : Fin b → C(closedBall (0 : ℂ) 1 × I, X)
  /-- The block of an arc. -/
  owner : Fin k × Bool → Fin b
  /-- The angle of the first end of an arc. -/
  first : Fin k × Bool → ℝ
  /-- The angle of the last end of an arc. -/
  last : Fin k × Bool → ℝ
  /-- Whether a pair turns the interval over. -/
  flip : Fin k → Bool
  first_ne_last (j : Fin k × Bool) : first j ≠ last j
  abs_sub_lt (j : Fin k × Bool) : |last j - first j| < 2 * Real.pi
  disjoint_arcs : Pairwise fun j j' => owner j = owner j' →
    Disjoint (range (rimArc (first j) (last j))) (range (rimArc (first j') (last j')))
  glue (j : Fin k × Bool) (t s : I) :
    block (owner j) (rimArc (first j) (last j) t, s) =
      block (owner (otherArc j))
        (rimArc (first (otherArc j)) (last (otherArc j)) t, turnHeight (flip j.1) s)
  eq_of_block_eq (r r' : Fin b) (p p' : closedBall (0 : ℂ) 1 × I) (h : block r p = block r' p') :
    (r = r' ∧ p = p') ∨ ∃ j t, r = owner j ∧ p.1 = rimArc (first j) (last j) t ∧
      r' = owner (otherArc j) ∧ p'.1 = rimArc (first (otherArc j)) (last (otherArc j)) t ∧
      p'.2 = turnHeight (flip j.1) p.2
  iUnion_range : ⋃ r, range (block r) = W
  mem_iff (r : Fin b) (p : closedBall (0 : ℂ) 1 × I) : block r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  /-- The marked part of the rim of a block. -/
  marked : Fin b → Set (closedBall (0 : ℂ) 1)
  marked_subset (r : Fin b) : marked r ⊆ {z | ‖(z : ℂ)‖ = 1 ∧
    ∀ j, owner j = r → ∀ t : I, rimArc (first j) (last j) t = z → t = 0 ∨ t = 1}
  isClosed_marked (r : Fin b) : IsClosed (marked r)
  mem_interior (r : Fin b) (z : closedBall (0 : ℂ) 1) (s : I)
    (h : ‖(z : ℂ)‖ < 1 ∨ ∃ j t, owner j = r ∧ t ≠ 0 ∧ t ≠ 1 ∧
      rimArc (first j) (last j) t = z) : block r (z, s) ∈ interior W
  marked_mem (r : Fin b) (z : closedBall (0 : ℂ) 1) (hz : z ∈ marked r) (s : I) :
    block r (z, s) ∈ interior W ∩ TopManifold.boundary 3 X
  notMem_interior (r : Fin b) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1)
    (harc : ∀ j, owner j = r → ∀ t : I, rimArc (first j) (last j) t = z → t = 0 ∨ t = 1)
    (hm : z ∉ marked r) (s : I) : block r (z, s) ∉ interior W

/-- The union `W` of `b` blocks, oriented coherently, glued along `k` pairs of vertical
rectangles. -/
structure Blocks {X : Type*} [TopologicalSpace X] (P W : Set X) (b k : ℕ) extends
    PreBlocks P W b k where
  /-- The blocks are oriented coherently. -/
  orient (e : Fin k) :
    first (e, false) < last (e, false) ↔ (first (e, true) < last (e, true) ↔ flip e = true)

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- The arc `j` on the rim of its block. -/
def arc (j : Fin k × Bool) (t : I) : closedBall (0 : ℂ) 1 :=
  rimArc (B.first j) (B.last j) t

/-- The rim of a block outside the open arcs. -/
def freeRim (r : Fin b) : Set (closedBall (0 : ℂ) 1) :=
  {z | ‖(z : ℂ)‖ = 1 ∧ ∀ j, B.owner j = r → ∀ t, B.arc j t = z → t = 0 ∨ t = 1}

/-- The rectangle over a pair of arcs. -/
def rectangle (e : Fin k) : Set X :=
  range fun p : I × I => B.block (B.owner (e, false)) (B.arc (e, false) p.1, p.2)

end Blocks

end SkeinStructure.Guts

end
