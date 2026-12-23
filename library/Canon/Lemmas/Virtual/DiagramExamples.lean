/-
Examples of oriented virtual link diagrams.
-/
import Canon.Virtual.OrientedDiagram
import Mathlib.Data.Fin.VecNotation

/-!
# Examples of virtual link diagrams

Closures of short virtual braids.  At a crossing of a braid, running upwards, the darts `0`, `1`,
`2`, `3` point to the upper right, upper left, lower left and lower right; the strands leave at
`0` and `1`.  The crossing `σ` has the strand through `0` and `2` over and is positive, and `σ⁻¹`
has the other strand over.
-/

namespace Virtual.Witnesses

open Diagram

/-- The gluing of darts given by a list of partners, the dart `(c, i)` being number `4 c + i`. -/
def gluing {n : ℕ} (l : List ℕ) (d : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  if h : l.getD (4 * d.1.val + d.2.val) 0 / 4 < n then
    (⟨_, h⟩, (l.getD (4 * d.1.val + d.2.val) 0 : ℕ))
  else d

/-- Whether a strand of a braid leaves at a dart: it does at the darts `0` and `1`. -/
def upwards {n : ℕ} (d : Fin n × ZMod 4) : Bool := decide (d.2 = 0 ∨ d.2 = 1)

instance : Fact (IsPlanarPairing (gluing (n := 1) [3, 2, 1, 0])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of the braid `σ₁`: a circle with a positive curl. -/
def kinkPositive : OrientedDiagram where
  code :=
    { numCrossings := 1
      edge := gluing [3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of the braid `σ₁⁻¹`: a circle with a negative curl. -/
def kinkNegative : OrientedDiagram where
  code :=
    { numCrossings := 1
      edge := gluing [3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of the virtual braid `v₁`: a circle with a virtual curl. -/
def kinkVirtual : OrientedDiagram where
  code :=
    { numCrossings := 1
      edge := gluing [3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 2) [7, 6, 5, 4, 3, 2, 1, 0])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁²`: the positive Hopf link. -/
def hopf : OrientedDiagram where
  code :=
    { numCrossings := 2
      edge := gluing [7, 6, 5, 4, 3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁ σ₁⁻¹`: two circles, one pushed over the other. -/
def bigon : OrientedDiagram where
  code :=
    { numCrossings := 2
      edge := gluing [7, 6, 5, 4, 3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, true]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `v₁²`: two circles with two virtual crossings. -/
def bigonVirtual : OrientedDiagram where
  code :=
    { numCrossings := 2
      edge := gluing [7, 6, 5, 4, 3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁ v₁`: the virtual Hopf link with a positive crossing. -/
def mixedBigon : OrientedDiagram where
  code :=
    { numCrossings := 2
      edge := gluing [7, 6, 5, 4, 3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁⁻¹ v₁`: the virtual Hopf link. -/
def _root_.Virtual.virtualHopf : OrientedDiagram where
  code :=
    { numCrossings := 2
      edge := gluing [7, 6, 5, 4, 3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 3) [7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁ σ₁⁻¹ v₁`: the unknot on a torus, needlessly. -/
def curledBigon : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁³`: the trefoil of writhe 3. -/
def trefoil : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁² v₁`: the virtual trefoil. -/
def virtualTrefoil : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 5)
    [7, 6, 17, 16, 11, 10, 1, 0, 15, 14, 5, 4, 19, 18, 9, 8, 3, 2, 13, 12])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁² v₁ σ₁⁻¹ v₁`: the virtualised trefoil. -/
def virtualisedTrefoil : OrientedDiagram where
  code :=
    { numCrossings := 5
      edge := gluing [7, 6, 17, 16, 11, 10, 1, 0, 15, 14, 5, 4, 19, 18, 9, 8, 3, 2, 13, 12]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, true, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 6)
    [7, 6, 9, 21, 11, 10, 1, 0, 14, 2, 5, 4, 19, 18, 8, 20, 23, 22, 13, 12, 15, 3, 17, 16]))
    :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁ v₁ σ₁⁻¹ σ₂ v₂ σ₂⁻¹`: the knot of Kishino. -/
def kishino : OrientedDiagram where
  code :=
    { numCrossings := 6
      edge := gluing
          [7, 6, 9, 21, 11, 10, 1, 0, 14, 2, 5, 4, 19, 18, 8, 20, 23, 22, 13, 12, 15, 3, 17, 16]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, true, false, false, true]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, false, false, true, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 3) [6, 10, 9, 8, 7, 11, 0, 4, 3, 2, 1, 5])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁ σ₂ σ₁`. -/
def triangleBefore : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [6, 10, 9, 8, 7, 11, 0, 4, 3, 2, 1, 5]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 3) [11, 7, 9, 8, 10, 6, 5, 1, 3, 2, 4, 0])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₂ σ₁ σ₂`. -/
def triangleAfter : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [11, 7, 9, 8, 10, 6, 5, 1, 3, 2, 4, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁ σ₂⁻¹ σ₁`, whose triangle has no top strand. -/
def cyclicBefore : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [6, 10, 9, 8, 7, 11, 0, 4, 3, 2, 1, 5]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₂ σ₁⁻¹ σ₂`. -/
def cyclicAfter : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [11, 7, 9, 8, 10, 6, 5, 1, 3, 2, 4, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `v₁ v₂ v₁`. -/
def virtualTriangleBefore : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [6, 10, 9, 8, 7, 11, 0, 4, 3, 2, 1, 5]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `v₂ v₁ v₂`. -/
def virtualTriangleAfter : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [11, 7, 9, 8, 10, 6, 5, 1, 3, 2, 4, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `v₁ v₂ σ₁`. -/
def mixedBefore : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [6, 10, 9, 8, 7, 11, 0, 4, 3, 2, 1, 5]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true, true, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₂ v₁ v₂`. -/
def mixedAfter : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [11, 7, 9, 8, 10, 6, 5, 1, 3, 2, 4, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `v₁ σ₂ σ₁`. -/
def forbiddenBefore : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [6, 10, 9, 8, 7, 11, 0, 4, 3, 2, 1, 5]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₂ σ₁ v₂`. -/
def forbiddenAfter : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [11, 7, 9, 8, 10, 6, 5, 1, 3, 2, 4, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- `m` circles without crossings. -/
def circles (m : ℕ) : OrientedDiagram where
  code :=
    { numCrossings := 0
      edge := id
      edge_edge := fun _ => rfl
      edge_ne := fun d => d.1.elim0
      isOver := fun d => d.1.elim0
      isOver_rot := fun c => c.elim0
      loops := m }
  isVirtual := Fin.elim0
  oddOver_of_isVirtual := fun c => c.elim0
  orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 2) [4, 7, 6, 5, 0, 3, 2, 1])) :=
  ⟨by decide +kernel⟩

/-- The same picture with the labels at the virtual crossing turned by a quarter: the strand that
had the darts `0` and `2` there now has the darts `1` and `3`. -/
def virtualHopfTurned : OrientedDiagram where
  code :=
    { numCrossings := 2
      edge := gluing [4, 7, 6, 5, 0, 3, 2, 1]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true]
  orientation := ⟨fun d => ([0, 1, 5, 6] : List ℕ).contains (4 * d.1.val + d.2.val),
    by decide +kernel, by decide +kernel, fun _ => true⟩

/-- The Hopf link with one of its circles reversed: the closure of `σ₁²` with the directions that
leave the first crossing at `0`, `3` and the second at `1`, `2`. -/
def hopfReversed : OrientedDiagram where
  code := hopf.code
  isVirtual := hopf.isVirtual
  orientation :=
    ⟨fun d => decide ((d.1.val = 0 ∧ (d.2 = 0 ∨ d.2 = 3)) ∨ (d.1.val = 1 ∧ (d.2 = 1 ∨ d.2 = 2))),
      by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁⁻³`: the left-handed trefoil. -/
def trefoilLeft : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, true, true]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 4)
    [7, 6, 13, 12, 11, 10, 1, 0, 15, 14, 5, 4, 3, 2, 9, 8])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁³ v₁`: a virtual torus link of two components. -/
def virtualTorus : OrientedDiagram where
  code :=
    { numCrossings := 4
      edge := gluing [7, 6, 13, 12, 11, 10, 1, 0, 15, 14, 5, 4, 3, 2, 9, 8]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the same closure with one of its two components reversed. -/
def virtualTorusReversed : OrientedDiagram where
  code :=
    { numCrossings := 4
      edge := gluing [7, 6, 13, 12, 11, 10, 1, 0, 15, 14, 5, 4, 3, 2, 9, 8]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false, true]
  orientation := ⟨fun d => ([1, 2, 4, 7, 9, 10, 12, 15] : List ℕ).contains (4 * d.1.val + d.2.val),
    by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 3) [7, 11, 10, 4, 3, 9, 8, 0, 6, 5, 2, 1])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the trefoil with its crossings renumbered and the labels of their darts
turned. -/
def trefoilRelabelled : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [7, 11, 10, 4, 3, 9, 8, 0, 6, 5, 2, 1]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false]
  orientation := ⟨fun d => ([0, 3, 5, 6, 10, 11] : List ℕ).contains (4 * d.1.val + d.2.val),
    by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the virtual trefoil with its crossings renumbered and the labels of their
darts turned. -/
def virtualTrefoilRelabelled : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [7, 11, 10, 4, 3, 9, 8, 0, 6, 5, 2, 1]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, true, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true, false, false]
  orientation := ⟨fun d => ([0, 3, 5, 6, 10, 11] : List ℕ).contains (4 * d.1.val + d.2.val),
    by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 4)
    [7, 6, 9, 13, 11, 10, 1, 0, 14, 2, 5, 4, 15, 3, 8, 12])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁³ σ₂⁻¹`: the trefoil with a negative curl. -/
def curledTrefoil : OrientedDiagram where
  code :=
    { numCrossings := 4
      edge := gluing [7, 6, 9, 13, 11, 10, 1, 0, 14, 2, 5, 4, 15, 3, 8, 12]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, true]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁³ v₂`: the trefoil with a virtual curl. -/
def virtuallyCurledTrefoil : OrientedDiagram where
  code :=
    { numCrossings := 4
      edge := gluing [7, 6, 9, 13, 11, 10, 1, 0, 14, 2, 5, 4, 15, 3, 8, 12]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 5)
    [7, 6, 17, 16, 11, 10, 1, 0, 15, 14, 5, 4, 19, 18, 9, 8, 3, 2, 13, 12])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₁² v₁ σ₁ σ₁⁻¹`: the virtual trefoil with one strand pushed
over another. -/
def pushedVirtualTrefoil : OrientedDiagram where
  code :=
    { numCrossings := 5
      edge := gluing [7, 6, 17, 16, 11, 10, 1, 0, 15, 14, 5, 4, 19, 18, 9, 8, 3, 2, 13, 12]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false, true]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, true, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁² v₁³`: the virtual trefoil with two more virtual
crossings. -/
def crossedVirtualTrefoil : OrientedDiagram where
  code :=
    { numCrossings := 5
      edge := gluing [7, 6, 17, 16, 11, 10, 1, 0, 15, 14, 5, 4, 19, 18, 9, 8, 3, 2, 13, 12]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, true, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 5)
    [6, 10, 17, 16, 15, 11, 0, 12, 14, 18, 1, 5, 7, 19, 8, 4, 3, 2, 9, 13])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `v₁ v₂ σ₁ v₂ v₁`: a strand takes a detour round a crossing. -/
def detour : OrientedDiagram where
  code :=
    { numCrossings := 5
      edge := gluing [6, 10, 17, 16, 15, 11, 0, 12, 14, 18, 1, 5, 7, 19, 8, 4, 3, 2, 9, 13]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![true, true, false, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 5)
    [11, 7, 16, 12, 10, 18, 17, 1, 15, 14, 4, 0, 3, 19, 9, 8, 2, 6, 5, 13])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₂ v₁ v₂ v₂ v₁`: the detour moved past the crossing. -/
def detourFlipped : OrientedDiagram where
  code :=
    { numCrossings := 5
      edge := gluing [11, 7, 16, 12, 10, 18, 17, 1, 15, 14, 4, 0, 3, 19, 9, 8, 2, 6, 5, 13]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, true, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 3) [3, 7, 8, 0, 11, 10, 9, 1, 2, 6, 5, 4])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₂ v₁ v₁`: half of the detour undone. -/
def detourHalf : OrientedDiagram where
  code :=
    { numCrossings := 3
      edge := gluing [3, 7, 8, 0, 11, 10, 9, 1, 2, 6, 5, 4]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 1) [3, 2, 1, 0])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: the closure of `σ₂` on three strands: a positive curl beside a circle. -/
def detourDone : OrientedDiagram where
  code :=
    { numCrossings := 1
      edge := gluing [3, 2, 1, 0]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 1 }
  isVirtual := ![false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

instance : Fact (IsPlanarPairing (gluing (n := 2) [6, 5, 3, 2, 7, 1, 0, 4])) :=
  ⟨by decide +kernel⟩

/-- A virtual diagram: a circle with a finger of itself pushed over the opposite side, the two
strands at the tip running in opposite directions. -/
def fingerCircle : OrientedDiagram where
  code :=
    { numCrossings := 2
      edge := gluing [6, 5, 3, 2, 7, 1, 0, 4]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, true]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false]
  orientation := ⟨fun d => ![![false, true, true, false], ![false, false, true, true]] d.1 d.2,
    by decide +kernel, by decide +kernel, fun _ => true⟩

/-- A virtual diagram: the closure of `σ₁³ σ₂`: the trefoil with a positive curl. -/
def positivelyCurledTrefoil : OrientedDiagram where
  code :=
    { numCrossings := 4
      edge := gluing [7, 6, 9, 13, 11, 10, 1, 0, 14, 2, 5, 4, 15, 3, 8, 12]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false, false]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- The closure of `σ₁ σ₂ σ₁` with the component through the middle reversed: the sides of the
triangle follow one another round it, as they never do in a braid. -/
def coherentTriangleBefore : OrientedDiagram where
  code := triangleBefore.code
  isVirtual := triangleBefore.isVirtual
  orientation := ⟨fun d => ([0, 3, 4, 5, 9, 10] : List ℕ).contains (4 * d.1.val + d.2.val),
    by decide +kernel, by decide +kernel, fun _ => true⟩

/-- The closure of `σ₂ σ₁ σ₂` with the component through the middle reversed. -/
def coherentTriangleAfter : OrientedDiagram where
  code := triangleAfter.code
  isVirtual := triangleAfter.isVirtual
  orientation := ⟨fun d => ([1, 2, 4, 5, 8, 11] : List ℕ).contains (4 * d.1.val + d.2.val),
    by decide +kernel, by decide +kernel, fun _ => true⟩

/-- The same diagram with all its curves reversed. -/
def reversed (X : OrientedDiagram) : OrientedDiagram where
  code := X.code
  isVirtual := X.isVirtual
  oddOver_of_isVirtual := X.oddOver_of_isVirtual
  orientation :=
    ⟨fun d => !X.orientation.out d, fun d => by rw [X.orientation.out_edge],
      fun d => by rw [X.orientation.out_opp], fun i => !X.orientation.loopDir i⟩

end Virtual.Witnesses
