/-
Further examples of oriented link diagrams.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Component
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum.Basic

/-!
# Further oriented diagrams

A few more oriented diagrams (split diagrams, the torus link of type `(2, 4)`, a chain of three
circles), and values for the variables of the components of a diagram, for use in tests of
invariants of oriented links.
-/

namespace LinkPoly

namespace Directed

open Diagram

/-- The unit `2` of `ZMod 101`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The unit `3` of `ZMod 101`. -/
def three : (ZMod 101)ˣ := ⟨3, 34, by decide, by decide⟩

/-- The unit `5` of `ZMod 101`. -/
def five : (ZMod 101)ˣ := ⟨5, 81, by decide, by decide⟩

/-- The unit `2` of the rational numbers. -/
def twoQ : ℚˣ := ⟨2, 1 / 2, by norm_num, by norm_num⟩

/-- The unit `3` of the rational numbers. -/
def threeQ : ℚˣ := ⟨3, 1 / 3, by norm_num, by norm_num⟩

/-- The unit `5` of the rational numbers. -/
def fiveQ : ℚˣ := ⟨5, 1 / 5, by norm_num, by norm_num⟩

/-- The arcs of two disjoint copies of the diagram of the unknot with one crossing. -/
def twoKinksEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 1)
  | (1, 1) => (1, 0)
  | (1, 2) => (1, 3)
  | (1, 3) => (1, 2)

instance : Fact (Diagram.IsPlanarPairing twoKinksEdge) := ⟨by decide⟩

/-- A split diagram of the unlink with two components: two disjoint curls. -/
def twoKinksDiagram : PD :=
  ⟨2, twoKinksEdge, by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- A direction of the two disjoint curls. -/
def twoKinks : twoKinksDiagram.Orientation :=
  ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun i => i.elim0⟩

/-- A split diagram of the unlink with two components: a curl and a circle without crossings. -/
def kinkLoopDiagram : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne, PD.overOfOdd (fun _ => true),
    PD.overOfOdd_rot _, 1⟩

/-- A direction of the curl with a circle. -/
def kinkLoop : kinkLoopDiagram.Orientation :=
  ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun _ => false⟩

/-- The arcs of the closure of the braid `σ₁⁴` on two strands, a diagram of the torus link of
type `(2, 4)`. -/
def torusEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (3, 1)
  | (0, 1) => (1, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (3, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 0)
  | (1, 2) => (2, 3)
  | (1, 3) => (0, 2)
  | (2, 0) => (1, 1)
  | (2, 1) => (3, 0)
  | (2, 2) => (3, 3)
  | (2, 3) => (1, 2)
  | (3, 0) => (2, 1)
  | (3, 1) => (0, 0)
  | (3, 2) => (0, 3)
  | (3, 3) => (2, 2)

instance : Fact (Diagram.IsPlanarPairing torusEdge) := ⟨by decide⟩

/-- The closure of the braid `σ₁⁴`: the torus link of type `(2, 4)`, with four crossings. -/
def torusDiagram : PD :=
  ⟨4, torusEdge, by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The direction of the closed braid `σ₁⁴`: all crossings are positive, and the linking number
of the two components is `2`. -/
def torus : torusDiagram.Orientation :=
  ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun i => i.elim0⟩

/-- The arcs of the closure of the braid `σ₁² σ₂²` on three strands, a chain of three circles. -/
def chainEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (3, 2)
  | (0, 1) => (1, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (1, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 3)
  | (1, 2) => (0, 3)
  | (1, 3) => (0, 2)
  | (2, 0) => (3, 1)
  | (2, 1) => (3, 0)
  | (2, 2) => (3, 3)
  | (2, 3) => (1, 1)
  | (3, 0) => (2, 1)
  | (3, 1) => (2, 0)
  | (3, 2) => (0, 0)
  | (3, 3) => (2, 2)

instance : Fact (Diagram.IsPlanarPairing chainEdge) := ⟨by decide⟩

/-- The closure of the braid `σ₁² σ₂²`: a chain of three circles, the middle one, which passes
through the dart `0` of the first crossing, linked once with each of the other two. -/
def chainDiagram : PD :=
  ⟨4, chainEdge, by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The direction of the closed braid `σ₁² σ₂²`: all crossings are positive. -/
def chain : chainDiagram.Orientation :=
  ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun i => i.elim0⟩

/-- Values in `ZMod 101` for the variables of the components of a diagram: `2` on the component
through the dart `d₀`, `3` on the component through `d₁` if it is another one, and `5` on all
other components. -/
def values (D : PD) (d₀ d₁ : D.Dart) (a : D.Component) : (ZMod 101)ˣ :=
  if a = D.componentOf d₀ then two else if a = D.componentOf d₁ then three else five

/-- Rational values for the variables of the components of a diagram: `2` on the component
through the dart `d₀`, `3` on the component through `d₁` if it is another one, and `5` on all
other components. -/
def valuesQ (D : PD) (d₀ d₁ : D.Dart) (a : D.Component) : ℚˣ :=
  if a = D.componentOf d₀ then twoQ else if a = D.componentOf d₁ then threeQ else fiveQ

end Directed

end LinkPoly
