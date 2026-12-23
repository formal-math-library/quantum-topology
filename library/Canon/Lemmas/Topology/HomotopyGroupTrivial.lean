/-
Spaces with trivial homotopy groups.
-/
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Algebra.Module.Basic
import Canon.Lemmas.Topology.SumPathComponents

/-!
# Trivial homotopy groups

* `GenLoop.homotopic_of_module`: in a real topological vector space any two generalized loops
  at a point are homotopic, by the straight-line homotopy.
* `HomotopyGroup.subsingleton_of_module`, `HomotopyGroup.subsingleton_of_subsingleton`: the
  homotopy groups of a real topological vector space, and of a space with at most one point, have
  one element.
* `ZerothHomotopy.subsingleton_of_pathConnectedSpace`,
  `ZerothHomotopy.subsingleton_of_subsingleton`: a path connected space, and a space with at most
  one point, have at most one path component.
-/

open Topology Topology.Homotopy unitInterval

namespace GenLoop

/-- In a real topological vector space any two generalized loops at a point are homotopic
relative to the boundary of the cube, by the straight-line homotopy. -/
theorem homotopic_of_module {N E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {x : E} (p q : Ω^ N E x) : Homotopic p q :=
  ⟨{ toFun := fun ty => (1 - (ty.1 : ℝ)) • p ty.2 + (ty.1 : ℝ) • q ty.2
     continuous_toFun := by fun_prop
     map_zero_left := fun y => by simp
     map_one_left := fun y => by simp
     prop' := fun t y hy => by
       change (1 - (t : ℝ)) • p y + (t : ℝ) • q y = p y
       rw [GenLoop.boundary p y hy, GenLoop.boundary q y hy, ← add_smul, sub_add_cancel,
         one_smul] }⟩

end GenLoop

namespace HomotopyGroup

/-- The homotopy groups of a real topological vector space have one element. -/
theorem subsingleton_of_module (N : Type*) {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (x : E) :
    Subsingleton (HomotopyGroup N E x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (GenLoop.homotopic_of_module p q)⟩

/-- The homotopy groups of a space with at most one point have one element. -/
theorem subsingleton_of_subsingleton (N : Type*) {X : Type*} [TopologicalSpace X]
    [Subsingleton X] (x : X) : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    congrArg _ (GenLoop.ext p q fun _ => Subsingleton.elim _ _)⟩

end HomotopyGroup

namespace ZerothHomotopy

/-- A path connected space has exactly one path component. -/
theorem subsingleton_of_pathConnectedSpace (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] : Subsingleton (ZerothHomotopy X) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun x y =>
    Quotient.sound (PathConnectedSpace.joined x y)⟩

/-- A space with at most one point has at most one path component. -/
theorem subsingleton_of_subsingleton (X : Type*) [TopologicalSpace X] [Subsingleton X] :
    Subsingleton (ZerothHomotopy X) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by rw [Subsingleton.elim x y]⟩

end ZerothHomotopy
