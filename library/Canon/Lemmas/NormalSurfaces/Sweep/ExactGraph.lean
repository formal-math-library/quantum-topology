/-
Graphs on which cocycles are exact.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic

/-!
# Graphs with exact cocycles

A graph with a set of triples of vertices, its triangles, is exact mod 2 when every symmetric
function on edges with zero sum round each triangle is the sum of a function at the two ends.

## Main definitions

* `NormalSurfaces.IsExactGraph`: exactness mod 2 of a graph with triangles.
-/

namespace NormalSurfaces

variable {V : Type*}

/-- Every mod 2 function on the edges of the graph that is symmetric and has zero sum round each
triangle with its three sides in the graph is the sum of a function at the ends. -/
def IsExactGraph (G : SimpleGraph V) (Tri : V → V → V → Prop) : Prop :=
  ∀ z : V → V → ZMod 2, (∀ a b, z a b = z b a) →
    (∀ a b c, Tri a b c → G.Adj a b → G.Adj b c → G.Adj a c → z a b + z b c + z a c = 0) →
      ∃ f : V → ZMod 2, ∀ a b, G.Adj a b → z a b = f a + f b

/-- A function at the vertices is carried unchanged along a walk on whose edges it agrees. -/
theorem apply_eq_of_reachable {G : SimpleGraph V} {α : Type*} {f : V → α}
    (hf : ∀ a b, G.Adj a b → f a = f b) {x y : V} (h : G.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (hf _ _ hab).trans ih

/-- A graph without edges is exact. -/
theorem isExactGraph_of_forall_not_adj {G : SimpleGraph V} {Tri : V → V → V → Prop}
    (h : ∀ a b, ¬G.Adj a b) : IsExactGraph G Tri :=
  fun _ _ _ => ⟨fun _ => 0, fun a b hab => absurd hab (h a b)⟩

end NormalSurfaces
