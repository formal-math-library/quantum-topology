import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Splittings from actions on trees

If a group acts on a tree without inverting an edge and some element fixes no vertex, then the
group is an amalgam with proper inclusions or an HNN extension over the stabiliser of an edge.
The proof chooses an edge `ab` that some element translates coherently, cuts the tree along the
orbit of that edge and plays ping-pong with the two sides of each translate of the edge.
-/

open Monoid

namespace Port.TreeSplitting

universe u v

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}

/-- The side of `u` when the edge `uv` is removed from the graph. -/
def half (T : SimpleGraph V) (u v : V) : Set V :=
  {x | (T.deleteEdges {s(u, v)}).Reachable u x}

theorem self_mem_half (u v : V) : u ∈ half T u v := SimpleGraph.Reachable.refl u

theorem half_step {u v x y : V} (hx : x ∈ half T u v) (h : T.Adj x y)
    (hne : s(x, y) ≠ s(u, v)) : y ∈ half T u v :=
  hx.trans (SimpleGraph.Adj.reachable (by simp [SimpleGraph.deleteEdges_adj, h, hne]))

theorem right_notMem_half (hT : T.IsTree) {u v : V} (h : T.Adj u v) : v ∉ half T u v :=
  SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.2 h)

theorem notMem_half_symm (hT : T.IsTree) {u v x : V} (h : T.Adj u v) (hx : x ∈ half T u v) :
    x ∉ half T v u := fun hx' => by
  refine right_notMem_half hT h (hx.trans ?_)
  simpa [half, Sym2.eq_swap] using hx'.symm

/-- A walk from the near side of an edge that misses the far end stays on the near side. -/
theorem walk_mem_half {u v x y : V} (p : T.Walk x y) (hp : v ∉ p.support)
    (hx : x ∈ half T u v) : y ∈ half T u v := by
  induction p with
  | nil => exact hx
  | @cons x y z h p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
    refine ih hp.2 (half_step hx h fun he => ?_)
    rcases Sym2.eq_iff.1 he with ⟨-, hy⟩ | ⟨hxv, -⟩
    · exact hp.2 (hy ▸ p.start_mem_support)
    · exact hp.1 hxv.symm

/-- The action respects adjacency. -/
def PreservesAdj (G : Type u) [Group G] [MulAction G V] (T : SimpleGraph V) : Prop :=
  ∀ (g : G) ⦃x y : V⦄, T.Adj x y → T.Adj (g • x) (g • y)

/-- No element exchanges the ends of an edge. -/
def NoInversion (G : Type u) [Group G] [MulAction G V] (T : SimpleGraph V) : Prop :=
  ∀ (g : G) ⦃x y : V⦄, T.Adj x y → g • x = y → g • y ≠ x

/-! ### Cutting along the orbit of one edge -/

variable (G T) in
/-- The graph that is left when all translates of the edge `ab` are removed. -/
def cut (a b : V) : SimpleGraph V :=
  T.deleteEdges (Set.range fun g : G => s(g • a, g • b))

section Cut

/-! ### The amalgam and the HNN extension -/

end Cut

end Port.TreeSplitting
