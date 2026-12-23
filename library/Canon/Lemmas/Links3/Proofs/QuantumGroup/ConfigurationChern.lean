/-
The Chern series of the nodes of a configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Relations
import Canon.Published3.AlgebraicTopology.ChernRoots

/-!
# The Chern series of the nodes of a configuration

A node of a configuration is a subspace in a chain of subspaces, each of codimension one in the
next, up to the whole block.  The quotient of the block by the node then has one Chern root for each
node on the chain.  The series attached to the node is the total Chern class of the quotient.

## Main definition

* `Published3.Links.nodeChain`: the nodes on the chain of a node.

## Main results

* `Published3.Links.chernSeries_eq_chernSeries`: the series is the total Chern class with the roots
  of the nodes on the chain.
-/

open HodgeRiemann

namespace Published3.Links

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)

open Classical in
/-- The nodes on the chain of a node: the node itself and all nodes that contain it. -/
noncomputable def nodeChain (r : Fin c.numNodes) : Finset (Fin c.numNodes) :=
  {s | Relation.ReflTransGen (fun a b => c.up a = some b) r s}

variable {c}

/-- The nodes on the chain of a node come no later than the node. -/
theorem le_of_mem_nodeChain {r s : Fin c.numNodes} (h : s ∈ nodeChain c r) : s ≤ r := by
  replace h : Relation.ReflTransGen (fun a b => c.up a = some b) r s := by simpa [nodeChain] using h
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (c.up_lt _ _ hs).le.trans ih

/-- The chain of a node that lies in no other node is the node alone. -/
theorem nodeChain_of_none {r : Fin c.numNodes} (h : c.up r = none) : nodeChain c r = {r} := by
  ext s
  simp [nodeChain, Relation.ReflTransGen.cases_head_iff (a := r), h, eq_comm]

/-- The chain of a node that lies in another node is the chain of that node with one node more. -/
theorem nodeChain_of_some {r s : Fin c.numNodes} (h : c.up r = some s) : nodeChain c r =
    (nodeChain c s).cons r fun hr => (c.up_lt r s h).not_ge (le_of_mem_nodeChain hr) := by
  ext t
  simp [nodeChain, Relation.ReflTransGen.cases_head_iff (a := r), h, eq_comm]

/-- **The series of a node is the total Chern class** with the roots of the nodes on its chain. -/
theorem chernSeries_eq_chernSeries (r : Fin c.numNodes) :
    c.chernSeries r = chernSeries ((nodeChain c r).val.map c.nodeRoot) := by
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rw [Configuration.chernSeries_eq]
    rcases h : c.up r with _ | s
    · simp [nodeChain_of_none h, Configuration.optChernSeries, chernSeries]
    · rw [nodeChain_of_some h, Finset.cons_val, Multiset.map_cons, chernSeries, Multiset.map_cons,
        Multiset.prod_cons, mul_comm]
      exact congrArg _ (ih s (c.up_lt r s h))

end Published3.Links
