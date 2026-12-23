/-
The chain of a node and the relation of a node from power sums.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.PowerSums
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Relations

/-!
# The chain of a node

The chain of a node consists of the node and the nodes containing it.  Its Chern series is the
product of `1 + t η` over the roots `η` of the chain, so the relation of a node is killed as soon
as the power sums of the roots of the chain of `low` are those of the chain of the node and fewer
extra classes than the rank.

* `HodgeRiemann.Configuration.chain`, `HodgeRiemann.Configuration.optChain`
* `HodgeRiemann.Configuration.map_nodeRelation_eq_zero_of_sum_pow_eq`
-/

open Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)

/-- The node and the nodes containing it. -/
def chain (r : Fin c.numNodes) : Finset (Fin c.numNodes) :=
  insert r (match _h : c.up r with
    | none => ∅
    | some s => chain s)
termination_by r.val
decreasing_by exact c.up_lt r s _h

/-- The chain of an optional node, empty for `none`. -/
def optChain (o : Option (Fin c.numNodes)) : Finset (Fin c.numNodes) :=
  o.elim ∅ c.chain

theorem chain_eq (r : Fin c.numNodes) : c.chain r = insert r (c.optChain (c.up r)) := by
  rw [chain]
  rcases hu : c.up r with _ | s <;> simp [optChain]

theorem le_of_mem_chain : ∀ r : Fin c.numNodes, ∀ a ∈ c.chain r, a ≤ r := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro a ha
    rw [chain_eq, mem_insert] at ha
    obtain rfl | ha := ha
    · exact le_rfl
    · rcases hu : c.up r with _ | s
      · simp [hu, optChain] at ha
      · rw [hu] at ha
        exact (ih s (c.up_lt r s hu) a ha).trans (c.up_lt r s hu).le

theorem lt_of_mem_optChain_up {r a : Fin c.numNodes} (ha : a ∈ c.optChain (c.up r)) : a < r := by
  rcases hu : c.up r with _ | s
  · simp [hu, optChain] at ha
  · rw [hu] at ha
    exact (c.le_of_mem_chain s a ha).trans_lt (c.up_lt r s hu)

theorem notMem_optChain_up (r : Fin c.numNodes) : r ∉ c.optChain (c.up r) :=
  fun h => (c.lt_of_mem_optChain_up h).false

theorem chernSeries_eq_prod : ∀ r : Fin c.numNodes, c.chernSeries r =
    ∏ a ∈ c.chain r, (1 + PowerSeries.C (c.nodeRoot a) * PowerSeries.X) := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rw [chernSeries_eq, chain_eq, prod_insert (c.notMem_optChain_up r), mul_comm]
    congr 1
    rcases hu : c.up r with _ | s
    · simp [optChernSeries, optChain]
    · exact ih s (c.up_lt r s hu)

theorem optChernSeries_eq_prod (o : Option (Fin c.numNodes)) : c.optChernSeries o =
    ∏ a ∈ c.optChain o, (1 + PowerSeries.C (c.nodeRoot a) * PowerSeries.X) := by
  cases o with
  | none => simp [optChernSeries, optChain]
  | some s => exact c.chernSeries_eq_prod s

/-- A ring map kills the relation of a node if the power sums of the roots of the chain of `low`
are those of the chain of the node and fewer extra classes than the rank. -/
theorem map_nodeRelation_eq_zero_of_sum_pow_eq {Q ι : Type*} [CommRing Q] [Algebra ℝ Q]
    (φ : MvPolynomial c.Gen ℝ →+* Q) (r : Fin c.numNodes) {s : Finset ι} (y : ι → Q)
    (hs : #(s) < c.nodeRank r)
    (h : ∀ n, 0 < n → ∑ a ∈ c.optChain (c.low r), φ (c.nodeRoot a) ^ n =
      ∑ a ∈ c.chain r, φ (c.nodeRoot a) ^ n + ∑ b ∈ s, y b ^ n) :
    φ (c.nodeRelation r) = 0 := by
  refine map_nodeRelation_eq_zero φ r y hs ?_
  have hmap : ∀ t : Finset (Fin c.numNodes), PowerSeries.map φ
      (∏ a ∈ t, (1 + PowerSeries.C (c.nodeRoot a) * PowerSeries.X)) =
      ∏ a ∈ t, (1 + PowerSeries.C (φ (c.nodeRoot a)) * PowerSeries.X) := fun t => by simp
  rw [optChernSeries_eq_prod, chernSeries_eq_prod, hmap, hmap]
  have key := prod_one_add_eq_of_sum_pow_eq (c.optChain (c.low r)) (fun a => φ (c.nodeRoot a))
    ((c.chain r).disjSum s) (Sum.elim (fun a => φ (c.nodeRoot a)) y) fun n hn => by
      simpa [Finset.sum_disjSum] using h n hn
  rwa [Finset.prod_disjSum] at key

end HodgeRiemann.Configuration
