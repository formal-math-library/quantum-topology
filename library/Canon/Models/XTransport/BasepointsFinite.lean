import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic

namespace XTransport

variable {M : Type*} [TopologicalSpace M]

/-- In a compact, locally connected space, a set with exactly one point in each connected
component is finite: the components are open and cover the space, so there are finitely many,
and sending a point of the set to its component is injective. -/
theorem finite_of_existsUnique_mem_connectedComponent [CompactSpace M] [LocallyConnectedSpace M]
    (B : Set M) (hB : ∀ m : M, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) : B.Finite := by
  have : DiscreteTopology (ConnectedComponents M) := inferInstance
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have hinj : Function.Injective (fun p : B => ConnectedComponents.mk (p : M)) := by
    intro p q hpq
    have hc : connectedComponent (p : M) = connectedComponent (q : M) :=
      ConnectedComponents.coe_eq_coe.mp hpq
    obtain ⟨z, -, hz⟩ := hB (p : M)
    have h1 : (p : M) = z := hz p ⟨p.2, mem_connectedComponent⟩
    have h2 : (q : M) = z := hz q ⟨q.2, hc ▸ mem_connectedComponent⟩
    exact Subtype.ext (h1.trans h2.symm)
  have : Finite B := Finite.of_injective _ hinj
  exact Set.toFinite B

/-- In a compact, locally connected `T1` space, a set with exactly one point in each connected
component is closed. -/
theorem isClosed_of_existsUnique_mem_connectedComponent [CompactSpace M]
    [LocallyConnectedSpace M] [T1Space M] (B : Set M)
    (hB : ∀ m : M, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) : IsClosed B :=
  (finite_of_existsUnique_mem_connectedComponent B hB).isClosed

end XTransport
