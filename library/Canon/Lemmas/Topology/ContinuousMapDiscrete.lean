/-
Continuous maps to a discrete space: finitely many on a compact locally connected space, and
the constants on a connected space.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Continuous maps to a discrete space

A continuous map to a discrete space is constant on every connected component.

## Main results

* `ContinuousMap.finite_of_compactSpace`: a compact, locally connected space has finitely many
  continuous maps to a finite discrete space.
* `ContinuousMap.natCard_of_connectedSpace`: a connected space has as many continuous maps to a
  discrete space as the space has points.
-/

namespace ContinuousMap

variable (A T : Type*) [TopologicalSpace A] [TopologicalSpace T] [DiscreteTopology T]

/-- A compact, locally connected space has finitely many continuous maps to a finite discrete
space. -/
theorem finite_of_compactSpace [CompactSpace A] [LocallyConnectedSpace A] [Finite T] :
    Finite C(A, T) := by
  have : Finite (ConnectedComponents A) := finite_of_compact_of_discrete
  refine Finite.of_injective (fun f : C(A, T) => f.continuous.connectedComponentsLift)
    fun f g h => ?_
  ext x
  have hf := congrFun f.continuous.connectedComponentsLift_comp_coe x
  have hg := congrFun g.continuous.connectedComponentsLift_comp_coe x
  simp only [Function.comp_apply] at hf hg
  rw [← hf, ← hg]
  exact congrFun h _

/-- The continuous maps from a connected space to a discrete space are the constant maps, so
they are as many as the points of the discrete space. -/
theorem natCard_of_connectedSpace [ConnectedSpace A] : Nat.card C(A, T) = Nat.card T := by
  refine (Nat.card_congr (Equiv.ofBijective (fun t : T => ContinuousMap.const A t)
    ⟨fun s t h => ?_, fun f => ?_⟩)).symm
  · obtain ⟨x⟩ := (inferInstance : Nonempty A)
    exact DFunLike.congr_fun h x
  · obtain ⟨x⟩ := (inferInstance : Nonempty A)
    exact ⟨f x, ContinuousMap.ext fun y =>
      PreconnectedSpace.constant inferInstance f.continuous⟩

end ContinuousMap
