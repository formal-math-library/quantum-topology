/-
Path connectedness is invariant under homotopy equivalence.
-/
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Connected.PathConnected

/-!
# Path connectedness and homotopy equivalences

A space that is homotopy equivalent to a path connected space is path connected
(`ContinuousMap.HomotopyEquiv.pathConnectedSpace`).
-/

namespace ContinuousMap.HomotopyEquiv

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- A space that is homotopy equivalent to a path connected space is path connected: a point is
joined to its image under the composite of the two maps by the homotopy to the identity, and two
such images are joined by the image of a path. -/
theorem pathConnectedSpace (h : ContinuousMap.HomotopyEquiv A B) [PathConnectedSpace B] :
    PathConnectedSpace A := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨H⟩ := h.left_inv
  have key : ∀ a : A, Joined (h.invFun (h.toFun a)) a := fun a =>
    ⟨{ toFun := fun t => H (t, a)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.apply_zero a
       target' := H.apply_one a }⟩
  refine ⟨⟨h.invFun b⟩, fun a a' => ?_⟩
  have hj : Joined (h.invFun (h.toFun a)) (h.invFun (h.toFun a')) :=
    ⟨(PathConnectedSpace.somePath (h.toFun a) (h.toFun a')).map h.invFun.continuous⟩
  exact (key a).symm.trans (hj.trans (key a'))

end ContinuousMap.HomotopyEquiv
