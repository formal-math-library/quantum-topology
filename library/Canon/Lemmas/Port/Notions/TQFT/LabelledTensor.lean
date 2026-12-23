import Canon.Lemmas.Port.Notions.TQFT.Labelling
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Sum
import Mathlib.GroupTheory.Perm.Sign

/-!
# Labelled tensors

For a space `M` with finitely many components and a module `A`, `labelledTensor k A M` consists of
the families, indexed by the numberings of the components, of elements of `A^⊗n` which differ by
the permutations relating the numberings. It is the state space that an algebra `A` attaches to
a closed one-manifold.

## Main definitions

* `labelledTensor k A M`: the module of compatible families.
* `labelledTensor.evalEquiv`: a family is determined by its value at any one labelling.
* `labelledTensor.mapHomeomorph`: transport along a homeomorphism.
* `labelledTensor.sumEquiv`: juxtaposition for a disjoint union.
* `labelledTensor.map`: the map induced by a linear map `A → B`.
* `labelledTensor.connectedEquiv`, `labelledTensor.emptyEquiv`: one component, no component.
-/

noncomputable section

open scoped TensorProduct

namespace Port.TQFT

universe u v v' v'' w w'

variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]
  {B : Type v'} [AddCommGroup B] [Module k B]
  (M : Type w) [TopologicalSpace M] {N : Type w'} [TopologicalSpace N]

section

end

variable {k A M}

namespace Labelling

variable (d : M ≃ₜ N)

/-- The bijection of components induced by a homeomorphism. -/
def componentsEquiv : ConnectedComponents M ≃ ConnectedComponents N where
  toFun := d.continuous.connectedComponentsMap
  invFun := d.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp [Continuous.connectedComponentsMap_mk]
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp [Continuous.connectedComponentsMap_mk]

lemma componentCount_eq (d : M ≃ₜ N) : componentCount M = componentCount N :=
  Nat.card_congr (componentsEquiv d)

end Labelling

namespace Labelling

/-- The components of a disjoint union are those of the first space and those of the second. -/
def sumComponentsEquiv (M : Type w) (N : Type w') [TopologicalSpace M] [TopologicalSpace N] :
    ConnectedComponents (M ⊕ N) ≃ ConnectedComponents M ⊕ ConnectedComponents N where
  toFun := Continuous.connectedComponentsLift
    (f := Sum.map ConnectedComponents.mk ConnectedComponents.mk)
    (ConnectedComponents.continuous_coe.sumMap ConnectedComponents.continuous_coe)
  invFun := Sum.elim continuous_inl.connectedComponentsMap continuous_inr.connectedComponentsMap
  left_inv c := by
    obtain ⟨x | x, rfl⟩ := ConnectedComponents.surjective_coe c <;>
      simp [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsLift_apply_coe]
  right_inv c := by
    rcases c with c | c <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c <;>
      simp [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsLift_apply_coe]

variable [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

instance : Finite (ConnectedComponents (M ⊕ N)) := Finite.of_equiv _ (sumComponentsEquiv M N).symm

lemma componentCount_sum (M : Type w) (N : Type w') [TopologicalSpace M] [TopologicalSpace N]
    [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)] :
    componentCount (M ⊕ N) = componentCount M + componentCount N :=
  (Nat.card_congr (sumComponentsEquiv M N)).trans Nat.card_sum

end Labelling

end Port.TQFT
