/-
The connected components of the product of a space with an interval.
-/
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Components of a product with a connected space

The connected components of the product of a space with a connected space are the products of its
components with that space.
-/

open Set Topology

namespace SimplePolyhedron

variable {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace I]
  [ConnectedSpace I]

/-- **Components of a product with a connected space.** -/
theorem exists_componentsEquiv (h : A × I ≃ₜ B) :
    ∃ F : ConnectedComponents A ≃ ConnectedComponents B,
      (∀ a t, ConnectedComponents.mk (h (a, t)) = F (ConnectedComponents.mk a)) ∧
        ∀ l, Nonempty ((ConnectedComponents.mk ⁻¹' {l} : Set A) × I ≃ₜ
          (ConnectedComponents.mk ⁻¹' {F l} : Set B)) := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty I)
  have hline : ∀ a t t',
      ConnectedComponents.mk (h (a, t)) = ConnectedComponents.mk (h (a, t')) := by
    intro a t t'
    have hc : Continuous fun t : I => h (a, t) := h.continuous.comp (by fun_prop)
    exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range hc).subset_connectedComponent
      ⟨t', rfl⟩ ⟨t, rfl⟩)
  have hf : Continuous fun a => ConnectedComponents.mk (h (a, t₀)) :=
    ConnectedComponents.continuous_coe.comp (h.continuous.comp (by fun_prop))
  have hbij : Function.Bijective hf.connectedComponentsLift := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨a', rfl⟩ := ConnectedComponents.surjective_coe y
      have hp : Continuous fun b => ConnectedComponents.mk (h.symm b).1 :=
        ConnectedComponents.continuous_coe.comp (continuous_fst.comp h.symm.continuous)
      have := congrArg hp.connectedComponentsLift hxy
      simpa only [Continuous.connectedComponentsLift_apply_coe, h.symm_apply_apply] using this
    · intro z
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe z
      obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective b
      exact ⟨ConnectedComponents.mk a, hline a _ _⟩
  have hF : ∀ a t, ConnectedComponents.mk (h (a, t)) =
      Equiv.ofBijective _ hbij (ConnectedComponents.mk a) := fun a t => hline a _ _
  refine ⟨_, hF, fun l => ⟨((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ I).symm).trans
    ((Homeomorph.Set.prod _ univ).symm.trans (h.subtype fun x => ?_))⟩⟩
  rw [mem_preimage, mem_singleton_iff, hF, (Equiv.ofBijective _ hbij).apply_eq_iff_eq]
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, mem_univ _⟩⟩

end SimplePolyhedron
