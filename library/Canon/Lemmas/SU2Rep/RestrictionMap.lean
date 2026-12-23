/-
Restriction of classes of representations is a continuous map.
-/
import Canon.Lemmas.SU2Rep.HomTopology
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The restriction map of representation spaces

Composition with a group homomorphism `f : Γ' →* Γ` is a continuous map from the representation
space of `Γ` to that of `Γ'`, and the relation of restriction is its graph.

* `SU2Rep.RepSpace.exists_restriction`: the map.
-/

open Matrix

namespace SU2Rep

attribute [local instance] homTopology

/-- `SU2Rep.RepSpace.IsRestriction` is the graph of the restriction map of representation spaces,
the continuous map that sends the class of `ρ` to the class of `ρ ∘ f`. -/
theorem RepSpace.exists_restriction {Γ Γ' : Type*} [Group Γ] [Group Γ'] (f : Γ' →* Γ) :
    ∃ r : C(RepSpace Γ, RepSpace Γ'), (∀ ρ, r (RepSpace.mk ρ) = RepSpace.mk (ρ.comp f)) ∧
      ∀ x y, RepSpace.IsRestriction f x y ↔ r x = y := by
  let r : RepSpace Γ → RepSpace Γ' := Quotient.map (fun ρ => ρ.comp f) fun _ _ ⟨g, h⟩ =>
    ⟨g, by rw [← h]; rfl⟩
  have hc : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp f :=
    isInducing_homTopology.continuous_iff.2 <| continuous_pi fun γ =>
      (continuous_apply (f γ)).comp isInducing_homTopology.continuous
  have hr : Continuous r := continuous_coinduced_dom.2 (continuous_coinduced_rng.comp hc)
  refine ⟨⟨r, hr⟩, fun _ => rfl, fun x y => ⟨fun ⟨_, hx, hy⟩ => hx ▸ hy, fun h => ?_⟩⟩
  obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
  exact ⟨ρ, rfl, h⟩

end SU2Rep
