/-
The traces embed the space of representations in `SU(2)`.
-/
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.SU2Rep.HomTopology
import Canon.SU2Rep.TraceCharts

/-!
# The topology of the `SU(2)`-representation space by traces

* `SU2Rep.RepSpace.isClosedEmbedding_trace`: the representation space has the coarsest topology
  for which the trace functions are continuous, and they separate its points.
-/

open Matrix Topology

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- **The topology of the representation space is that of the trace functions**: they embed it as a
closed subspace of the product of copies of the real line indexed by the group. -/
theorem RepSpace.isClosedEmbedding_trace :
    IsClosedEmbedding fun (x : RepSpace Γ) (γ : Γ) => RepSpace.trace γ x := by
  let _ := homTopology Γ
  obtain ⟨χ, hχ, hval⟩ := exists_isClosedEmbedding_character (Γ := Γ) isInducing_homTopology
    (conjSetoid Γ) fun _ _ => Iff.rfl
  have h : (fun (x : RepSpace Γ) (γ : Γ) => RepSpace.trace γ x) = χ := by
    funext x
    obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
    exact funext fun γ => (hval ρ γ).symm
  exact h ▸ hχ

end SU2Rep
