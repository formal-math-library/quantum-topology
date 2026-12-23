/-
The components of a covering space of a simply connected space.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# The components of a covering space of a simply connected space

A covering of a simply connected and locally path-connected space is trivial: through every point of
the covering space goes a section, and its image is the connected component of the point.

## Main results

* `StatementNotions.ResolutionFlow.exists_section`: the section through a point.
-/

open Set

namespace StatementNotions.ResolutionFlow

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- **Coverings of simply connected spaces are trivial.**  Through every point of a covering space
of a simply connected and locally path-connected space goes a section, and its image is the
connected component of the point, which is open. -/
theorem exists_section [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (hp : IsCoveringMap p) (e : E) : ∃ σ : C(B, E), σ (p e) = e ∧ (∀ b, p (σ b) = b) ∧
      range σ = connectedComponent e ∧ IsOpen (connectedComponent e) := by
  obtain ⟨σ, ⟨h₁, h₂⟩, -⟩ := hp.existsUnique_continuousMap_lifts (.id B) (p e) e rfl
  have h₃ : ∀ b, p (σ b) = b := congrFun h₂
  have h₄ : range σ = {x | σ (p x) = x} := by
    ext x
    refine ⟨?_, fun h => ⟨p x, h⟩⟩
    rintro ⟨b, rfl⟩
    exact congrArg σ (h₃ b)
  have hc : Continuous fun x => σ (p x) := σ.continuous.comp hp.continuous
  have h₅ : p ∘ (fun x => σ (p x)) = p ∘ id := funext fun x => h₃ (p x)
  have h₆ : IsClosed (range σ) := h₄ ▸ hp.isSeparatedMap.isClosed_eqLocus hc continuous_id h₅
  have h₇ : IsOpen (range σ) :=
    h₄ ▸ hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hc continuous_id h₅
  have he : e ∈ range σ := ⟨_, h₁⟩
  have h₈ : range σ = connectedComponent e :=
    ((isPreconnected_range σ.continuous).subset_connectedComponent he).antisymm
      (IsClopen.connectedComponent_subset ⟨h₆, h₇⟩ he)
  exact ⟨σ, h₁, h₃, h₈, h₈ ▸ h₇⟩

end StatementNotions.ResolutionFlow
