/-
Composition in a pseudogroup, read strictly.
-/
import Canon.Topology.Pseudogroup

/-!
# Composition in a pseudogroup, read strictly

A pseudogroup contains the composite of two of its members where it is defined.  It is enough to ask
this of two members whose composite is defined everywhere, the range of the first being the domain
of the second.

## Main results

* `Topology.exists_pseudogroup_members_eq_iff`: the collections of homeomorphisms between open
  subsets that are pseudogroups.
-/

open Set

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- A collection of homeomorphisms between open subsets is a pseudogroup exactly when it is closed
under restriction to open subsets, under inversion and under the composition of `g₂ : U → V` with
`g₁ : V → W`, and contains every homeomorphism that it contains locally. -/
theorem exists_pseudogroup_members_eq_iff (S : Set (OpenPartialHomeomorph X X)) :
    (∃ G : Pseudogroup X, G.members = S) ↔
      (∀ g ∈ S, ∀ W : Set X, IsOpen W → W ⊆ g.source → g.restr W ∈ S) ∧
      (∀ g₁ ∈ S, ∀ g₂ ∈ S, g₂.target = g₁.source → g₂.trans g₁ ∈ S) ∧
      (∀ g ∈ S, g.symm ∈ S) ∧
      (∀ (g : OpenPartialHomeomorph X X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) →
        g.source = ⋃₀ 𝒰 → (∀ U ∈ 𝒰, g.restr U ∈ S) → g ∈ S) ∧
      ∀ g ∈ S, ∀ g' : OpenPartialHomeomorph X X, g' ≈ g → g' ∈ S := by
  refine ⟨?_, fun ⟨hr, hc, hs, hl, he⟩ => ⟨⟨S, hr, fun g₁ h₁ g₂ h₂ => ?_, hs, hl, he⟩, rfl⟩⟩
  · rintro ⟨G, rfl⟩
    exact ⟨G.restr, fun g₁ h₁ g₂ h₂ _ => G.comp g₁ h₁ g₂ h₂, G.symm, G.locality, G.eqOnSource⟩
  have hW := (g₂.trans g₁).open_source
  have hV := g₂.open_target.inter g₁.open_source
  refine he _ (hc _ (hr g₁ h₁ _ hV inter_subset_right) _
    (hr g₂ h₂ _ hW (by simp)) ?_) _ ⟨?_, fun x _ => rfl⟩
  · ext y
    simp only [g₁.restr_source' _ hV]
    have : (g₂.restr (g₂.trans g₁).source).target =
      g₂.target ∩ g₂.symm ⁻¹' interior (g₂.trans g₁).source := rfl
    rw [this, hW.interior_eq, g₂.trans_source]
    constructor
    · rintro ⟨hy, -, hy'⟩
      have hy' : g₂ (g₂.symm y) ∈ g₁.source := hy'
      rw [g₂.right_inv hy] at hy'
      exact ⟨hy', hy, hy'⟩
    · rintro ⟨-, hy, hy'⟩
      exact ⟨hy, g₂.map_target hy, by rwa [mem_preimage, g₂.right_inv hy]⟩
  · rw [(g₂.restr _).trans_source, g₂.restr_source' _ hW, g₁.restr_source' _ hV]
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, hx⟩, hx.2, g₂.map_source hx.1, hx.2⟩, fun hx => hx.1.2⟩

end Topology
