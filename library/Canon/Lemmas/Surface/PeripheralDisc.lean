/-
Loops around the punctures of a surface: they bound no disc, and a loop goes around one puncture
only.
-/
import Canon.Lemmas.Skein.Peripheral.TwoDiscs
import Canon.Surface.Curve
import Canon.Surface.PeripheralAround
import Canon.Surface.Punctured

/-!
# Discs around punctures

Let `ι` present `S` as a closed surface `Sbar` of genus `g` with `s` points removed.

* `Surface.IsPuncturedSurface.not_boundsDisk_of_ne_plane`,
  `Surface.IsPuncturedSurface.not_boundsDisk`: a loop around a puncture `v`, the boundary circle of
  an embedded closed disc of `Sbar` whose only puncture is `v`, bounds no disc in `S`: otherwise
  the two discs would cover `Sbar`, a sphere with the single puncture `v`.
* `Surface.IsPuncturedSurface.eq_of_isPeripheralLoopAround`: a curve is a loop around one puncture
  at most: two discs around different punctures with the same boundary circle would cover `Sbar`, a
  sphere with two punctures.
-/

open Set Topology

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {g s : ℕ} {ι : S → Sbar}

/-- On a punctured surface other than the sphere with one puncture, a loop around a puncture
bounds no disc. -/
theorem IsPuncturedSurface.not_boundsDisk_of_ne_plane (hS : IsPuncturedSurface ι g s)
    (hgs : ¬ (g = 0 ∧ s = 1)) {v : Sbar} {C : Set S}
    (hC : IsPeripheralLoopAround (range ι)ᶜ v (ι '' C)) : ¬ BoundsDisk C := by
  rintro ⟨f₀, hf₀, hf₀C⟩
  obtain ⟨-, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hC
  obtain ⟨hbar, hι, hfin, hcard⟩ := hS
  have hv : v ∈ range f ∩ (range ι)ᶜ := hfV ▸ mem_singleton v
  have hf' : IsEmbedding (ι ∘ f₀) := hι.isEmbedding.comp hf₀
  have hsub : range (ι ∘ f₀) ⊆ range ι := range_comp_subset_range f₀ ι
  have hC' : f '' {z | ‖(z : ℂ)‖ = 1} = (ι ∘ f₀) '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [hfC, image_comp, hf₀C]
  have hne : range f ≠ range (ι ∘ f₀) := fun h => hv.2 (hsub (h ▸ hv.1))
  obtain ⟨hg, huniv⟩ := hbar.eq_zero_and_union_eq_univ_of_discs hf hf' hC' hne
  refine hgs ⟨hg, ?_⟩
  have hV : (range ι)ᶜ = {v} := by
    rw [← hfV]
    refine (inter_eq_right.2 fun y hy => ?_).symm
    rcases (huniv ▸ mem_univ y : y ∈ range f ∪ range (ι ∘ f₀)) with h | h
    · exact h
    · exact absurd (hsub h) hy
  rw [← hcard, hV, ncard_singleton]

/-- On a punctured surface other than the sphere with at most two punctures, a loop around a
puncture bounds no disc. -/
theorem IsPuncturedSurface.not_boundsDisk (hS : IsPuncturedSurface ι g s)
    (hgs : ¬ (g = 0 ∧ s ≤ 2)) {v : Sbar} {C : Set S}
    (hC : IsPeripheralLoopAround (range ι)ᶜ v (ι '' C)) : ¬ BoundsDisk C :=
  hS.not_boundsDisk_of_ne_plane (fun h => hgs ⟨h.1, h.2.le.trans one_le_two⟩) hC

/-- On a punctured surface other than the sphere with at most two punctures, a curve is a loop
around at most one puncture. -/
theorem IsPuncturedSurface.eq_of_isPeripheralLoopAround (hS : IsPuncturedSurface ι g s)
    (hgs : ¬ (g = 0 ∧ s ≤ 2)) {u v : Sbar} {C : Set Sbar}
    (hu : IsPeripheralLoopAround (range ι)ᶜ u C) (hv : IsPeripheralLoopAround (range ι)ᶜ v C) :
    u = v := by
  by_contra huv
  obtain ⟨-, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hu
  obtain ⟨-, f', hf', hfC', hfV'⟩ := Surface.isPeripheralLoopAround_iff.1 hv
  obtain ⟨hbar, hι, hfin, hcard⟩ := hS
  have hu' : u ∈ range f ∩ (range ι)ᶜ := hfV ▸ mem_singleton u
  have hne : range f ≠ range f' := fun h => by
    have h1 : u ∈ range f' ∩ (range ι)ᶜ := ⟨h ▸ hu'.1, hu'.2⟩
    rw [hfV'] at h1
    exact huv h1
  obtain ⟨hg, huniv⟩ := hbar.eq_zero_and_union_eq_univ_of_discs hf hf' (hfC.trans hfC'.symm) hne
  refine hgs ⟨hg, ?_⟩
  have hV : (range ι)ᶜ ⊆ {u, v} := by
    intro y hy
    rcases (huniv ▸ mem_univ y : y ∈ range f ∪ range f') with h | h
    · exact Or.inl ((hfV ▸ (⟨h, hy⟩ : y ∈ range f ∩ (range ι)ᶜ) : y ∈ ({u} : Set Sbar)))
    · exact Or.inr ((hfV' ▸ (⟨h, hy⟩ : y ∈ range f' ∩ (range ι)ᶜ) : y ∈ ({v} : Set Sbar)))
  rw [← hcard]
  exact (ncard_le_ncard hV (toFinite _)).trans (ncard_pair huv).le

end Surface
