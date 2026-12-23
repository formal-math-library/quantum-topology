import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget

/-!
# Bicollars

The two sides of a bicollared subset, and local bicollars under open embeddings and unions.
-/

noncomputable section

open Set Topology

namespace Port

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

theorem IsTwoSided.isLocallyBicollared (h : IsTwoSided S) : IsLocallyBicollared S := by
  obtain ⟨c, hc, hc₀⟩ := h
  intro x
  exact ⟨univ, isOpen_univ, mem_univ x,
    c ∘ (Homeomorph.Set.univ S).prodCongr (Homeomorph.refl _),
    hc.comp (Homeomorph.isOpenEmbedding _), fun u => hc₀ u.1⟩

/-- Local bicollars push forward along open embeddings. -/
theorem IsLocallyBicollared.image (h : IsLocallyBicollared S) {f : M → N}
    (hf : IsOpenEmbedding f) : IsLocallyBicollared (f '' S) := by
  rintro ⟨_, x, hx, rfl⟩
  obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := h ⟨x, hx⟩
  let φ : S ≃ₜ f '' S := hf.isEmbedding.homeomorphImage S
  refine ⟨φ '' U, φ.isOpenMap _ hU, ⟨_, hxU, rfl⟩,
    f ∘ c ∘ (φ.image U).symm.prodCongr (Homeomorph.refl _),
    hf.comp (hc.comp (Homeomorph.isOpenEmbedding _)), fun u => ?_⟩
  obtain ⟨w, rfl⟩ := (φ.image U).surjective u
  simp only [Function.comp_apply, Homeomorph.coe_prodCongr, Prod.map_apply,
    Homeomorph.symm_apply_apply, Homeomorph.refl_apply, id_eq, hc₀]
  rfl

/-- A union of two disjoint closed, locally bicollared subsets is locally bicollared. -/
theorem IsLocallyBicollared.union {A B : Set M} (hA : IsLocallyBicollared A)
    (hB : IsLocallyBicollared B) (hcA : IsClosed A) (hcB : IsClosed B) (hd : Disjoint A B) :
    IsLocallyBicollared (A ∪ B) := by
  have key : ∀ {C D : Set M}, IsLocallyBicollared C → IsClosed D → Disjoint C D →
      ∀ T, T = C ∪ D → ∀ x : T, (x : M) ∈ C → ∃ U : Set T, IsOpen U ∧ x ∈ U ∧
        ∃ c : U × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ ∀ u : U, c (u, ⟨0, by simp⟩) = u.1 := by
    rintro C D hC hD hCD T rfl x hx
    obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := hC ⟨x, hx⟩
    have hi : IsOpenEmbedding (inclusion (subset_union_left : C ⊆ C ∪ D)) := by
      refine ⟨.inclusion _, ?_⟩
      rw [range_inclusion]
      have : {y : (C ∪ D : Set M) | (y : M) ∈ C} = Subtype.val ⁻¹' Dᶜ := by
        ext y
        exact ⟨fun h => disjoint_left.1 hCD h, fun h => y.2.resolve_right h⟩
      rw [this]
      exact hD.isOpen_compl.preimage continuous_subtype_val
    let ψ : U ≃ₜ inclusion (subset_union_left : C ⊆ C ∪ D) '' U :=
      hi.isEmbedding.homeomorphImage U
    refine ⟨_, hi.isOpenMap _ hU, ⟨_, hxU, rfl⟩, c ∘ ψ.symm.prodCongr (Homeomorph.refl _),
      hc.comp (Homeomorph.isOpenEmbedding _), fun u => ?_⟩
    obtain ⟨w, rfl⟩ := ψ.surjective u
    simp only [Function.comp_apply, Homeomorph.coe_prodCongr, Prod.map_apply,
      Homeomorph.symm_apply_apply, Homeomorph.refl_apply, id_eq, hc₀]
    rfl
  intro x
  rcases x.2 with hx | hx
  · exact key hA hcB hd _ rfl x hx
  · exact key hB hcA hd.symm _ (union_comm A B) x hx

end Port
