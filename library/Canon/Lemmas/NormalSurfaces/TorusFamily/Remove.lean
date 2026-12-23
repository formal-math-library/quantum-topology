/-
Leaving out a torus of a decomposition.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Band
import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic

/-!
# Leaving out a torus of a decomposition

Leaving out a torus `T` of a decomposition joins the pieces at the two sides of `T` along the
band at `T` and changes no other piece.  So the family without `T` is a decomposition when the
joined piece is Seifert fibred or atoroidal.

## Main results

* `NormalSurfaces.TorusFamily.isTorusDecomposition_sdiff_of_merged`.
-/

open scoped Manifold ContDiff
open Set Manifold3 Topology

namespace NormalSurfaces.TorusFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : Set M} {𝒯 : Set (Set M)}

/-- **A torus left out**: the family without a torus is a decomposition when the two pieces at the
torus together with the band between them are Seifert fibred or atoroidal. -/
theorem isTorusDecomposition_sdiff_of_merged [T2Space M] [LocallyConnectedSpace M]
    (h : IsTorusDecomposition I 𝒯) (hT : T ∈ 𝒯)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hpiece : ∀ x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      Nonempty (SeifertFibration
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)) ∨
        IsAtoroidal ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x))
    {b : ↥(⋃₀ 𝒯)} (hb : (b : M) ∈ T) {N : Set M}
    (hN : N = connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (b, 1)) ∪
      connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (b, -1)) ∪
        c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1})
    (hgood : Nonempty (SeifertFibration N) ∨ IsAtoroidal N) :
    IsTorusDecomposition I (𝒯 \ {T}) := by
  let Z : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hTc : IsClosed ((↑) ⁻¹' T : Set ↥(⋃₀ 𝒯)) :=
    (isCompact (isIncompressibleTorus_of_mem h hT)).isClosed.preimage continuous_subtype_val
  have hmem : ∀ x : ↥(⋃₀ 𝒯), (x : M) ∈ ⋃₀ (𝒯 \ {T}) ↔ (x : M) ∉ T := fun ⟨x, S, hS, hxS⟩ =>
    ⟨fun ⟨R, ⟨hR, hne⟩, hxR⟩ hxT => disjoint_left.1 (pairwiseDisjoint h hR hT hne) hxR hxT,
      fun hxT => ⟨S, ⟨hS, fun e => hxT (e ▸ hxS)⟩, hxS⟩⟩
  have hsub : ⋃₀ (𝒯 \ {T}) ⊆ ⋃₀ 𝒯 := sUnion_mono sdiff_subset
  let c' : ↥(⋃₀ (𝒯 \ {T})) × ℝ → M := fun p => c (inclusion hsub p.1, p.2)
  have himg : ∀ J : Set ℝ, c' '' {p | p.2 ∈ J} = c '' {p | (p.1 : M) ∉ T ∧ p.2 ∈ J} := fun J => by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(inclusion hsub p.1, p.2), ⟨(hmem _).1 p.1.2, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hpT, hp⟩, rfl⟩
      exact ⟨(⟨p.1, (hmem p.1).2 hpT⟩, p.2), hp, rfl⟩
  have hc' : IsOpenEmbedding c' := by
    have hι : IsOpenEmbedding (inclusion hsub) := ⟨IsEmbedding.inclusion hsub, ?_⟩
    · exact hc.comp (hι.prodMap (IsOpenEmbedding.id (X := ℝ)))
    rw [range_inclusion]
    exact (show {x : ↥(⋃₀ 𝒯) | (x : M) ∈ ⋃₀ (𝒯 \ {T})} = ((↑) ⁻¹' T)ᶜ from
      ext hmem) ▸ hTc.isOpen_compl
  have hcl' : IsClosed (c' '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    rw [himg]
    refine isClosed_image_of_subset_band hc hcl
      (IsClosed.inter ?_ (isClosed_Icc.preimage continuous_snd)) fun p hp => hp.2
    refine IsClosed.preimage
      (continuous_fst : Continuous (Prod.fst : ↥(⋃₀ 𝒯) × ℝ → ↥(⋃₀ 𝒯)))
      (t := {x | (x : M) ∉ T}) ?_
    rw [show {x : ↥(⋃₀ 𝒯) | (x : M) ∉ T} = (↑) ⁻¹' ⋃₀ (𝒯 \ {T}) from ext fun x => (hmem x).symm]
    exact ((finite h).sdiff.isCompact_sUnion fun S hS =>
      isCompact (isIncompressibleTorus_of_mem h hS.1)).isClosed.preimage continuous_subtype_val
  have hX : (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =
      Z ∪ c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} := by
    rw [himg]
    ext y
    constructor
    · intro hy
      by_cases hyZ : y ∈ Z
      · exact .inl hyZ
      · obtain ⟨p, hp, rfl⟩ := not_not.1 hyZ
        exact .inr ⟨p, ⟨by_contra fun e => hy ⟨p, ⟨e, hp⟩, rfl⟩, hp⟩, rfl⟩
    · rintro (hy | ⟨p, hp, rfl⟩) ⟨q, hq, e⟩
      · exact hy ⟨q, hq.2, e⟩
      · exact hq.1 (hc.injective e ▸ hp.1)
  have hconn : IsPreconnected ((↑) ⁻¹' T : Set ↥(⋃₀ 𝒯)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (subset_sUnion_of_mem hT)]
    exact (isConnected (isIncompressibleTorus_of_mem h hT)).isPreconnected
  have hkey := connectedComponentIn_union_band hc hcl hTc hconn hb
  refine isTorusDecomposition_of_subset h sdiff_subset hc' (fun x => h0 _) hcl' fun x hx => ?_
  rw [hX] at hx ⊢
  by_cases hband : c (b, 0) ∈ connectedComponentIn
      (Z ∪ c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1}) x
  · rw [connectedComponentIn_eq hband, hkey, ← hN]
    exact hgood
  rcases hx with hxZ | hxT
  swap
  · refine absurd ?_ hband
    have hxc : x ∈ connectedComponentIn (Z ∪ c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1})
        (c (b, 0)) := by
      rw [hkey]
      exact .inr hxT
    rw [← connectedComponentIn_eq hxc]
    exact mem_connectedComponentIn (.inr ⟨(b, 0), ⟨hb, by norm_num⟩, rfl⟩)
  by_cases hd : Disjoint (connectedComponentIn Z x)
      (c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Icc (-1 : ℝ) 1})
  · rw [connectedComponentIn_union_band_of_disjoint hc hcl hTc hxZ hd]
    exact hpiece x hxZ
  obtain ⟨_, hzx, p, ⟨hpT, hp⟩, rfl⟩ := not_disjoint_iff.1 hd
  refine absurd ?_ hband
  rw [connectedComponentIn_eq (connectedComponentIn_mono x subset_union_left hzx)]
  refine (((hconn.prod (convex_Icc (-1 : ℝ) 1).isPreconnected).image c
    hc.continuous.continuousOn).subset_connectedComponentIn ⟨p, ⟨hpT, hp⟩, rfl⟩ ?_)
    ⟨(b, 0), ⟨hb, by norm_num⟩, rfl⟩
  rintro _ ⟨q, ⟨hqT, hq⟩, rfl⟩
  by_cases hqZ : c q ∈ Z
  · exact .inl hqZ
  · obtain ⟨q', hq', e⟩ := not_not.1 hqZ
    exact .inr ⟨q, ⟨hqT, hc.injective e ▸ hq'⟩, rfl⟩

end NormalSurfaces.TorusFamily
