/-
Cycles in an open set of a manifold are homologous to small smooth cycles there.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology
import Canon.Lemmas.StableMappingClass.Recon.Structures.CompactRetraction

/-!
# Small smooth cycles

A singular cycle of positive degree carried by an open set of a manifold is homologous to a
smooth cycle carried by the open set all whose simplices are small for a given open cover of it:
the compact image has a neighbourhood in the open set which is a smooth retract, and subdivision
keeps smooth simplices.

## Main results

* `StableMappingClass.Recon.exists_smooth_small_cycle`.
-/

open Set Filter Topology Function Finsupp SingularSubdivision TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {N n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin N)) M] [IsManifold (𝓡 N) ∞ M]

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin N)) M] [IsManifold (𝓡 N) ∞ M] in
/-- A chain carried by the range of an embedding is a push-forward. -/
theorem exists_push_eq {M' : Type u} [TopologicalSpace M'] {i : C(M', M)} (hi : IsEmbedding i)
    [Nonempty M'] {z : SChain M n} (hz : ∀ σ ∈ z.support, range σ ⊆ range i) :
    ∃ z' : SChain M' n, push i n z' = z := by
  classical
  have hlift : ∀ σ ∈ z.support, ∃ τ : C(Splx n, M'), i.comp τ = σ := fun σ hσ => by
    choose f hf using fun t => hz σ hσ (mem_range_self t)
    exact ⟨⟨f, hi.isInducing.continuous_iff.2 (σ.continuous.congr fun t => (hf t).symm)⟩,
      ContinuousMap.ext hf⟩
  choose τ hτ using hlift
  refine ⟨∑ σ ∈ z.support.attach, single (τ σ.1 σ.2) (z σ.1), ?_⟩
  conv_rhs => rw [← z.sum_single, Finsupp.sum, ← Finset.sum_attach]
  rw [map_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [push_single, hτ]

/-- **A cycle in an open set is homologous to a small smooth cycle there.** -/
theorem exists_smooth_small_cycle {O : Set M} (hO : IsOpen O) {𝒱 : Set (Set M)}
    (h𝒱 : ∀ x ∈ O, ∃ V ∈ 𝒱, V ∈ 𝓝 x) {z : SChain M (n + 1)} (hz : sbdry M n z = 0)
    (hzO : ∀ σ ∈ z.support, range σ ⊆ O) :
    ∃ c : SmoothSimplex (𝓡 N) M (n + 1) →₀ ℤ, chainBoundary n c = 0 ∧
      (∀ σ ∈ c.support, range σ.1 ⊆ O ∧ ∃ V ∈ 𝒱, range σ.1 ⊆ V) ∧
      ∃ w, sbdry M (n + 1) w = toSChain (n + 1) c - z := by
  classical
  by_cases hz0 : z = 0
  · exact ⟨0, map_zero _, fun σ hσ => absurd hσ (by simp), 0, by simp [hz0]⟩
  let O' : Opens M := ⟨O, hO⟩
  obtain ⟨σ₀, hσ₀⟩ := Finsupp.support_nonempty_iff.2 hz0
  let t₀ : Splx (n + 1) := vertices (n + 1) 0
  -- the compact image, in the open set
  let K : Set O' := ⋃ σ ∈ z.support, Subtype.val ⁻¹' range σ
  have hK : IsCompact K := z.support.isCompact_biUnion fun σ hσ =>
    IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
      refine (inter_eq_left.2 (hzO σ hσ)).symm ▸ isCompact_range σ.continuous)
  have hKne : K.Nonempty :=
    ⟨⟨σ₀ t₀, hzO σ₀ hσ₀ (mem_range_self t₀)⟩, mem_iUnion₂.2 ⟨σ₀, hσ₀, t₀, rfl⟩⟩
  obtain ⟨M', hKM', L, ι, U, r, hι, hU, hr, hmem, hrι⟩ :=
    exists_smooth_retraction_near_compact (n := N) hK hKne
  have : Nonempty M' := ⟨⟨_, hKM' hKne.some_mem⟩⟩
  have hinc : ContMDiff (𝓡 N) (𝓡 N) ∞ fun x : M' => x.1.1 :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  let i : C(M', M) := ⟨fun x => x.1.1, hinc.continuous⟩
  have hie : IsEmbedding i := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  obtain ⟨z', hz'⟩ := exists_push_eq hie (z := z) fun σ hσ => by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨⟨σ t, hzO σ hσ (mem_range_self t)⟩,
      hKM' (mem_iUnion₂.2 ⟨σ, hσ, t, rfl⟩)⟩, rfl⟩
  have hb' : sbdry M' n z' = 0 := by
    refine Finsupp.mapDomain_injective (f := fun σ : C(Splx n, M') => i.comp σ)
      (fun σ τ h => ContinuousMap.ext fun t => hie.injective (congrArg (fun f => f t) h)) ?_
    change push i n (sbdry M' n z') = push i n 0
    rw [push_sbdry, hz', hz, map_zero]
  obtain ⟨c', hc', w', hw'⟩ := exists_smooth_cycle_of_retraction hι hU hr hmem hrι hb'
  set T : SChain M (n + 1) := push i (n + 1) (toSChain (n + 1) c') with hT
  have hTs : T ∈ supported ℤ ℤ (smoothMaps (𝓡 N) M (n + 1)) := by
    rw [Finsupp.mem_supported]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    obtain ⟨U₁, g, hU₁, hsub, hg, hσg⟩ := toSChain_mem c' hσ
    exact ⟨U₁, fun x => i (g x), hU₁, hsub, hinc.comp_contMDiffOn hg,
      fun x => congrArg i (hσg x)⟩
  have hTb : sbdry M n T = 0 := by
    rw [hT, ← push_sbdry, sbdry_toSChain, hc', map_zero, map_zero]
  -- subdivide
  let K' : Set M := ⋃ τ ∈ T.support, range τ
  have hK' : IsClosed K' :=
    (T.support.isCompact_biUnion fun τ _ => isCompact_range τ.continuous).isClosed
  have hTK : SmallSupp ({K'} : Set (Set M)) T := fun τ hτ =>
    ⟨K', rfl, subset_biUnion_of_mem (u := fun τ : C(Splx (n + 1), M) => range τ) hτ⟩
  have hK'O : K' ⊆ O := by
    refine iUnion₂_subset fun τ hτ => ?_
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro _ ⟨t, rfl⟩
    exact (σ t).1.2
  let 𝒰 : Set (Set M) := {S | (∃ V ∈ 𝒱, S ⊆ V ∩ O) ∨ S ⊆ K'ᶜ}
  have h𝒰 : ⋃ S ∈ 𝒰, interior S = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ K'
    · obtain ⟨V, hV, hxV⟩ := h𝒱 x (hK'O hx)
      exact mem_iUnion₂.2 ⟨V ∩ O, Or.inl ⟨V, hV, subset_rfl⟩,
        mem_interior_iff_mem_nhds.2 (inter_mem hxV (hO.mem_nhds (hK'O hx)))⟩
    · exact mem_iUnion₂.2 ⟨K'ᶜ, Or.inr subset_rfl, by
        rw [hK'.isOpen_compl.interior_eq]
        exact hx⟩
  set z₁ := T - sbdry M (n + 1) (hop 𝒰 (n + 1) T) with hz₁
  have hsmall : SmallSupp 𝒰 z₁ := by
    have h := smallSupp_sub_hop h𝒰 T
    rwa [hTb, map_zero, sub_zero] at h
  have hK₁ : SmallSupp ({K'} : Set (Set M)) z₁ :=
    hTK.sub (hTK.map_hop.apply _ fun σ hσ => by
      rw [sbdry_single]
      exact smallSupp_sum _ _ fun j _ => (smallSupp_single (hσ.comp (face (n + 1) j)) 1).zsmul _)
  obtain ⟨T₀, hT₀⟩ := exists_toSChain_eq hTs
  obtain ⟨H, hH⟩ := exists_toSChain_eq (hop_mem_supported 𝒰 hTs)
  set c := T₀ - chainBoundary (n + 1) H with hcdef
  have hc : toSChain (n + 1) c = z₁ := by
    rw [hcdef, map_sub, ← sbdry_toSChain, hT₀, hH]
  refine ⟨c, toSChain_injective ?_, fun σ hσ => ?_, push i (n + 2) w' -
    hop 𝒰 (n + 1) T, ?_⟩
  · rw [← sbdry_toSChain, hc, hz₁, map_sub, hTb, sbdry_sbdry, sub_zero, map_zero]
  · have hinj : Injective fun σ : SmoothSimplex (𝓡 N) M (n + 1) =>
        (⟨σ.1, σ.continuous⟩ : C(Splx (n + 1), M)) :=
      fun _ _ h => Subtype.ext (congrArg (fun f : C(Splx (n + 1), M) => ⇑f) h)
    have hmem : (⟨σ.1, σ.continuous⟩ : C(Splx (n + 1), M)) ∈ z₁.support := by
      rw [← hc, show toSChain (n + 1) c = Finsupp.mapDomain _ c from rfl, Finsupp.mem_support_iff,
        Finsupp.mapDomain_apply hinj]
      exact Finsupp.mem_support_iff.1 hσ
    obtain ⟨_, rfl, hσK⟩ := hK₁ _ hmem
    obtain ⟨S, hS, hσS⟩ := hsmall _ hmem
    refine ⟨fun x hx => hK'O (hσK hx), ?_⟩
    rcases hS with ⟨V, hV, hSV⟩ | hSK
    · exact ⟨V, hV, fun x hx => (hSV (hσS hx)).1⟩
    · exact absurd (hσK (mem_range_self t₀)) (hSK (hσS (mem_range_self t₀)))
  · rw [map_sub, ← push_sbdry, hw', map_sub, hz', ← hT, hc, hz₁]
    abel

end StableMappingClass.Recon
