/-
The compactified space of configurations is compact.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Compactness
import Canon.Lemmas.Manifold.CompactConfigurations.Points
import Canon.Lemmas.Manifold.CornerGluing.Maps

/-!
# The compactified space of configurations is compact

## Main results

* `Manifold.CompactConfigurations.compactSpace`: for a compact three-manifold.
-/

open Set Filter TopologicalSpace Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- A continuous map on a regular space is proper if the ultrafilters of a dense set converge when
their images do. -/
theorem isProperMap_of_forall_ultrafilter {X Y : Type*} [TopologicalSpace X] [RegularSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {D : Set X} (hD : Dense D)
    (h : ∀ (𝓕 : Ultrafilter X) (y : Y), D ∈ 𝓕 → ↑(𝓕.map f) ≤ 𝓝 y → ∃ x, (𝓕 : Filter X) ≤ 𝓝 x) :
    IsProperMap f := by
  refine isProperMap_iff_ultrafilter_of_t2.2 ⟨hf, fun 𝓖 y hy => ?_⟩
  let 𝓗 : Filter X :=
    { sets := {U | interior U ∈ 𝓖}
      univ_sets := by
        rw [mem_ofPred_eq, interior_univ]
        exact univ_mem
      sets_of_superset := fun h1 h2 => mem_of_superset h1 (interior_mono h2)
      inter_sets := fun {A B} h1 h2 => by
        rw [mem_ofPred_eq, interior_inter]
        exact inter_mem h1 h2 }
  have hne : (𝓗 ⊓ 𝓟 D).NeBot := inf_principal_neBot_iff.2 fun U hU => by
    obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty (interior U) isOpen_interior
      (𝓖.nonempty_of_mem hU)
    exact ⟨x, interior_subset hx, hxD⟩
  have hle := Ultrafilter.of_le (𝓗 ⊓ 𝓟 D)
  obtain ⟨x, hx⟩ := h (Ultrafilter.of (𝓗 ⊓ 𝓟 D)) y
    (hle (mem_inf_of_right (mem_principal_self D))) fun V hV => hle (mem_inf_of_left
      (show interior (f ⁻¹' V) ∈ 𝓖 from mem_of_superset (hy (interior_mem_nhds.2 hV))
        (preimage_interior_subset_interior_preimage hf)))
  refine ⟨x, fun V hV => ?_⟩
  obtain ⟨W, hW, hWc, hWV⟩ := exists_mem_nhds_isClosed_subset hV
  by_contra hV'
  have h1 : Wᶜ ∈ 𝓖 := Ultrafilter.compl_mem_iff_notMem.2 fun h => hV' (mem_of_superset h hWV)
  have h2 : Wᶜ ∈ Ultrafilter.of (𝓗 ⊓ 𝓟 D) := hle (mem_inf_of_left (show interior Wᶜ ∈ 𝓖 by
    rwa [hWc.isOpen_compl.interior_eq]))
  exact Ultrafilter.compl_mem_iff_notMem.1 h2 (hx hW)

namespace CompactConfigurations

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M]

/-- The configurations of distinct points are dense in the compactified space. -/
theorem dense_injective :
    Dense {x : CompactConfigurations m M | Function.Injective (points x)} :=
  GluingPieces.dense_desc_preimage (D := {x : Fin m → M | Function.Injective x}) continuousOn_param
    fun _ z hz hc => (ConfigurationPiece.injective_points_iff hz z.2).2 hc.2

/-- Configurations of distinct points whose points converge have a limit in the compactified space:
there the scales of a family are zero. -/
theorem exists_le_nhds_incl {𝓕 : Ultrafilter (CompactConfigurations m M)} {x : Fin m → M}
    (h𝓕 : {c | Function.Injective (points c)} ∈ 𝓕) (hx : ↑(𝓕.map points) ≤ 𝓝 x) :
    ∃ (𝒮 : Finset (Finset (Fin m))) (u : ↥𝒮 → Fin m → E3) (h : IsStratumPoint 𝒮 x u)
      (χ : h.screenFamily.Chart)
      (w : (configurationPieces m M).dom (h.piece (c := x) (fun _ _ e => e) χ)),
      χ.toFun w.1.1 = (fun i => extChartAt (𝓡 3) (x i) (x i), u, 0) ∧
        ↑𝓕 ≤ 𝓝 (ofPiece _ w) := by
  obtain ⟨𝒮, u, h, χ, z, hz, hχ, hle⟩ := exists_piece_of_ultrafilter (𝓕 := 𝓕.map points) h𝓕 hx
  let P : ConfigurationPiece m M := h.piece (c := x) (fun _ _ e => e) χ
  have h0 : ∀ k, 0 ≤ z k := fun k => by
    by_cases hk : k ∈ range χ.face
    · obtain ⟨S, rfl⟩ := hk
      rw [← χ.scale_toFun, hχ]
      exact le_rfl
    · exact (hz.1 k hk).le
  let w : (configurationPieces m M).dom P := ⟨⟨z, h0⟩, hz⟩
  refine ⟨𝒮, u, h, χ, w, hχ, fun O hO => ?_⟩
  have h1 : ofPiece P ⁻¹' O ∈ 𝓝 w := (GluingPieces.continuous_incl (P := configurationPieces m M)
    P).continuousAt.preimage_mem_nhds hO
  have hind : Topology.IsInducing fun v : (configurationPieces m M).dom P => v.1.1 :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap] at h1
  obtain ⟨V, hV, hVO⟩ := mem_comap.1 h1
  have h2 : P.points '' (V ∩ P.domain ∩ {z | ∀ k, 0 < z k}) ∈ 𝓕.map points := hle (image_mem_map
    (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hV (P.isOpen_domain.mem_nhds hz)))
      self_mem_nhdsWithin))
  filter_upwards [h𝓕, h2] with c hc ⟨v, ⟨⟨hvV, hvd⟩, hv0⟩, hvc⟩
  let v' : (configurationPieces m M).dom P := ⟨⟨v, fun k => (hv0 k).le⟩, hvd⟩
  have h3 : ofPiece P v' = c :=
    injOn_points (show Function.Injective (P.points v) from hvc ▸ hc) hc hvc
  exact h3 ▸ hVO (show v'.1.1 ∈ V from hvV)

/-- The points of a configuration are a proper map: configurations whose points converge have a
limit in the compactified space. -/
theorem isProperMap_points : IsProperMap (points : CompactConfigurations m M → Fin m → M) := by
  have : LocallyCompactSpace (CompactConfigurations m M) :=
    Manifold.locallyCompact_of_finiteDimensional (configurationModel m)
  refine isProperMap_of_forall_ultrafilter (continuous_pi fun i => (contMDiff_points i).continuous)
    dense_injective fun 𝓕 x h𝓕 hx => ?_
  obtain ⟨𝒮, u, h, χ, w, -, hw⟩ := exists_le_nhds_incl h𝓕 hx
  exact ⟨_, hw⟩

/-- **The compactified space of configurations is compact.** -/
instance compactSpace [CompactSpace M] : CompactSpace (CompactConfigurations m M) :=
  ⟨isProperMap_points.isCompact_preimage isCompact_univ⟩

/-- **Every point of the compactified space belongs to a stratum**: it is the point of a piece at
which exactly the scales of the family are zero. -/
theorem exists_incl_eq (c : CompactConfigurations m M) :
    ∃ (𝒮 : Finset (Finset (Fin m))) (u : ↥𝒮 → Fin m → E3) (h : IsStratumPoint 𝒮 (points c) u)
      (χ : h.screenFamily.Chart)
      (w : (configurationPieces m M).dom (h.piece (c := points c) (fun _ _ e => e) χ)),
      χ.toFun w.1.1 = (fun i => extChartAt (𝓡 3) (points c i) (points c i), u, 0) ∧
        ofPiece _ w = c := by
  have : (𝓝[{c : CompactConfigurations m M | Function.Injective (points c)}] c).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_injective c)
  have h1 := Ultrafilter.of_le
    (𝓝[{c : CompactConfigurations m M | Function.Injective (points c)}] c)
  have hc : Continuous (points : CompactConfigurations m M → Fin m → M) :=
    continuous_pi fun i => (contMDiff_points i).continuous
  obtain ⟨𝒮, u, h, χ, w, hχ, hw⟩ := exists_le_nhds_incl (h1 self_mem_nhdsWithin)
    ((map_mono (h1.trans inf_le_left)).trans (hc.tendsto c))
  exact ⟨𝒮, u, h, χ, w, hχ, tendsto_nhds_unique (f := id) hw (h1.trans inf_le_left)⟩

end CompactConfigurations

end Manifold

end
