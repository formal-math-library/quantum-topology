/-
Limits of lifts to an orbifold chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Osgood
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Lift.Basic

/-!
# Limits of lifts

Along a filter of connected sets a lift converges as soon as the lifted map does, since the chart
map is open with finite fibres.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_tendsto`
-/

open Set Filter Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- A map with connected images that tends to a finite set tends to one of its points. -/
theorem exists_tendsto_of_isPreconnected {T Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {l : Filter T} [l.NeBot] {φ : T → Y}
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected (φ '' t)) {O : Set Y} (hO : O.Finite)
    (h : Tendsto φ l (𝓝ˢ O)) : ∃ w ∈ O, Tendsto φ l (𝓝 w) := by
  induction O, hO using Set.Finite.induction_on with
  | empty => exact absurd (le_bot_iff.1 (nhdsSet_empty (X := Y) ▸ h)) (map_neBot (m := φ)).ne
  | @insert w O hw hO ih =>
    obtain ⟨U, V, hU, hV, hwU, hOV, hUV⟩ :=
      SeparatedNhds.of_singleton_finset (s := hO.toFinset) (by simpa using hw)
    rw [nhdsSet_insert] at h
    have hV' : V ∈ 𝓝ˢ O := hV.mem_nhdsSet.2 fun x hx => hOV (by simpa using hx)
    obtain ⟨t, ht, hts, htc⟩ := hl _ (h (union_mem_sup (hU.mem_nhds (hwU rfl)) hV'))
    rcases htc.subset_or_subset hU hV hUV (image_subset_iff.2 hts) with h' | h'
    · refine ⟨w, mem_insert _ _, tendsto_def.2 fun N hN => ?_⟩
      filter_upwards [ht, h (union_mem_sup hN hV')] with x hx hx'
      exact hx'.resolve_right (hUV.notMem_of_mem_left (h' (mem_image_of_mem φ hx)))
    · obtain ⟨v, hv, hφ⟩ := ih <| tendsto_def.2 fun N hN => by
        filter_upwards [ht, h (union_mem_sup (hU.mem_nhds (hwU rfl)) hN)] with x hx hx'
        exact hx'.resolve_left (hUV.notMem_of_mem_right (h' (mem_image_of_mem φ hx)))
      exact ⟨v, mem_insert_of_mem _ hv, hφ⟩

namespace OrbifoldChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] {c : OrbifoldChart d X}

/-- **Limits of lifts.** -/
theorem exists_tendsto {T : Type*} {l : Filter T} [l.NeBot] {φ : T → Fin d → ℂ}
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected (φ '' t)) (hφ : ∀ᶠ x in l, φ x ∈ c.source)
    {w : Fin d → ℂ} (hw : w ∈ c.source) (h : Tendsto (c.toFun ∘ φ) l (𝓝 (c.toFun w))) :
    ∃ v ∈ c.source, c.toFun v = c.toFun w ∧ Tendsto φ l (𝓝 v) := by
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := exists_tendsto_of_isPreconnected hl
    (finite_range fun γ => c.act γ w) fun N hN => by
      have hV : IsOpen (c.source ∩ ⋂ γ, c.act γ ⁻¹' interior N) := c.isOpen_source.inter
        (isOpen_iInter_of_finite fun γ => isOpen_interior.preimage (c.act γ).continuous)
      have hev := h ((c.isOpen_image _ inter_subset_left hV).mem_nhds (mem_image_of_mem _
        ⟨hw, mem_iInter.2 fun γ => subset_interior_iff_mem_nhdsSet.2 hN ⟨γ, rfl⟩⟩))
      filter_upwards [hφ, mem_map.1 hev] with x hx ⟨v, hv, hvx⟩
      obtain ⟨γ, hγ⟩ := (c.eq_iff v hv.1 _ hx).1 hvx
      exact interior_subset (hγ ▸ mem_iInter.1 hv.2 γ)
  exact ⟨_, c.act_mem γ w hw, ((c.eq_iff _ hw _ (c.act_mem γ w hw)).2 ⟨γ, rfl⟩).symm, hγ⟩

end OrbifoldChart

end StableMappingClass.Moduli
