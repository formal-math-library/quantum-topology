/-
Homeomorphisms of spaces cut open that descend.
-/
import Canon.Lemmas.Topology.CutOpen

/-!
# Homeomorphisms that descend from spaces cut open

Let `π : Y → X` and `π' : Y' → X'` cut two spaces open along the complements of `R` and `R'`, and
let a homeomorphism `g : X → X'` that takes `R` to `R'` lift to `G : Y → Y'`.  Every homeomorphism
of the spaces cut open that agrees with `G` outside `R` descends to one of `X` and `X'`, which
agrees with `g` outside `R` and goes to the same sides.

## Main results

* `Topology.IsCutOpen.exists_homeomorph_of_eqOn`
-/

open Set Function Filter

namespace Topology.IsCutOpen

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {R : Set X} {R' : Set X'} {π : Y → X} {π' : Y' → X'}

/-- A space that is cut open is homeomorphic to others. -/
theorem comp_homeomorph (h : IsCutOpen R π) (e : X ≃ₜ X') (hR : ∀ x, e x ∈ R' ↔ x ∈ R) :
    IsCutOpen R' (e ∘ π) := by
  have hpre : (e ∘ π) ⁻¹' R' = π ⁻¹' R := Set.ext fun y => hR (π y)
  refine ⟨e.isProperMap.comp h.isProperMap, fun x => ?_, ?_, hpre ▸ h.dense,
    hpre ▸ h.exists_isPreconnected⟩
  · refine (h.finite_fiber (e.symm x)).subset fun y hy => ?_
    exact (e.symm_apply_eq.2 (Eq.symm hy)).symm
  · rw [hpre]
    refine BijOn.comp (t := R) ⟨fun x hx => (hR x).2 hx, e.injective.injOn, fun x hx => ?_⟩ h.bijOn
    exact ⟨e.symm x, (hR _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply x⟩

/-- A map that agrees outside `R` with one that descends does so too. -/
theorem exists_continuous_comp_eq (h : IsCutOpen R π) (hπ : Surjective π) (hπ' : Continuous π')
    {g : X → X'} {G q : Y → Y'} (hG : ∀ y, π' (G y) = g (π y)) (hq : Continuous q)
    (hqG : ∀ y, π y ∉ R → q y = G y) : ∃ e : X → X', Continuous e ∧ ∀ y, e (π y) = π' (q y) := by
  have key (y : Y) : π' (q (surjInv hπ (π y))) = π' (q y) := by
    have h1 := surjInv_eq hπ (π y)
    by_cases hy : π y ∈ R
    · rw [h.bijOn.injOn (show π (surjInv hπ (π y)) ∈ R from h1.symm ▸ hy) hy h1]
    · rw [hqG y hy, hqG _ (h1.symm ▸ hy), hG, hG, h1]
  refine ⟨fun x => π' (q (surjInv hπ x)), ?_, key⟩
  rw [(h.isProperMap.isClosedMap.isQuotientMap h.isProperMap.continuous hπ).continuous_iff]
  exact (hπ'.comp hq).congr fun y => (key y).symm

/-- **Homeomorphisms descend** if they agree outside `R` with one that descends. -/
theorem exists_homeomorph_of_eqOn (h : IsCutOpen R π) (h' : IsCutOpen R' π') (hπ : Surjective π)
    (g : X ≃ₜ X') (hR : ∀ x, g x ∈ R' ↔ x ∈ R) {G q : Y ≃ₜ Y'} (hG : ∀ y, π' (G y) = g (π y))
    (hqG : ∀ y, π y ∉ R → q y = G y) :
    ∃ e : X ≃ₜ X', (∀ y, e (π y) = π' (q y)) ∧ (∀ x ∉ R, e x = g x) ∧
      ∀ x ∉ R, ∀ U ∈ 𝓝 (g x), ∀ᶠ y in 𝓝 x, y ∈ R →
        e y ∈ connectedComponentIn (U ∩ R') (g y) := by
  have hGR (y : Y) : π' (G y) ∈ R' ↔ π y ∈ R := by rw [hG, hR]
  have hπ' : Surjective π' := fun x' => by
    obtain ⟨y, hy⟩ := hπ (g.symm x')
    exact ⟨G y, by rw [hG, hy, g.apply_symm_apply]⟩
  have hG' (y' : Y') : π (G.symm y') = g.symm (π' y') := by
    rw [← g.symm_apply_apply (π (G.symm y')), ← hG, G.apply_symm_apply]
  have hqG' (y' : Y') (hy' : π' y' ∉ R') : q.symm y' = G.symm y' := by
    rw [q.symm_apply_eq, hqG _ fun h => hy' ?_, G.apply_symm_apply]
    rwa [← hGR, G.apply_symm_apply] at h
  obtain ⟨e, he, heq⟩ := h.exists_continuous_comp_eq hπ h'.isProperMap.continuous hG q.continuous
    hqG
  obtain ⟨k, hk, hkq⟩ := h'.exists_continuous_comp_eq hπ' h.isProperMap.continuous hG'
    q.symm.continuous hqG'
  have hR' (y : Y) (hy : π y ∈ R) : π' (q y) ∈ R' := by
    by_contra hn
    have h1 := hqG' _ hn
    rw [q.symm_apply_apply] at h1
    rw [← G.apply_symm_apply (q y), hGR, ← h1] at hn
    exact hn hy
  refine ⟨⟨⟨e, k, fun x => ?_, fun x' => ?_⟩, he, hk⟩, heq, fun x hx => ?_, fun x hx U hU => ?_⟩
  · obtain ⟨y, rfl⟩ := hπ x
    rw [heq, hkq, q.symm_apply_apply]
  · obtain ⟨y', rfl⟩ := hπ' x'
    rw [hkq, heq, q.apply_symm_apply]
  · obtain ⟨y, rfl⟩ := hπ x
    exact (heq y).trans (by rw [hqG y hx, hG])
  · -- a connected neighbourhood on each side
    have hN (y : Y) (hy : π y = x) : ∃ N : Set Y', N ⊆ π' ⁻¹' U ∧ IsPreconnected (N ∩ π' ⁻¹' R') ∧
        ∀ᶠ z in 𝓝 y, G z ∈ N ∧ q z ∈ N := by
      obtain ⟨N, hN, hNU, hNc⟩ := h'.exists_isPreconnected (G y) (π' ⁻¹' U)
        (h'.isProperMap.continuous.continuousAt.preimage_mem_nhds (by rwa [hG, hy]))
      exact ⟨N, hNU, hNc, (G.continuous.continuousAt.eventually_mem hN).and
        (q.continuous.continuousAt.eventually_mem (by rwa [hqG y (hy.symm ▸ hx)]))⟩
    choose! N hNU hNc hNy using hN
    have hV : IsOpen (⋃ y ∈ π ⁻¹' {x}, interior {z | G z ∈ N y ∧ q z ∈ N y}) :=
      isOpen_biUnion fun _ _ => isOpen_interior
    filter_upwards [h.eventually_mem hV fun y hy => mem_biUnion hy (mem_interior_iff_mem_nhds.2
      (hNy y hy))] with z hz hzR
    obtain ⟨w, rfl⟩ := hπ z
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hz rfl)
    obtain ⟨h1, h2⟩ := interior_subset hwy
    have h3 := ((hNc y hy).image π' h'.isProperMap.continuous.continuousOn)
    refine h3.subset_connectedComponentIn (F := U ∩ R') ⟨G w, ⟨h1, (hGR w).2 hzR⟩, hG w⟩ ?_
      ⟨q w, ⟨h2, hR' w hzR⟩, (heq w).symm⟩
    rintro _ ⟨v, ⟨hv, hvR⟩, rfl⟩
    exact ⟨hNU y hy hv, hvR⟩

end Topology.IsCutOpen
