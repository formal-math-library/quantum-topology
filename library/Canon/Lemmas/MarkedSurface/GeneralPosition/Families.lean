/-
Two families of disjoint curves can be moved into mutual transverse position.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.Parallel.Product
import Canon.Lemmas.MarkedSurface.StateSum.Ring
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# General position of two families of curves

Two finite families of curve diagrams, each meeting pairwise only in marked points, can be moved
into mutual transverse position by an ambient isotopy of the second, so that the union of all
curves is a curve diagram.

## Main results

* `MarkedSurface.exists_transverse_families`: the moved family.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- Transversality does not depend on the order of the two subsets. -/
theorem Transverse.swap {K L : Set S} (h : Transverse M K L) : Transverse M L K := by
  refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
  · obtain ⟨e, hpe, hp0, hKe, hLe⟩ := h.1 p ⟨hp.2, hp.1⟩ hpM
    rw [image_inter_source_eq_iff] at hKe hLe
    refine ⟨e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero), hpe,
      (show Complex.I * e p = 0 by rw [hp0, mul_zero]), ?_, ?_⟩
    · rw [image_inter_source_eq_iff]
      intro x hx
      rw [hLe x hx]
      show (e x).re = 0 ↔ (Complex.I * e x).im = 0
      simp
    · rw [image_inter_source_eq_iff]
      intro x hx
      rw [hKe x hx]
      show (e x).im = 0 ↔ (Complex.I * e x).re = 0
      simp
  · obtain ⟨U, hU, hU'⟩ := h.2 p ⟨hp.2, hp.1⟩ hpM
    exact ⟨U, hU, by rw [Set.inter_comm L K]; exact hU'⟩

/-- One curve of a family that meets itself only in marked points is transverse to a diagram in
general position with the union of the family, and forms a diagram with it. -/
theorem transverse_of_iUnion_of_inter_subset [T2Space S] (hM : M.Finite) {ι : Type*} [Finite ι]
    {A : ι → Set S} (hA : ∀ i, IsCurveDiagram M (A i))
    (hAd : ∀ i j, i ≠ j → A i ∩ A j ⊆ M) {J : Set S} (hJ : IsCurveDiagram M J)
    (ht : Transverse M (⋃ i, A i) J) (hu : IsCurveDiagram M ((⋃ i, A i) ∪ J)) (i : ι) :
    Transverse M (A i) J ∧ IsCurveDiagram M (A i ∪ J) := by
  classical
  have := Fintype.ofFinite ι
  set R := ⋃ j ∈ Finset.univ.erase i, A j
  have hR : IsCurveDiagram M R :=
    isCurveDiagram_biUnion _ (fun j _ => hA j) fun j _ k _ => hAd j k
  have hRi : R ∪ A i = ⋃ j, A j := by
    refine subset_antisymm (Set.union_subset (Set.iUnion₂_subset fun j _ => Set.subset_iUnion A j)
      (Set.subset_iUnion A i)) (Set.iUnion_subset fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · exact Set.subset_union_right
    · exact (Set.subset_biUnion_of_mem (u := A)
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).trans Set.subset_union_left
  have hRt : Transverse M R (A i) := by
    refine transverse_of_inter_subset hM ?_
    rintro x ⟨hx, hxi⟩
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
    exact hAd j i (Finset.mem_erase.1 hj).1 ⟨hxj, hxi⟩
  rw [← hRi] at ht hu
  obtain ⟨h1, h2, -⟩ := Transverse.union_assoc hR (hA i) hJ hRt ht hu
  exact ⟨h1, h2⟩

/-- Two finite families of curve diagrams, each of which meets itself only in marked points, are
brought into general position by moving the second by ambient isotopies. -/
theorem exists_transverse_families [T2Space S] (hM : M.Finite) {ι κ : Type*} [Finite ι]
    [Finite κ] {A : ι → Set S} {B : κ → Set S} (hA : ∀ i, IsCurveDiagram M (A i))
    (hB : ∀ k, IsCurveDiagram M (B k)) (hAd : ∀ i j, i ≠ j → A i ∩ A j ⊆ M)
    (hBd : ∀ k l, k ≠ l → B k ∩ B l ⊆ M) :
    ∃ g : S ≃ₜ S, g '' M = M ∧ (∀ k, AmbientIsotopic M (B k) (g '' B k)) ∧
      IsCurveDiagram M ((⋃ i, A i) ∪ ⋃ k, g '' B k) ∧
      ∀ i k, Transverse M (A i) (g '' B k) ∧ Transverse M (g '' B k) (A i) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hKA : IsCurveDiagram M (⋃ i, A i) := by
    have := isCurveDiagram_biUnion Finset.univ (fun i _ => hA i) fun i _ j _ => hAd i j
    simpa using this
  have hKB : IsCurveDiagram M (⋃ k, B k) := by
    have := isCurveDiagram_biUnion Finset.univ (fun i _ => hB i) fun i _ j _ => hBd i j
    simpa using this
  obtain ⟨L, ⟨H, hc, h0, hfix, hL⟩, ht, hu⟩ :=
    exists_ambientIsotopic_inGeneralPosition hM hKA hKB
  set g := H 1
  have hg : g '' M = M := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (hfix 1 y hy).symm ▸ hy, fun hx => ⟨x, hx, hfix 1 x hx⟩⟩
  have hiso : ∀ k, AmbientIsotopic M (B k) (g '' B k) := fun k => ⟨H, hc, h0, hfix, rfl⟩
  have hB' : ∀ k, IsCurveDiagram M (g '' B k) := fun k => hg ▸ (hB k).image g
  have hBd' : ∀ k l, k ≠ l → g '' B k ∩ g '' B l ⊆ M := fun k l hkl => by
    rw [← Set.image_inter g.injective]
    exact (Set.image_mono (hBd k l hkl)).trans hg.subset
  have hLd : IsCurveDiagram M L := hL ▸ hg ▸ hKB.image g
  rw [Set.image_iUnion] at hL
  refine ⟨g, hg, hiso, by rw [hL]; exact hu, fun i k => ?_⟩
  obtain ⟨h1, h2⟩ := transverse_of_iUnion_of_inter_subset hM hA hAd hLd ht hu i
  rw [← hL] at h1
  rw [← hL, Set.union_comm] at h2
  obtain ⟨h3, -⟩ := transverse_of_iUnion_of_inter_subset hM hB' hBd' (hA i) h1.swap h2 k
  exact ⟨h3.swap, h3⟩

end MarkedSurface
