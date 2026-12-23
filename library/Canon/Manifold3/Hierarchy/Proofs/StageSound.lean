/-
A stage of the hierarchy: the cut of a listed manifold along the flat surface of numbers.
-/
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.PlanTest
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces
import Canon.Manifold3.Hierarchy.Proofs.Recorded
import Canon.Manifold3.Hierarchy.Proofs.StageSound.FlatSurface

/-!
# A stage of the hierarchy is sound

For a list of an orientable manifold, with or without boundary, numbers of discs that agree on
common edges and sides of the discs that agree there, the flat discs form a two-sided properly
embedded surface that the record of the numbers records, and the cut list is the manifold cut
along it.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_flatStage`.
-/

open Set Function Topology NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- The numbers are recorded on the flat surface by their record. -/
private theorem exists_isRecordedBy_recordList {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hx : IsLabelledNumbers V x)
    (hproper : IsProperSurface (flatSet V x)) :
    IsRecordedIn d (recordList d (coordinateList x)) (flatSet V x) := by
  classical
  obtain ⟨V₀, hlab₀, -, -, -, hlen, -⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hlab t b).symm.trans (hlab₀ t b))
  have hget : ∀ t b, (V t b : ℕ) =
      (tetraList d)[(t : ℕ)][(b : ℕ)]'(by rw [hlen]; exact b.isLt) := fun t b => by
    rw [← hlab t b, cornerLabel, List.getD_eq_getElem _ _ t.isLt, List.getD_eq_getElem]
  have himage : ∀ t, (Finset.univ.image fun b => (V t b : ℕ)) =
      ((tetraList d).getD t []).toFinset := fun t => by
    ext v
    rw [List.getD_eq_getElem _ _ t.isLt, List.mem_toFinset, Finset.mem_image]
    refine ⟨fun ⟨b, _, hb⟩ => hb ▸ hget t b ▸ List.getElem_mem _, fun hv => ?_⟩
    obtain ⟨p, hp, hpv⟩ := List.mem_iff_getElem.1 hv
    exact ⟨⟨p, hlen t ▸ hp⟩, Finset.mem_univ _, (hget t _).trans hpv⟩
  have hmem : ∀ t, ∃ l ∈ d.2, ∀ b, (V t b : ℕ) ∈ l := fun t => by
    obtain ⟨k, hk, he⟩ := mem_tetraList.1 (List.getElem_mem t.isLt)
    exact ⟨k, hk, fun b => (mem_sortLabels.1 (he ▸ hget t b ▸ List.getElem_mem _)).2⟩
  have hall : ∀ s : Finset (Fin (d.1 + 1)), s.card = 4 →
      ∀ l ∈ d.2, (∀ v ∈ s, (v : ℕ) ∈ l) → ∃ t, Finset.univ.image (V t) = s := by
    intro s hs l hl hsl
    obtain ⟨t, ht, he⟩ := List.getElem_of_mem (mem_tetraList.2 ⟨l, hl, rfl⟩)
    refine ⟨⟨t, ht⟩, (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm⟩
    · have hv' : (v : ℕ) ∈ ((tetraList d).getD t []).toFinset := by
        rw [List.getD_eq_getElem _ _ ht, List.mem_toFinset, he, mem_sortLabels]
        exact ⟨Nat.lt_succ_iff.1 v.isLt, hsl v hv⟩
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 ((himage ⟨t, ht⟩).symm ▸ hv')
      exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, Fin.ext hb⟩
    · rw [hs]
      exact Finset.card_image_le.trans (by simp)
  have hw : ∀ t (k : Fin 7), Manifold3.discWeight (recordList d (coordinateList x))
      (Finset.univ.image fun b => (V t b : ℕ)) k = x (t, k.castLE (by norm_num)) := fun t k => by
    rw [himage, discWeight_recordList d _ t.isLt k.isLt]
    exact coordAt_coordinateList x t (k.castLE (by norm_num))
  exact exists_isRecordedBy_flat (strictMono_of_cornerLabel hd hlab) hx hmem hall (fun p => Iff.rfl)
    hproper hw

/-- **A stage is sound**: numbers with sides give a recorded two-sided surface, and the cut
list is an orientable manifold, what an open band about the surface leaves. -/
theorem exists_flatStage {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hx : IsLabelledNumbers V x)
    {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice V x ν) :
    IsTetrahedronList (cutList d (coordinateList x)) ∧
      Canon.IsOrientableManifold 3 (tetrahedraSpace (cutList d (coordinateList x))) ∧
      TopManifold.IsProperSubmanifold 3 2 (flatSet V x) ∧ IsTwoSided (flatSet V x) ∧
      IsRecordedIn d (recordList d (coordinateList x)) (flatSet V x) ∧
      ∃ C : Canon.TwoSidedCut (tetrahedraSpace d), C.surface = flatSet V x ∧
        IsCutAlong C.surface (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ ∧
        Subtype.val '' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ = cutComplement V x := by
  classical
  obtain ⟨V₀, hlab₀, -, -, -, -, hspace₀⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hlab t b).symm.trans (hlab₀ t b))
  have hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) := .ofOther hX.1
  obtain ⟨g, z, μ, i, hz, hμ, hi, hzx, hrange, hplace⟩ := exists_flatHalf hspace₀ hM hx hν
  have hpoint : ∀ p : tetrahedraSpace d, ∃ (t : Fin (tetraList d).length)
      (v : stdSimplex ℝ (Fin 4)), placeMap V t v = (p : Fin (d.1 + 1) → ℝ) := fun p => by
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace₀, mem_iUnion, mem_image] using p.2
    exact ⟨t, v, hv⟩
  -- the surface and the open band, read in the half
  have hS : flatSet V x = i ⁻¹' flatSurface z g := by
    ext p
    obtain ⟨t, v, hv⟩ := hpoint p
    rw [mem_preimage, ← hz.flatSlab_singleton,
      mem_flatSlab_iff_of_placeMap hz hzx hplace (by simp) (by simp) hv]
    exact ⟨fun ⟨u, w, hw, hu⟩ => (hx.mem_flatBand_iff (by simp) (by simp) (hv.trans hu.symm)).1 hw,
      fun h => ⟨t, v, h, hv⟩⟩
  have hneg : ∀ r ∈ {r : ℝ | |r| < 1 / 4}, -r ∈ {r : ℝ | |r| < 1 / 4} := fun r hr =>
    show |-r| < 1 / 4 by rwa [abs_neg]
  have hsmall : ∀ r ∈ {r : ℝ | |r| < 1 / 4}, |r| < 1 / 2 := fun r hr =>
    (show |r| < 1 / 4 from hr).trans (by norm_num)
  have hband : Subtype.val '' (i ⁻¹' (flatSlab g z {r | |r| < 1 / 4})ᶜ) = cutComplement V x := by
    ext q
    simp only [cutComplement, mem_iUnion, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, v, hv⟩ := hpoint p
      exact ⟨t, v, fun h => hp ((mem_flatSlab_iff_of_placeMap hz hzx hplace hneg hsmall hv).2 h),
        hv⟩
    · rintro ⟨t, v, hv, rfl⟩
      refine ⟨⟨placeMap V t v, hspace₀ ▸ mem_iUnion.2 ⟨t, v, mem_univ _, rfl⟩⟩,
        fun h => hv ?_, rfl⟩
      exact (mem_flatSlab_iff_of_placeMap hz hzx hplace hneg hsmall rfl).1 h
  have := hM.2.1
  have : CompactSpace (tetrahedraSpace d) := isCompact_iff_compactSpace.1 (hspace₀ ▸
    isCompact_iUnion fun t => isCompact_univ.image
      ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val))
  have := g.t2Space_space
  obtain ⟨C₀, hC₀, -⟩ := exists_flatCut hz hμ
  have hcl : IsClosed (flatSet V x) :=
    hS ▸ (hC₀ ▸ C₀.isCompact.isClosed).preimage hi.continuous
  -- the band
  have hcut : IsCutAlong (flatSet V x) (i ⁻¹' (flatSlab g z {r | |r| < 1 / 4})ᶜ) :=
    hS ▸ isCutAlong_preimage_flatSlab hz hμ hi hrange
  obtain ⟨c, hc, h0, -, hcX⟩ := exists_collar_of_isCutAlong hcut
  have hC : (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ = i ⁻¹' (flatSlab g z {r | |r| < 1 / 4})ᶜ := by
    rw [hcX, univ_prod]
    rfl
  have hrangeS : (range fun s : flatSet V x => c (s, 0)) = flatSet V x := by
    simp [funext h0]
  have h2 : IsTwoSided (flatSet V x) := hrangeS ▸ isTwoSided_range_of_isOpenEmbedding_real hc
  -- the surface
  have hsub := isProperSubmanifold_flatSet hspace₀ hx hz hμ hzx hplace hM hcl
  have hS2 : TopManifold.IsTopologicalManifold 2 (flatSet V x) := hsub.isTopologicalManifold hM
  have hproper : IsProperSurface (flatSet V x) :=
    ⟨hcl.isCompact, hS2.2.1, hS2.exists_halfSpace_chart, hsub.boundary_subtype.symm⟩
  refine ⟨IsLabelledNumbers.isTetrahedronList_cutList hlab hx, ?_, hsub, h2,
    exists_isRecordedBy_recordList hd hlab hx hproper,
    ⟨⟨flatSet V x, c, hcl.isCompact, hc, h0⟩, rfl, hC.symm ▸ hcut, by rw [hC, hband]⟩⟩
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hlab hx
  exact (isOrientableManifold_of_isCutAlong hX hS2 hcut).of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr hband).trans e.symm))

end NormalSurfaces.Haken.Hierarchy
