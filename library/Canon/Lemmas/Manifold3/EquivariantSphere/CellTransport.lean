/-
Traces and fills under homeomorphisms of the simplices.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Transport by homeomorphisms of the simplices

A map which is a homeomorphism of every simplex with at most four vertices carries a trace to a
trace, with its curves and their regions.  When it is also radial in each tetrahedron it carries
fills to fills, and as it is a homeomorphism of the polyhedron, bad spheres to bad spheres.

## Main results

* `EquivariantSphere.IsCellHomeo.isTrace_image`: traces go to traces.
* `EquivariantSphere.IsCellHomeo.image_fill`: fills go to fills.
* `EquivariantSphere.IsCellHomeo.hasBadFill_image`: bad fills go to bad fills.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {h : (V → ℝ) → V → ℝ} {τ : Set (V → ℝ)}
  {s : Finset V} {p x : V → ℝ}

/-- A point of a simplex which is a vertex has the singleton as support. -/
theorem mem_cell_singleton_of_eq_one (hp : p ∈ cell s) {v : V} (hv : p v = 1) :
    v ∈ s ∧ p ∈ cell ({v} : Finset V) := by
  classical
  have hvs : v ∈ s := by
    by_contra hvs
    exact one_ne_zero (hv.symm.trans (hp.1 v hvs))
  refine ⟨hvs, mem_cell_of_subset hp (Finset.singleton_subset_iff.2 hvs) fun u hu => ?_⟩
  rw [Finset.mem_singleton] at hu
  by_cases hus : u ∈ s
  · have := Finset.sum_le_sum_of_subset_of_nonneg (f := p)
      (show ({v, u} : Finset V) ⊆ s by simp [Finset.insert_subset_iff, hvs, hus])
      fun i _ _ => hp.2.1 i
    rw [hp.2.2, Finset.sum_pair (Ne.symm hu), hv] at this
    linarith [hp.2.1 u]
  · exact hp.1 u hus

/-- The image of a simplex by a cell homeomorphism. -/
theorem IsCellHomeo.apply_mem_cell_iff (hh : IsCellHomeo 4 h) (hs : s.card ≤ 4)
    {g : Finset V} (hg : g.card ≤ 4) (hp : p ∈ cell g) : h p ∈ cell s ↔ p ∈ cell s := by
  classical
  refine ⟨fun hm => ?_, fun hm => (hh s hs).1.mapsTo hm⟩
  have hg' := (hh g hg).1.mapsTo hp
  have hcap : h p ∈ cell (g ∩ s) :=
    mem_cell_of_subset hg' Finset.inter_subset_left fun v hv => by
      rw [Finset.mem_inter, not_and_or] at hv
      exact hv.elim (hg'.1 v) (hm.1 v)
  exact cell_mono Finset.inter_subset_right
    (hh.mem_cell_of_apply_mem hg hp Finset.inter_subset_left hcap)

/-- A cell homeomorphism carries the part of a set in a simplex onto that of the image. -/
theorem IsCellHomeo.image_inter_cell (hh : IsCellHomeo 4 h) (hcard : ∀ t ∈ T, t.card ≤ 4)
    (hτ : τ ⊆ polyhedron T) (hs : s.card ≤ 4) : h '' (τ ∩ cell s) = h '' τ ∩ cell s := by
  refine Subset.antisymm (fun y ⟨p, hp, hy⟩ => hy ▸ ⟨mem_image_of_mem h hp.1,
    (hh s hs).1.mapsTo hp.2⟩) ?_
  rintro _ ⟨⟨p, hp, rfl⟩, hm⟩
  obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.1 (hτ hp)
  exact mem_image_of_mem h ⟨hp, (hh.apply_mem_cell_iff hs (hcard t ht) hpt).1 hm⟩

/-- A point of a simplex is on its boundary exactly when its image is. -/
theorem IsCellHomeo.apply_mem_rim_iff (hh : IsCellHomeo 4 h) (hs : s.card ≤ 4) (hp : p ∈ cell s) :
    h p ∈ rim s ↔ p ∈ rim s := by
  refine ⟨fun hm => ?_, fun hm => (hh.bijOn_rim (by omega)).mapsTo hm⟩
  obtain ⟨q, hq, he⟩ := (hh.bijOn_rim (s := s) (by omega)).surjOn hm
  rwa [← (hh s hs).1.injOn hq.1 hp he]

/-- A cell homeomorphism carries the part of a set on a boundary onto that of the image. -/
theorem IsCellHomeo.image_inter_rim (hh : IsCellHomeo 4 h) (hcard : ∀ t ∈ T, t.card ≤ 4)
    (hτ : τ ⊆ polyhedron T) (hs : s.card ≤ 4) : h '' (τ ∩ rim s) = h '' τ ∩ rim s := by
  refine Subset.antisymm (fun y ⟨p, hp, hy⟩ => hy ▸ ⟨mem_image_of_mem h hp.1,
    (hh.bijOn_rim (by omega)).mapsTo hp.2⟩) ?_
  rintro y ⟨hy, hyr⟩
  obtain ⟨p, hp, rfl⟩ := (hh.image_inter_cell hcard hτ hs).ge ⟨hy, hyr.1⟩
  exact mem_image_of_mem h ⟨hp.1, (hh.apply_mem_rim_iff hs hp.2).1 hyr⟩

/-- A boundary lies in the simplex. -/
theorem rim_subset_cell (s : Finset V) : rim s ⊆ cell s := fun _ hp => hp.1

/-- A simplex homeomorphism carries components of subsets of the simplex to components. -/
theorem IsCellHomeo.image_connectedComponentIn (hh : IsCellHomeo 4 h) (hs : s.card ≤ 4)
    {A : Set (V → ℝ)} (hA : A ⊆ cell s) (x : V → ℝ) (hx : x ∈ cell s) :
    h '' connectedComponentIn A x = connectedComponentIn (h '' A) (h x) := by
  have := isCompact_iff_compactSpace.1 (isCompact_cell s)
  have he : IsEmbedding fun y : cell s => h y :=
    ((hh s hs).2.domRestrict.isClosedEmbedding (hh s hs).1.injOn.injective).isEmbedding
  have h1 := IsEmbedding.subtypeVal.image_connectedComponentIn_eq
    (Subtype.val ⁻¹' A : Set (cell s)) ⟨x, hx⟩
  have h2 := he.image_connectedComponentIn_eq (Subtype.val ⁻¹' A : Set (cell s)) ⟨x, hx⟩
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hA] at h1
  rw [← h1, image_image, h2]
  congr 1
  rw [← image_image h Subtype.val, Subtype.image_preimage_coe, inter_eq_right.2 hA]

/-- A cell homeomorphism preserves the skeleta. -/
theorem IsCellHomeo.apply_mem_skeleton_iff (hh : IsCellHomeo 4 h) (hcard : ∀ t ∈ T, t.card ≤ 4)
    (hp : p ∈ polyhedron T) (k : ℕ) : h p ∈ skeleton T k ↔ p ∈ skeleton T k := by
  obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.1 hp
  have key : ∀ F : Finset V, (∃ s ∈ T, F ⊆ s) → (h p ∈ cell F ↔ p ∈ cell F) :=
    fun F ⟨s, hs, hFs⟩ =>
      hh.apply_mem_cell_iff ((Finset.card_le_card hFs).trans (hcard s hs)) (hcard t ht) hpt
  exact ⟨fun ⟨F, hF, hFT, hm⟩ => ⟨F, hF, hFT, (key F hFT).1 hm⟩,
    fun ⟨F, hF, hFT, hm⟩ => ⟨F, hF, hFT, (key F hFT).2 hm⟩⟩

/-- **Traces go to traces.** -/
theorem IsCellHomeo.isTrace_image (hh : IsCellHomeo 4 h) (hT : IsManifoldComplex T)
    (hτ : IsTrace T τ) : IsTrace T (h '' τ) := by
  have hcard : ∀ t ∈ T, t.card ≤ 4 := fun t ht => (hT.card_eq t ht).le
  have hsub : τ ⊆ polyhedron T := fun p hp => (hτ.subset_interior hp).1
  obtain ⟨H, hH⟩ := hh.exists_homeomorph hT.finite_star hcard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hK : IsCompact (Subtype.val ⁻¹' τ : Set (polyhedron T)) := by
      rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact hτ.isCompact
    have himg : h '' τ = (fun w => (H w : V → ℝ)) '' (Subtype.val ⁻¹' τ) := by
      rw [show (fun w => (H w : V → ℝ)) = h ∘ Subtype.val from funext hH, image_comp,
        Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    rw [himg]
    exact hK.image (continuous_subtype_val.comp H.continuous)
  · rintro _ ⟨p, hp, rfl⟩
    exact (hh.apply_mem_skeleton_iff hcard (hsub hp) 3).2 (hτ.subset_skeleton hp)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.1 (hsub hp)
    exact ⟨mem_iUnion₂.2 ⟨t, ht, (hh t (hcard t ht)).1.mapsTo hpt⟩, fun F hF h1 hm =>
      (hτ.subset_interior hp).2 F hF h1
        ((hh.apply_mem_cell_iff (by omega) (hcard t ht) hpt).1 hm)⟩
  · rintro _ ⟨p, hp, rfl⟩ v hv
    obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.1 (hsub hp)
    have hm := ((hh t (hcard t ht)).1.mapsTo hpt)
    have hq := (hh.apply_mem_cell_iff (by simp) (hcard t ht) hpt).1
      (mem_cell_singleton_of_eq_one hm hv).2
    exact hτ.avoids_vertices p hp v (by simpa using hq.2.2)
  · refine (hτ.finite_edge_points.image h).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, hm⟩
    exact mem_image_of_mem h ⟨hp, (hh.apply_mem_skeleton_iff hcard (hsub hp) 2).1 hm⟩
  · intro F hF hFT
    have hF4 : F.card ≤ 4 := by omega
    obtain ⟨S, hfin, hpc, hdis, hS⟩ := hτ.exists_pieces F hF hFT
    have hAF : ∀ A ∈ S, A ⊆ cell F := fun A hA =>
      ((subset_sUnion_of_mem hA).trans hS.le).trans inter_subset_right
    refine ⟨image h '' S, hfin.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      rcases hpc A hA with ⟨γ, hc, hi, rfl, hsubF, hr⟩ | ⟨f, hf, rfl, hfr⟩
      · have hm : MapsTo γ (Icc 0 1) (cell F) := mapsTo_iff_image_subset.2 hsubF
        exact Or.inl ⟨h ∘ γ, (hh F hF4).2.comp hc hm, (hh F hF4).1.injOn.comp hi hm,
          image_comp h γ _, ((hh F hF4).1.mapsTo.mono_left hsubF).image_subset,
          fun t ht => (hh.apply_mem_rim_iff hF4 (hm ht)).trans (hr t ht)⟩
      · have hm : ∀ z, f z ∈ cell F := fun z => (hfr (mem_range_self z)).1
        refine Or.inr ⟨h ∘ f, ?_, range_comp h f, ?_⟩
        · exact (((hh F hF4).2.comp_continuous hf.continuous hm).isClosedEmbedding
            fun a b hab => hf.injective ((hh F hF4).1.injOn (hm a) (hm b) hab)).isEmbedding
        · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨(hh F hF4).1.mapsTo (hm z),
            fun hr => (hfr (mem_range_self z)).2 ((hh.apply_mem_rim_iff hF4 (hm z)).1 hr)⟩
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      change Disjoint (h '' A) (h '' B)
      rw [disjoint_iff_inter_eq_empty, ← (hh F hF4).1.injOn.image_inter (hAF A hA) (hAF B hB),
        (show Disjoint A B from hdis hA hB fun e => hne (e ▸ rfl)).inter_eq, image_empty]
    · rw [← hh.image_inter_cell hcard hsub hF4, ← hS, image_sUnion]

/-- Curves go to curves. -/
theorem IsCellHomeo.curveAt_image (hh : IsCellHomeo 4 h) (hcard : ∀ t ∈ T, t.card ≤ 4)
    (hτ : τ ⊆ polyhedron T) (hs : s.card ≤ 4) (hx : x ∈ cell s) :
    curveAt (h '' τ) s (h x) = h '' curveAt τ s x := by
  rw [curveAt, curveAt, ← hh.image_inter_rim hcard hτ hs,
    hh.image_connectedComponentIn hs (inter_subset_right.trans (rim_subset_cell s)) x hx]

/-- Regions go to regions. -/
theorem IsCellHomeo.region_image (hh : IsCellHomeo 4 h) (hs : s.card ≤ 4) {c : Set (V → ℝ)}
    (hc : c ⊆ rim s) {q : V → ℝ} (hq : q ∈ rim s) :
    region s (h '' c) (h q) = h '' region s c q := by
  have hb := hh.bijOn_rim (s := s) (by omega)
  rw [region, region, hb.injOn.image_sdiff_subset
      ((connectedComponentIn_subset _ _).trans sdiff_subset),
    hh.image_connectedComponentIn hs (sdiff_subset.trans (rim_subset_cell s)) q hq.1,
    hb.injOn.image_sdiff_subset hc, hb.image_eq]

/-- Radial pieces go to radial pieces. -/
theorem image_image2_radial
    (hrad : ∀ p ∈ rim s, ∀ t ∈ Icc (0 : ℝ) 1, h (radial s t p) = radial s t (h p))
    {I : Set ℝ} (hI : I ⊆ Icc 0 1) {A : Set (V → ℝ)} (hA : A ⊆ rim s) :
    h '' image2 (radial s) I A = image2 (radial s) I (h '' A) := by
  rw [image_image2, image2_image_right]
  exact image2_congr fun t ht p hp => hrad p (hA hp) t (hI ht)

variable {q : Finset V → V → ℝ} {r : Finset V → Set (V → ℝ) → ℝ}

/-- **Fill data and fills go to fill data and fills.** -/
theorem IsCellHomeo.image_fill (hh : IsCellHomeo 4 h) (hcard : ∀ t ∈ T, t.card ≤ 4)
    (hrad : ∀ s ∈ T, ∀ p ∈ rim s, ∀ t ∈ Icc (0 : ℝ) 1, h (radial s t p) = radial s t (h p))
    (hτ : τ ⊆ polyhedron T) (hd : IsFillData T τ q r) :
    IsFillData T (h '' τ) (fun s => h (q s)) (fun s c => r s (rim s ∩ h ⁻¹' c)) ∧
      fill T (h '' τ) (fun s => h (q s)) (fun s c => r s (rim s ∩ h ⁻¹' c)) =
        h '' fill T τ q r := by
  have hb : ∀ s ∈ T, BijOn h (rim s) (rim s) := fun s hs =>
    hh.bijOn_rim ((hcard s hs).trans (by norm_num))
  have hτr : ∀ s ∈ T, h '' τ ∩ rim s = h '' (τ ∩ rim s) := fun s hs =>
    (hh.image_inter_rim hcard hτ (hcard s hs)).symm
  have hcu : ∀ s x, curveAt τ s x ⊆ rim s := fun s x =>
    (connectedComponentIn_subset _ _).trans inter_subset_right
  have hc : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, curveAt (h '' τ) s (h x) = h '' curveAt τ s x :=
    fun s hs x hx => hh.curveAt_image hcard hτ (hcard s hs) hx.2.1
  have hr : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s,
      rim s ∩ h ⁻¹' curveAt (h '' τ) s (h x) = curveAt τ s x := fun s hs x hx => by
    rw [hc s hs x hx, inter_comm, (hb s hs).injOn.preimage_image_inter (hcu s x)]
  have hreg : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s,
      region s (curveAt (h '' τ) s (h x)) (h (q s)) = h '' region s (curveAt τ s x) (q s) :=
    fun s hs x hx => by
      rw [hc s hs x hx, hh.region_image (hcard s hs) (hcu s x) (hd.marker_mem s hs).1]
  refine ⟨⟨fun s hs => ⟨(hb s hs).mapsTo (hd.marker_mem s hs).1, fun hm => ?_⟩,
    fun s hs y hy => ?_, fun s hs y hy z hz hlt => ?_⟩, ?_⟩
  · obtain ⟨x, hx, hxe⟩ := (hτr s hs).le ⟨hm, (hb s hs).mapsTo (hd.marker_mem s hs).1⟩
    exact (hd.marker_mem s hs).2 ((hb s hs).injOn hx.2 (hd.marker_mem s hs).1 hxe ▸ hx.1)
  · obtain ⟨x, hx, rfl⟩ := (hτr s hs).le hy
    simp only [hr s hs x hx]
    exact hd.depth_mem s hs x hx
  · obtain ⟨x, hx, rfl⟩ := (hτr s hs).le hy
    obtain ⟨x', hx', rfl⟩ := (hτr s hs).le hz
    rw [hreg s hs x hx, hreg s hs x' hx'] at hlt
    simp only [hr s hs x hx, hr s hs x' hx']
    refine hd.depth_lt s hs x hx x' hx' ⟨?_, fun hle => hlt.2 (image_mono hle)⟩
    exact ((hb s hs).injOn.image_subset_image_iff sdiff_subset sdiff_subset).1 hlt.1
  · simp only [fill, image_iUnion₂, image_union]
    refine iUnion₂_congr fun s hs => ?_
    rw [hτr s hs, biUnion_image]
    refine iUnion₂_congr fun x hx => ?_
    have hd' := hd.depth_mem s hs x hx
    have hI : Icc (r s (curveAt τ s x)) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hd'.1.le
    simp only [hr s hs x hx]
    rw [hc s hs x hx, hh.region_image (hcard s hs) (hcu s x) (hd.marker_mem s hs).1,
      image_image2_radial (hrad s hs) hI (hcu s x)]
    congr 1
    rw [image_image, image_image]
    exact image_congr fun p hp =>
      ((hrad s hs) p hp.1 _ ⟨hd'.1.le, hd'.2.le⟩).symm

/-- Bad spheres go to bad spheres. -/
theorem IsCellHomeo.isBadSphere_image (hh : IsCellHomeo 4 h) (hT : IsManifoldComplex T)
    {S : Set (V → ℝ)} (hS : IsBadSphere T S) : IsBadSphere T (h '' S) := by
  obtain ⟨H, hH⟩ := hh.exists_homeomorph hT.finite_star fun t ht => (hT.card_eq t ht).le
  obtain ⟨c, hc, rfl, hbad⟩ := hS
  refine ⟨H ∘ c, H.isOpenEmbedding.comp hc, ?_, fun hb => hbad ?_⟩
  · simp only [← range_comp, Function.comp_def, hH]
  · rw [show (range fun x => (H ∘ c) (x, (0 : ℝ))) = H '' range fun x => c (x, 0) from
      range_comp H fun x => c (x, (0 : ℝ))] at hb
    exact (Manifold3.Transport.boundsBall_image_iff H).1 hb

/-- **Bad fills go to bad fills.** -/
theorem IsCellHomeo.hasBadFill_image (hh : IsCellHomeo 4 h) (hT : IsManifoldComplex T)
    (hrad : ∀ s ∈ T, ∀ p ∈ rim s, ∀ t ∈ Icc (0 : ℝ) 1, h (radial s t p) = radial s t (h p))
    (hτ : IsTrace T τ) (hb : HasBadFill T τ) : HasBadFill T (h '' τ) := by
  obtain ⟨q, r, hd, hbad⟩ := hb
  obtain ⟨hd', hfill⟩ := hh.image_fill (fun t ht => (hT.card_eq t ht).le) hrad
    (fun p hp => (hτ.subset_interior hp).1) hd
  exact ⟨_, _, hd', hfill ▸ hh.isBadSphere_image hT hbad⟩

end EquivariantSphere

end
