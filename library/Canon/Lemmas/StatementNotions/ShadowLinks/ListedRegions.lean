/-
The regions of a polyhedron with listed triangles.
-/
import Canon.Lemmas.StatementNotions.ShadowLinks.ListedPoints
import Canon.Topology.PiecewiseLinear.Shadow.ModularStateSum

/-!
# Regions of polyhedra with listed triangles

The regions are the classes of triangles that are linked across the edges in two triangles.  A table
gives the class of each triangle, and for each class a chain of its triangles.  The Euler
characteristics and the colours are read off it.

## Main definitions

* `StatementNotions.ShadowLinks.IsRegionTable`: tables of regions.
* `StatementNotions.ShadowLinks.IsRegionTable.regionsEquiv`: the regions.

## Main results

* `StatementNotions.ShadowLinks.IsRegionTable.two_mul_regionEuler`: their Euler characteristics.
* `StatementNotions.ShadowLinks.IsRegionTable.faceColour_eq`: their colours.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex SpineModel SpineModels FurtherTheory

namespace StatementNotions.ShadowLinks

variable {n : ℕ} {κ : Type*}

/-- A table of the regions of a polyhedron with the triangles `Δ`: the region `c t` of each triangle
and a chain `L r` of the triangles of each region, in which neighbours have an edge in common that
lies in no other triangle. -/
structure IsRegionTable (Δ : Finset (Finset (Fin n))) (c : Finset (Fin n) → κ)
    (L : κ → List (Finset (Fin n))) : Prop where
  four_le : 4 ≤ n
  card_eq : ∀ t ∈ Δ, t.card = 3
  exists_edge : ∀ t ∈ Δ, ∀ i ∈ t, ∃ s ∈ Δ, ∃ j ∈ s, i ∈ s ∧ i ≠ j ∧ degree Δ {i, j} ≠ 2
  mem_chain : ∀ t ∈ Δ, t ∈ L (c t)
  of_mem_chain : ∀ r, L r ≠ [] ∧ ∀ t ∈ L r, t ∈ Δ ∧ c t = r
  isChain : ∀ r, (L r).IsChain fun s t => (s ∩ t).card = 2 ∧ degree Δ (s ∩ t) = 2
  region_eq : ∀ s ∈ Δ, ∀ t ∈ Δ, (s ∩ t).card = 2 → degree Δ (s ∩ t) = 2 → c s = c t

/-- The inner points of a region and of its edges in two triangles. -/
def sheet (Δ : Finset (Finset (Fin n))) (c : Finset (Fin n) → κ) (r : κ) : Set (Fin n → ℝ) :=
  {x | x ∈ (listed Δ).space ∧ IsInner Δ (labels x) ∧ ∃ t ∈ Δ, c t = r ∧ labels x ⊆ t}

/-- The points of one triangle that have disc neighbourhoods. -/
def patch (Δ : Finset (Finset (Fin n))) (t : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ (listed Δ).space ∧ IsInner Δ (labels x) ∧ labels x ⊆ t}

/-- The barycentre of a face. -/
theorem centroid_image_apply {u : Finset (Fin n)} (hu : u.Nonempty) (m : Fin n) :
    (u.image corner).centroid ℝ id m = if m ∈ u then (u.card : ℝ)⁻¹ else 0 := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (hu.image _)), Finset.sum_apply,
    Finset.sum_image corner_injective.injOn]
  simp [corner, Pi.single_apply, Finset.card_image_of_injective _ corner_injective]

variable {Δ : Finset (Finset (Fin n))}

/-- The labels of a barycentre are those of its face. -/
theorem labels_centroid {u : Finset (Fin n)} (hu : u.Nonempty) :
    labels ((u.image corner).centroid ℝ id) = u := by
  ext m
  rw [mem_labels, centroid_image_apply hu]
  simp [hu.ne_empty]

/-- Barycentres of faces lie in the polyhedron. -/
theorem centroid_mem_space {u t : Finset (Fin n)} (hu : u.Nonempty) (ht : t ∈ Δ) (hut : u ⊆ t) :
    (u.image corner).centroid ℝ id ∈ (listed Δ).space := by
  refine mem_space_listed.2 ⟨fun m => ?_, ?_, t, ht, by rwa [labels_centroid hu]⟩
  · rw [centroid_image_apply hu]
    split_ifs <;> positivity
  · simp only [centroid_image_apply hu]
    simp [hu.ne_empty]

/-- A patch is connected. -/
theorem isPreconnected_patch {t : Finset (Fin n)} (ht : t ∈ Δ) (h3 : t.card = 3) :
    IsPreconnected (patch Δ t) := by
  have hne : t.Nonempty := Finset.card_pos.1 (by omega)
  have hb : (t.image corner).centroid ℝ id ∈ patch Δ t :=
    ⟨centroid_mem_space hne ht subset_rfl, by rw [labels_centroid hne]; exact .inl ht,
      by rw [labels_centroid hne]⟩
  have star : StarConvex ℝ ((t.image corner).centroid ℝ id) (patch Δ t) := by
    rintro y ⟨hy, hi, hyt⟩ a b ha hb' hab
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using ⟨hy, hi, hyt⟩
    obtain ⟨h0, h1, -⟩ := mem_space_listed.1 hy
    have e : ∀ m, (a • (t.image corner).centroid ℝ id + b • y) m =
        a * (if m ∈ t then (t.card : ℝ)⁻¹ else 0) + b * y m := fun m => by
      simp [centroid_image_apply hne]
    have hl : labels (a • (t.image corner).centroid ℝ id + b • y) = t := by
      ext m
      rw [mem_labels, e]
      constructor
      · intro h
        by_contra hm
        have : y m = 0 := by
          by_contra hn
          exact hm (hyt (mem_labels.2 hn))
        simp [hm, this] at h
      · intro hm
        have := mul_nonneg hb' (h0 m)
        have : 0 < a * (t.card : ℝ)⁻¹ := by positivity
        rw [if_pos hm]
        linarith
    refine ⟨mem_space_listed.2 ⟨fun m => ?_, ?_, t, ht, hl.subset⟩, by rw [hl]; exact .inl ht,
      hl.subset⟩
    · rw [e]
      have := mul_nonneg hb' (h0 m)
      split_ifs <;> positivity
    · simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
      simp [hne.ne_empty, hab]
  exact (star.isPathConnected hb).isConnected.isPreconnected

namespace IsRegionTable

variable {c : Finset (Fin n) → κ} {L : κ → List (Finset (Fin n))} (h : IsRegionTable Δ c L)

include h

/-- The points with disc neighbourhoods are those of the regions. -/
theorem mem_discPoints_iff_exists {x : Fin n → ℝ} :
    x ∈ discPoints (listed Δ).space ↔ ∃ r, x ∈ sheet Δ c r := by
  rw [mem_discPoints_iff h.four_le h.card_eq h.exists_edge]
  constructor
  · rintro ⟨hx, hi⟩
    obtain ⟨-, -, t, ht, hxt⟩ := mem_space_listed.1 hx
    exact ⟨c t, hx, hi, t, ht, rfl, hxt⟩
  · rintro ⟨r, hx, hi, -⟩
    exact ⟨hx, hi⟩

/-- The triangles at an inner face lie in one region. -/
theorem region_eq_of_subset {u s t : Finset (Fin n)} (hu : IsInner Δ u) (hs : s ∈ Δ) (ht : t ∈ Δ)
    (hus : u ⊆ s) (hut : u ⊆ t) : c s = c t := by
  have h3 := h.card_eq
  rcases hu with hu | ⟨h2, hd⟩
  · rw [← Finset.eq_of_subset_of_card_le hus (by rw [h3 _ hs, h3 _ hu]),
      Finset.eq_of_subset_of_card_le hut (by rw [h3 _ ht, h3 _ hu])]
  · by_cases hst : s = t
    · rw [hst]
    have hi : s ∩ t = u := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter hus hut) ?_).symm
      have hlt : (s ∩ t).card < s.card := Finset.card_lt_card
        ⟨Finset.inter_subset_left, fun hsub => hst (Finset.eq_of_subset_of_card_le
          (hsub.trans Finset.inter_subset_right) (by rw [h3 _ hs, h3 _ ht]))⟩
      rw [h3 _ hs] at hlt
      omega
    exact h.region_eq s hs t ht (hi ▸ h2) (hi ▸ hd)

/-- Regions are connected. -/
theorem isPreconnected_sheet (r : κ) : IsPreconnected (sheet Δ c r) := by
  have e : sheet Δ c r = ⋃ t ∈ {t | t ∈ L r}, patch Δ t := by
    ext x
    simp only [sheet, patch, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hx, hi, t, ht, rfl, hxt⟩
      exact ⟨t, h.mem_chain t ht, hx, hi, hxt⟩
    · rintro ⟨t, ht, hx, hi, hxt⟩
      obtain ⟨ht, hr⟩ := (h.of_mem_chain r).2 t ht
      exact ⟨hx, hi, t, ht, hr, hxt⟩
  rw [e]
  let A : Finset (Fin n) → Finset (Fin n) → Prop := fun s t => s ∈ L r ∧ t ∈ L r ∧
    (s ∩ t).card = 2 ∧ degree Δ (s ∩ t) = 2
  have : Std.Symm A := ⟨fun s t ⟨hs, ht, h2, hd⟩ =>
    ⟨ht, hs, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩⟩
  have hchain : (L r).IsChain (Relation.ReflTransGen A) :=
    (h.isChain r).imp_of_mem_imp fun s t hs ht h' => .single ⟨hs, ht, h'⟩
  have hall := List.Pairwise.forall_of_forall (fun _ _ => Relation.ReflTransGen.refl)
    (List.isChain_iff_pairwise.1 hchain)
  refine IsPreconnected.biUnion_of_reflTransGen (fun t ht => isPreconnected_patch
    ((h.of_mem_chain r).2 t ht).1 (h.card_eq t ((h.of_mem_chain r).2 t ht).1)) fun s hs t ht => ?_
  refine Relation.ReflTransGen.mono ?_ _ _ (hall hs ht)
  rintro s t ⟨hs, ht, h2, hd⟩
  have hne : (s ∩ t).Nonempty := Finset.card_pos.1 (by omega)
  have hl := labels_centroid (n := n) hne
  have hi : IsInner Δ (labels (((s ∩ t).image corner).centroid ℝ id)) := by
    rw [hl]; exact .inr ⟨h2, hd⟩
  have hx := centroid_mem_space hne ((h.of_mem_chain r).2 s hs).1 Finset.inter_subset_left
  exact ⟨⟨_, ⟨hx, hi, by rw [hl]; exact Finset.inter_subset_left⟩, hx, hi,
    by rw [hl]; exact Finset.inter_subset_right⟩, hs⟩

/-- **The sheets are the regions.** -/
theorem regionAt_eq_sheet {r : κ} {x : Fin n → ℝ} (hx : x ∈ sheet Δ c r) :
    regionAt (listed Δ).space x = sheet Δ c r := by
  classical
  let U : Set (Fin n → ℝ) := ⋃ u ∈ {u : Finset (Fin n) | IsInner Δ u ∧ ∃ t ∈ Δ, c t = r ∧ u ⊆ t},
    ⋂ i ∈ u, {x | x i ≠ 0}
  let K : Set (Fin n → ℝ) := ⋃ t ∈ {t : Finset (Fin n) | t ∈ Δ ∧ c t = r},
    ⋂ i ∈ {i | i ∉ t}, {x | x i = 0}
  have hU : IsOpen U := isOpen_biUnion fun u _ => isOpen_biInter_finset fun i _ =>
    isOpen_ne_fun (continuous_apply i) continuous_const
  have hK : IsClosed K := (toFinite _).isClosed_biUnion fun t _ => isClosed_biInter fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const
  refine regionAt_eq (h.isPreconnected_sheet r) hx
    (fun y hy => h.mem_discPoints_iff_exists.2 ⟨r, hy⟩) hU hK (fun y ⟨_, hi, ht⟩ => ?_)
    (fun y ⟨_, _, t, ht, hr, hyt⟩ => ?_) (fun y ⟨hy, hyU⟩ => ?_) fun y ⟨hy, hyK⟩ => ?_
  · exact mem_biUnion (x := labels y) ⟨hi, ht⟩ (mem_iInter₂.2 fun i hi => mem_labels.1 hi)
  · refine mem_biUnion (x := t) ⟨ht, hr⟩ (mem_iInter₂.2 fun i hi => ?_)
    by_contra hn
    exact hi (hyt (mem_labels.2 hn))
  · obtain ⟨s, hyX, hi, t, ht, hs, hyt⟩ := h.mem_discPoints_iff_exists.1 hy
    obtain ⟨u, ⟨hu, t', ht', hr, hut⟩, hyu⟩ := mem_iUnion₂.1 hyU
    have huy : u ⊆ labels y := fun i hi => mem_labels.2 (mem_iInter₂.1 hyu i hi)
    exact ⟨hyX, hi, t, ht, (h.region_eq_of_subset hu ht ht' (huy.trans hyt) hut).trans hr, hyt⟩
  · obtain ⟨s, hyX, hi, -⟩ := h.mem_discPoints_iff_exists.1 hy
    obtain ⟨t, ⟨ht, hr⟩, hyt⟩ := mem_iUnion₂.1 hyK
    refine ⟨hyX, hi, t, ht, hr, fun i hi => ?_⟩
    by_contra hn
    exact mem_labels.1 hi (mem_iInter₂.1 hyt i hn)

/-- The barycentre of an inner face lies in the region of the triangles at it. -/
theorem centroid_mem_sheet_iff {u t : Finset (Fin n)} (hu : IsInner Δ u) (ht : t ∈ Δ)
    (hut : u ⊆ t) {r : κ} : (u.image corner).centroid ℝ id ∈ sheet Δ c r ↔ c t = r := by
  have hne : u.Nonempty := by
    rcases hu with hu | ⟨hu, -⟩
    · exact Finset.card_pos.1 (by rw [h.card_eq u hu]; norm_num)
    · exact Finset.card_pos.1 (by omega)
  have hl := labels_centroid (n := n) hne
  constructor
  · rintro ⟨-, -, s, hs, rfl, hus⟩
    exact h.region_eq_of_subset hu ht hs hut (hl ▸ hus)
  · rintro rfl
    exact ⟨centroid_mem_space hne ht hut, by rwa [hl], t, ht, rfl, by rwa [hl]⟩

/-- Each region has a triangle. -/
theorem exists_mem_sheet (r : κ) : ∃ t ∈ Δ, c t = r ∧ (t.image corner).centroid ℝ id ∈
    sheet Δ c r := by
  obtain ⟨hne, hr⟩ := h.of_mem_chain r
  obtain ⟨t, htr⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨ht, hr⟩ := hr t htr
  exact ⟨t, ht, hr, (h.centroid_mem_sheet_iff (.inl ht) ht subset_rfl).2 hr⟩

/-- Different regions of the table are different sets. -/
theorem sheet_injective : Function.Injective (sheet Δ c) := fun r s hrs => by
  obtain ⟨t, ht, rfl, hx⟩ := h.exists_mem_sheet r
  exact (h.centroid_mem_sheet_iff (.inl ht) ht subset_rfl).1 (hrs ▸ hx)

/-- **The regions**, by the table. -/
def regionsEquiv : Regions (listed Δ).space ≃ κ :=
  (Equiv.ofBijective (fun r => (⟨sheet Δ c r, by
      obtain ⟨t, -, -, hx⟩ := h.exists_mem_sheet r
      exact ⟨_, h.mem_discPoints_iff_exists.2 ⟨r, hx⟩, (h.regionAt_eq_sheet hx).symm⟩⟩ :
        Regions (listed Δ).space))
    ⟨fun _ _ e => h.sheet_injective (congrArg Subtype.val e), fun ⟨_, x, hx, e⟩ => by
      obtain ⟨r, hr⟩ := h.mem_discPoints_iff_exists.1 hx
      exact ⟨r, Subtype.ext ((h.regionAt_eq_sheet hr).symm.trans e.symm)⟩⟩).symm

/-- The points of a region, by the table. -/
theorem coe_eq_sheet (Y : Regions (listed Δ).space) : Y.1 = sheet Δ c (h.regionsEquiv Y) :=
  congrArg Subtype.val (h.regionsEquiv.symm_apply_apply Y).symm

/-- **The colour of a triangle** is that of its region in the table. -/
theorem faceColour_eq {ι : Type*} (φ : κ → ι) (a : ι) {t : Finset (Fin n)} (ht : t ∈ Δ) :
    faceColour (φ ∘ h.regionsEquiv) a (t.image corner) = φ (c t) := by
  have hx := (h.centroid_mem_sheet_iff (.inl ht) ht subset_rfl).2 rfl
  have hd := h.mem_discPoints_iff_exists.2 ⟨_, hx⟩
  rw [faceColour, dif_pos hd, Function.comp_apply]
  congr 1
  rw [← Equiv.eq_symm_apply]
  exact Subtype.ext (h.regionAt_eq_sheet hx)

/-- The Euler characteristic of a region: the number of its triangles less that of its edges in two
triangles. -/
theorem regionEuler_eq [DecidableEq κ] (Y : Regions (listed Δ).space) :
    regionEuler (listed Δ) Y.1 = (Δ.filter fun t => c t = h.regionsEquiv Y).card -
      (((Δ.filter fun t => c t = h.regionsEquiv Y).biUnion fun t => t.powersetCard 2).filter
        fun u => degree Δ u = 2).card := by
  set r := h.regionsEquiv Y with hr
  set A := Δ.filter fun t => c t = r with hA
  set B := (A.biUnion fun t => t.powersetCard 2).filter fun u => degree Δ u = 2 with hB
  have hA3 : ∀ t ∈ A, t.card = 3 := fun t ht => h.card_eq t (Finset.mem_filter.1 ht).1
  have hB2 : ∀ u ∈ B, u.card = 2 := fun u hu => by
    obtain ⟨t, -, hu⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hu).1
    exact (Finset.mem_powersetCard.1 hu).2
  have hAB : Disjoint A B := Finset.disjoint_left.2 fun u hu hu' => by
    have := hA3 u hu
    rw [hB2 u hu'] at this
    omega
  have hset : {s : Finset (Fin n → ℝ) | s ∈ (listed Δ).faces ∧ s.centroid ℝ id ∈ Y.1} =
      ↑((A ∪ B).image fun u => u.image corner) := by
    ext s
    rw [h.coe_eq_sheet Y, ← hr]
    simp only [mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨hs, hx⟩
      obtain ⟨u, ⟨hne, -⟩, rfl⟩ := mem_faces_realise_iff.1 hs
      obtain ⟨-, hi, t, ht, hc, hut⟩ := hx
      rw [labels_centroid hne] at hi hut
      refine ⟨u, ?_, rfl⟩
      rcases hi with hu | ⟨h2, hd⟩
      · exact .inl (Finset.mem_filter.2 ⟨hu, (h.region_eq_of_subset (.inl hu) hu ht subset_rfl
          hut).trans hc⟩)
      · exact .inr (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨ht, hc⟩,
          Finset.mem_powersetCard.2 ⟨hut, h2⟩⟩, hd⟩)
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hi, t, ht, hut⟩ : IsInner Δ u ∧ ∃ t ∈ A, u ⊆ t := by
        rcases hu with hu | hu
        · exact ⟨.inl (Finset.mem_filter.1 hu).1, u, hu, subset_rfl⟩
        · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hu).1
          exact ⟨.inr ⟨hB2 u hu, (Finset.mem_filter.1 hu).2⟩, t, ht,
            (Finset.mem_powersetCard.1 hut).1⟩
      obtain ⟨ht, hc⟩ := Finset.mem_filter.1 ht
      have hx := (h.centroid_mem_sheet_iff hi ht hut).2 hc
      refine ⟨mem_faces_realise_iff.2 ⟨u, ⟨?_, t, ht, hut⟩, rfl⟩, hx⟩
      rcases hu with hu | hu
      · exact Finset.card_pos.1 (by rw [hA3 u hu]; norm_num)
      · exact Finset.card_pos.1 (by rw [hB2 u hu]; norm_num)
  have key := finsum_mem_coe_finset (fun s : Finset (Fin n → ℝ) => (-1 : ℤ) ^ (s.card + 1))
    ((A ∪ B).image fun u => u.image corner)
  rw [← hset] at key
  refine ((finsum_set_coe_eq_finsum_mem _).trans key).trans ?_
  rw [Finset.sum_image (Finset.image_injective corner_injective).injOn, Finset.sum_union hAB]
  simp only [Finset.card_image_of_injective _ corner_injective]
  rw [Finset.sum_congr rfl fun u hu => by rw [hA3 u hu], Finset.sum_congr (s₁ := B) rfl fun u hu =>
    by rw [hB2 u hu]]
  simp
  ring

/-- **Twice the Euler characteristic of a region**: a triangle with `e` edges in two triangles
counts `2 - e`. -/
theorem two_mul_regionEuler [DecidableEq κ] (Y : Regions (listed Δ).space) :
    2 * regionEuler (listed Δ) Y.1 = ∑ t ∈ Δ with c t = h.regionsEquiv Y,
      (2 - ((t.powersetCard 2).filter fun u => degree Δ u = 2).card : ℤ) := by
  rw [h.regionEuler_eq]
  set A := Δ.filter fun t => c t = h.regionsEquiv Y with hA
  set B := (A.biUnion fun t => t.powersetCard 2).filter fun u => degree Δ u = 2 with hB
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B)
    fun t u => u ⊆ t
  have h1 : ∀ t ∈ A, (B.bipartiteAbove (fun t u => u ⊆ t) t).card =
      ((t.powersetCard 2).filter fun u => degree Δ u = 2).card := fun t ht => by
    congr 1
    ext u
    simp only [Finset.bipartiteAbove, hB, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨s, -, -, h2⟩, hd⟩, hut⟩
      exact ⟨⟨hut, h2⟩, hd⟩
    · rintro ⟨⟨hut, h2⟩, hd⟩
      exact ⟨⟨⟨t, ht, hut, h2⟩, hd⟩, hut⟩
  have h2 : ∀ u ∈ B, (A.bipartiteBelow (fun t u => u ⊆ t) u).card = 2 := fun u hu => by
    obtain ⟨hu, hd⟩ := Finset.mem_filter.1 hu
    obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨hs, hr⟩ := Finset.mem_filter.1 hs
    obtain ⟨hus, h2⟩ := Finset.mem_powersetCard.1 hus
    rw [← hd, degree]
    congr 1
    ext t
    simp only [Finset.bipartiteBelow, hA, Finset.mem_filter]
    exact ⟨fun ⟨⟨ht, _⟩, hut⟩ => ⟨ht, hut⟩, fun ⟨ht, hut⟩ => ⟨⟨ht,
      (h.region_eq_of_subset (.inr ⟨h2, hd⟩) ht hs hut hus).trans hr⟩, hut⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at key
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, key]
  push_cast
  ring

/-- The triangles of one corner have one colour. -/
theorem eq_of_sameCorner {ι : Type*} {φ : κ → ι} {col : Finset (Fin n → ℝ) → ι}
    (hcol : ∀ t ∈ Δ, col (t.image corner) = φ (c t)) {w : Fin n → ℝ} {s t : Finset (Fin n → ℝ)}
    (hst : (listed Δ).SameCorner w s t) : col s = col t := by
  refine (isListed_listed Δ).eq_of_sameCorner h.card_eq (d := fun t => φ (c t)) hcol
    (fun s hs t ht i j hi hij h3 => ?_) hst
  have h2 : (s ∩ t).card = 2 := hi ▸ Finset.card_pair hij
  refine congrArg φ (h.region_eq s hs t ht h2 (le_antisymm ?_ ?_))
  · rw [hi, degree]
    simpa [Finset.insert_subset_iff, Nat.lt_succ_iff] using h3
  · have hne : s ≠ t := fun e => by
      rw [e, Finset.inter_self, h.card_eq t ht] at h2
      omega
    rw [degree, ← Finset.card_pair hne]
    refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.mem_filter.2 ⟨hs, Finset.inter_subset_left⟩
    · obtain rfl := Finset.mem_singleton.1 hu
      exact Finset.mem_filter.2 ⟨ht, Finset.inter_subset_right⟩

end IsRegionTable

end StatementNotions.ShadowLinks

end
