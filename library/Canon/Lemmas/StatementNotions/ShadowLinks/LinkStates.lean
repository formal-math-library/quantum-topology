/-
The states of a link at the boundary of a polyhedron with listed triangles.
-/
import Canon.Lemmas.StatementNotions.ShadowLinks.ListedRegions

/-!
# Coloured links at the boundary of listed triangles

The boundary of a polyhedron with listed triangles consists of the edges in one triangle.  A
colouring of its components is given by the colours of its vertices, and a state is a colouring of
the regions in which each triangle has the colours of its vertices on the boundary.

## Main results

* `StatementNotions.ShadowLinks.IsRegionTable.closure_sheet`: the closures of the regions.
* `StatementNotions.ShadowLinks.IsRegionTable.mem_linkStates_iff`: the states.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex SpineModel SpineModels FurtherTheory

namespace StatementNotions.ShadowLinks

variable {n : ℕ} {κ : Type*} {Δ : Finset (Finset (Fin n))} {x : Fin n → ℝ}

/-- The boundary: the points of the edges in one triangle. -/
theorem mem_boundary_listed (hΔ : ∀ t ∈ Δ, t.card = 3) : x ∈ ((listed Δ).boundary 2).space ↔
    x ∈ (listed Δ).space ∧ ∃ u, u.card = 2 ∧ degree Δ u = 1 ∧ labels x ⊆ u := by
  have hfree : ∀ u : Finset (Fin n), (∃! w, w ∈ (cells Δ).faces ∧ u ⊆ w ∧ w.card = 3) ↔
      degree Δ u = 1 := fun u => by
    have h3 : ∀ w, w ∈ (cells Δ).faces ∧ u ⊆ w ∧ w.card = 3 ↔ w ∈ Δ.filter fun t => u ⊆ t := by
      intro w
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, t, ht, hwt⟩, hu, h3⟩
        rw [Finset.eq_of_subset_of_card_le hwt (by rw [h3, hΔ t ht])]
        exact ⟨ht, hu.trans hwt⟩
      · exact fun ⟨hw, hu⟩ => ⟨⟨Finset.card_pos.1 (by rw [hΔ w hw]; norm_num), w, hw, subset_rfl⟩,
          hu, hΔ w hw⟩
    rw [degree, Finset.card_eq_one]
    simp only [h3, Finset.eq_singleton_iff_unique_mem]
    rfl
  rw [listed, boundary_realise, mem_space_realise_iff, mem_space_realise_iff]
  constructor
  · rintro ⟨h0, h1, hx, u, -, hxu, h2, hu⟩
    exact ⟨⟨h0, h1, hx⟩, u, h2, (hfree u).1 hu, hxu⟩
  · rintro ⟨⟨h0, h1, hx⟩, u, h2, hu, hxu⟩
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hu
    have ht : t ∈ Δ.filter fun t => u ⊆ t := ht ▸ Finset.mem_singleton_self t
    exact ⟨h0, h1, hx, u, ⟨Finset.card_pos.1 (by omega), t, (Finset.mem_filter.1 ht)⟩, hxu, h2,
      (hfree u).2 hu⟩

/-- The labels of a vertex. -/
theorem labels_corner (i : Fin n) : labels (corner i : Fin n → ℝ) = {i} := by
  ext m
  simp [mem_labels, corner, Pi.single_apply]

/-- **The vertices of the boundary** are the ends of the edges in one triangle. -/
theorem corner_mem_boundary_iff (hΔ : ∀ t ∈ Δ, t.card = 3) {i : Fin n} :
    corner i ∈ ((listed Δ).boundary 2).space ↔ ∃ j, i ≠ j ∧ degree Δ {i, j} = 1 := by
  rw [mem_boundary_listed hΔ, labels_corner]
  constructor
  · rintro ⟨-, u, h2, hu, hi⟩
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < u.card) i
    refine ⟨j, hji.symm, ?_⟩
    rwa [Finset.eq_of_subset_of_card_le (Finset.insert_subset (hi (by simp))
      (Finset.singleton_subset_iff.2 hj)) (by rw [h2, Finset.card_pair hji.symm])]
  · rintro ⟨j, hij, h⟩
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
    have ht : t ∈ Δ.filter fun t => {i, j} ⊆ t := ht ▸ Finset.mem_singleton_self t
    obtain ⟨ht, hs⟩ := Finset.mem_filter.1 ht
    refine ⟨mem_space_listed.2 ⟨fun m => ?_, by simp [corner], t, ht, ?_⟩, {i, j},
      Finset.card_pair hij, h, by simp⟩
    · rw [corner, Pi.single_apply]
      split_ifs <;> norm_num
    · rw [labels_corner]
      exact Finset.singleton_subset_iff.2 (hs (by simp))

/-- A point of the boundary is joined in it to the vertices of its edge. -/
theorem exists_mk_corner_eq (hΔ : ∀ t ∈ Δ, t.card = 3) (p : ((listed Δ).boundary 2).space)
    {i : Fin n} (hi : i ∈ labels p.1) : ∃ h : corner i ∈ ((listed Δ).boundary 2).space,
      ConnectedComponents.mk ⟨corner i, h⟩ = ConnectedComponents.mk p := by
  obtain ⟨hp, u, h2, hu, hpu⟩ := (mem_boundary_listed hΔ).1 p.2
  obtain ⟨h0, h1, s, hs, -⟩ := mem_space_listed.1 hp
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hu
  have ht : t ∈ Δ.filter fun t => u ⊆ t := ht ▸ Finset.mem_singleton_self t
  obtain ⟨ht, hut⟩ := Finset.mem_filter.1 ht
  have hseg : segment ℝ (corner i) p.1 ⊆ ((listed Δ).boundary 2).space := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have e : ∀ m, (a • (corner i : Fin n → ℝ) + b • p.1) m =
        a * (if m = i then 1 else 0) + b * p.1 m := fun m => by
      simp [corner, Pi.single_apply]
    have hl : labels (a • (corner i : Fin n → ℝ) + b • p.1) ⊆ u := fun m hm => by
      by_contra hmu
      have hm' : p.1 m = 0 := by
        by_contra hn
        exact hmu (hpu (mem_labels.2 hn))
      refine mem_labels.1 hm ?_
      rw [e, hm', if_neg (by rintro rfl; exact hmu (hpu hi))]
      ring
    refine (mem_boundary_listed hΔ).2 ⟨mem_space_listed.2 ⟨fun m => ?_, ?_, t, ht, hl.trans hut⟩,
      u, h2, hu, hl⟩
    · rw [e]
      have := mul_nonneg hb (h0 m)
      split_ifs <;> linarith
    · simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
      simp [hab]
  have hj := JoinedIn.of_segment_subset hseg
  exact ⟨hj.source_mem, (ConnectedComponents.coe_eq_coe'.2
    (pathComponent_subset_component _ hj.joined_subtype)).symm⟩

/-- Vertices joined by an edge in one triangle lie in one component of the boundary. -/
theorem mk_corner_eq_mk_corner (hΔ : ∀ t ∈ Δ, t.card = 3) {i j : Fin n}
    (hij : i = j ∨ degree Δ {i, j} = 1) (hi : corner i ∈ ((listed Δ).boundary 2).space)
    (hj : corner j ∈ ((listed Δ).boundary 2).space) :
    ConnectedComponents.mk (⟨corner i, hi⟩ : ((listed Δ).boundary 2).space) =
      ConnectedComponents.mk ⟨corner j, hj⟩ := by
  obtain rfl | hne := eq_or_ne i j
  · rfl
  have h := hij.resolve_left hne
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
  have ht : t ∈ Δ.filter fun t => {i, j} ⊆ t := ht ▸ Finset.mem_singleton_self t
  obtain ⟨ht, hs⟩ := Finset.mem_filter.1 ht
  obtain ⟨hp, hl⟩ := mem_space_edge ht (hs (by simp)) (hs (by simp)) hne
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hp' := (mem_boundary_listed hΔ).2 ⟨hp, {i, j}, Finset.card_pair hne, h, hl.subset⟩
  obtain ⟨_, hi'⟩ := exists_mk_corner_eq hΔ ⟨_, hp'⟩ (i := i) (by rw [hl]; simp)
  obtain ⟨_, hj'⟩ := exists_mk_corner_eq hΔ ⟨_, hp'⟩ (i := j) (by rw [hl]; simp)
  exact hi'.trans hj'.symm

namespace IsRegionTable

variable {c : Finset (Fin n) → κ} {L : κ → List (Finset (Fin n))} (h : IsRegionTable Δ c L)

include h

/-- **The closure of a region** is the union of its triangles. -/
theorem closure_sheet (r : κ) : closure (sheet Δ c r) =
    {x | x ∈ (listed Δ).space ∧ ∃ t ∈ Δ, c t = r ∧ labels x ⊆ t} := by
  refine subset_antisymm (closure_minimal (fun x ⟨hx, _, hr⟩ => ⟨hx, hr⟩) ?_) ?_
  · have e : {x | x ∈ (listed Δ).space ∧ ∃ t ∈ Δ, c t = r ∧ labels x ⊆ t} = (listed Δ).space ∩
        ⋃ t ∈ {t : Finset (Fin n) | t ∈ Δ ∧ c t = r}, ⋂ i ∈ {i | i ∉ t}, {x | x i = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, exists_prop, and_assoc]
      refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ =>
        and_congr_right fun _ => ?_
      simp only [Finset.subset_iff, mem_labels]
      exact forall_congr' fun i => not_imp_comm
    rw [e]
    exact (isCompact_space_of_finite_faces (finite_faces_listed Δ)).isClosed.inter
      ((toFinite _).isClosed_biUnion fun t _ => isClosed_biInter fun i _ =>
        isClosed_eq (continuous_apply i) continuous_const)
  · rintro x ⟨hx, t, ht, hr, hxt⟩
    obtain ⟨h0, h1, -⟩ := mem_space_listed.1 hx
    have hne : t.Nonempty := Finset.card_pos.1 (by rw [h.card_eq t ht]; norm_num)
    let z := (t.image corner).centroid ℝ id
    have hlim : Tendsto (fun a : ℝ => x + a • (z - x)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun a : ℝ => x + a • (z - x) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with a ⟨ha, ha'⟩
    have e : ∀ m, (x + a • (z - x)) m =
        (1 - a) * x m + a * if m ∈ t then (t.card : ℝ)⁻¹ else 0 := fun m => by
      simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        centroid_image_apply hne]
      ring
    have hl : labels (x + a • (z - x)) = t := by
      ext m
      rw [mem_labels, e]
      constructor
      · intro hm
        by_contra hmt
        have : x m = 0 := by
          by_contra hn
          exact hmt (hxt (mem_labels.2 hn))
        simp [hmt, this] at hm
      · intro hm
        have := mul_nonneg (sub_nonneg.2 ha'.le) (h0 m)
        have : 0 < a * (t.card : ℝ)⁻¹ := by positivity
        rw [if_pos hm]
        linarith
    refine ⟨mem_space_listed.2 ⟨fun m => ?_, ?_, t, ht, hl.subset⟩, by rw [hl]; exact .inl ht,
      t, ht, hr, hl.subset⟩
    · rw [e]
      have := mul_nonneg (sub_nonneg.2 ha'.le) (h0 m)
      split_ifs <;> positivity
    · simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
      simp [hne.ne_empty]

/-- **The states** of a link: each triangle has the colours of its vertices on the boundary. -/
theorem mem_linkStates_iff {ι : Type*} {φ : κ → ι}
    {b : ConnectedComponents ((listed Δ).boundary 2).space → ι} :
    φ ∘ h.regionsEquiv ∈ linkStates (listed Δ) b ↔ ∀ t ∈ Δ, ∀ i ∈ t,
      ∀ hi : corner i ∈ ((listed Δ).boundary 2).space,
        φ (c t) = b (⟨corner i, hi⟩ : ((listed Δ).boundary 2).space) := by
  have hY : ∀ (x : Fin n → ℝ) (Y : Regions (listed Δ).space), x ∈ closure Y.1 ↔
      x ∈ (listed Δ).space ∧ ∃ t ∈ Δ, c t = h.regionsEquiv Y ∧ labels x ⊆ t := fun x Y => by
    rw [h.coe_eq_sheet Y, h.closure_sheet]
    rfl
  constructor
  · intro hφ t ht i hi hiL
    have := hφ ⟨corner i, hiL⟩ (h.regionsEquiv.symm (c t)) ((hY _ _).2
      ⟨((mem_boundary_listed h.card_eq).1 hiL).1, t, ht, by simp,
        by simpa [labels_corner] using hi⟩)
    simpa using this
  · intro hφ p Y hpY
    obtain ⟨hp, t, ht, hr, hpt⟩ := (hY _ _).1 hpY
    obtain ⟨i, hi⟩ : (labels p.1).Nonempty := by
      by_contra hn
      obtain ⟨-, h1, -⟩ := mem_space_listed.1 hp
      refine zero_ne_one (α := ℝ) (h1 ▸ (Finset.sum_eq_zero fun i _ => ?_).symm)
      by_contra hi
      exact hn ⟨i, mem_labels.2 hi⟩
    obtain ⟨hiL, e⟩ := exists_mk_corner_eq h.card_eq p hi
    rw [Function.comp_apply, ← hr]
    exact (hφ t ht i (hpt hi) hiL).trans (congrArg b e)

end IsRegionTable

end StatementNotions.ShadowLinks

end
