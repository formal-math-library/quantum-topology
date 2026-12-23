/-
The cells into which a cluster tree cuts the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Clusters

/-!
# The cells of a cluster tree

For a separation of the limit points the plane is eventually cut into the bodies of the clusters
with two or more points, one neck below each child of such a cluster, and the outside of the
largest zone.  The cells are disjoint, and the only moving point in a cell is the one point of
the neck below a child with one label.

## Main definitions

* `StableMappingClass.Moduli.Cluster.children`: the children of a cluster.
* `StableMappingClass.Moduli.Cluster.body`, `StableMappingClass.Moduli.Cluster.neck`: the cells.

## Main results

* `StableMappingClass.Moduli.Cluster.eventually_cells`: the cells cover and are disjoint.
* `StableMappingClass.Moduli.Cluster.eventually_points`: where the moving points are.
-/

open Filter Topology Set Metric

noncomputable section

namespace StableMappingClass.Moduli.Cluster

variable {α : Type*} {m : ℕ} (l : Ultrafilter α) (z : Fin m → α → ℂ)

/-- The children of a cluster. -/
def children (S : Finset (Fin m)) : Finset (Finset (Fin m)) := by
  classical exact S.image (child l z S)

/-- The zone of a cluster without the discs of its children. -/
def body (δ : ℝ) (S : Finset (Fin m)) (D : α) : Set ℂ :=
  {w ∈ zone z δ S D | ∀ T ∈ children l z S, w ∉ disc z δ S T D}

/-- The disc of a child without the zone of the child, when that has two or more points. -/
def neck (δ : ℝ) (S T : Finset (Fin m)) (D : α) : Set ℂ :=
  {w ∈ disc z δ S T D | 1 < T.card → w ∉ zone z δ T D}

variable {l z}

/-- The children are the sets of labels with one limit. -/
theorem mem_children {S T : Finset (Fin m)} :
    T ∈ children l z S ↔ ∃ i ∈ S, child l z S i = T := by
  classical
  simp [children]

/-- A child is a cluster and a proper subset. -/
theorem isCluster_of_mem_children (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S T : Finset (Fin m)} (hS : IsCluster l z S) (hcard : 1 < S.card)
    (hT : T ∈ children l z S) :
    IsCluster l z T ∧ T ⊂ S ∧ ∀ i ∈ T, child l z S i = T := by
  obtain ⟨i, hi, rfl⟩ := mem_children.1 hT
  exact ⟨hS.isCluster_child hz hcard hi, child_ssubset hz hcard i, fun j hj => child_eq_of_mem hj⟩

/-- A cluster other than the largest is a child of a cluster. -/
theorem exists_mem_children [NeZero m] (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {T : Finset (Fin m)} (hT : IsCluster l z T) (hne : T ≠ Finset.univ) :
    ∃ S, IsCluster l z S ∧ 1 < S.card ∧ T ∈ children l z S := by
  obtain ⟨S, i, hS, hcard, hi, -, hTi⟩ := hT.exists_parent hz hne
  exact ⟨S, hS, hcard, mem_children.2 ⟨i, hi, hTi⟩⟩

/-- **The cells.**  Eventually every point of the largest zone is in a body or a neck, each point
in at most one, and all lie in the largest zone. -/
theorem eventually_cells [NeZero m] (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    (hm : 1 < m) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖) :
    ∀ᶠ D in l,
      (∀ w ∈ zone z δ Finset.univ D, ∃ S, IsCluster l z S ∧ 1 < S.card ∧
        (w ∈ body l z δ S D ∨ ∃ T ∈ children l z S, w ∈ neck z δ S T D)) ∧
      (∀ S, IsCluster l z S → 1 < S.card → ∀ w,
        (w ∈ body l z δ S D ∨ ∃ T ∈ children l z S, w ∈ neck z δ S T D) →
        w ∈ zone z δ Finset.univ D ∧
          (∀ S', IsCluster l z S' → 1 < S'.card → (w ∈ body l z δ S' D ∨
            ∃ T ∈ children l z S', w ∈ neck z δ S' T D) → S' = S) ∧
          ∀ T ∈ children l z S, w ∈ disc z δ S T D → w ∉ body l z δ S D ∧
            ∀ T' ∈ children l z S, w ∈ disc z δ S T' D → T' = T) := by
  filter_upwards [eventually_zones hz hδ hδ' hsep] with D hD
  -- the owner of a point
  have hown : ∀ S, IsCluster l z S → 1 < S.card → ∀ w,
      (w ∈ body l z δ S D ∨ ∃ T ∈ children l z S, w ∈ neck z δ S T D) →
      w ∈ zone z δ S D ∧ ∀ S', IsCluster l z S' → 1 < S'.card → S' ⊂ S →
        w ∉ zone z δ S' D := by
    intro S hS hcard w hw
    obtain ⟨h1, h2, h3⟩ := hD S hS hcard
    have hwS : w ∈ zone z δ S D := by
      rcases hw with hw | ⟨T, hT, hw⟩
      · exact hw.1
      · obtain ⟨i, hi, rfl⟩ := mem_children.1 hT
        exact h2 i hi hw.1
    refine ⟨hwS, fun S' hS' hcard' hlt hw' => ?_⟩
    obtain ⟨i, hi⟩ := hS'.1
    have hwd : w ∈ disc z δ S (child l z S i) D := h1 S' hS' hcard' hlt i hi hw'
    rcases hw with hw | ⟨T, hT, hw⟩
    · exact hw.2 _ (mem_children.2 ⟨i, hlt.1 hi, rfl⟩) hwd
    · obtain ⟨j, hj, rfl⟩ := mem_children.1 hT
      by_cases hTT : child l z S j = child l z S i
      · rw [hTT] at hw
        have hc : 1 < (child l z S i).card :=
          hcard'.trans_le (Finset.card_le_card (hS'.subset_child hz hcard hlt hi))
        rcases (hS'.subset_child hz hcard hlt hi).eq_or_ssubset with he | hlt'
        · exact hw.2 hc (he ▸ hw')
        · obtain ⟨g1, g2, -⟩ := hD _ (hS.isCluster_child hz hcard (hlt.1 hi)) hc
          exact hw.2 hc (g2 i (mem_child (hlt.1 hi)) (g1 S' hS' hcard' hlt' i hi hw'))
      · exact Set.disjoint_left.1 (h3 j hj i (hlt.1 hi) hTT) hw.1 hwd
  refine ⟨fun w hw => ?_, fun S hS hcard w hw => ?_⟩
  · obtain ⟨S, hS, hcard, hwS, h | ⟨i, hi, h1, h2⟩⟩ := exists_body_or_neck hz hm D hw
    · refine ⟨S, hS, hcard, Or.inl ⟨hwS, fun T hT => ?_⟩⟩
      obtain ⟨i, hi, rfl⟩ := mem_children.1 hT
      exact h i hi
    · exact ⟨S, hS, hcard, Or.inr ⟨_, mem_children.2 ⟨i, hi, rfl⟩, h1, h2⟩⟩
  obtain ⟨hwS, hmin⟩ := hown S hS hcard w hw
  refine ⟨?_, fun S' hS' hcard' hw' => ?_, fun T hT hwT => ⟨fun hb => hb.2 T hT hwT,
    fun T' hT' hwT' => ?_⟩⟩
  · rcases (Finset.subset_univ S).eq_or_ssubset with he | hlt
    · exact he ▸ hwS
    · obtain ⟨g1, g2, -⟩ := hD _ isCluster_univ (by simpa using hm)
      obtain ⟨i, hi⟩ := hS.1
      exact g2 i (Finset.mem_univ i) (g1 S hS hcard hlt i hi hwS)
  · obtain ⟨hwS', hmin'⟩ := hown S' hS' hcard' w hw'
    rcases hS'.subset_or_subset_or_disjoint hz hS with h | h | h
    · by_contra hne
      exact hmin S' hS' hcard' (h.ssubset_of_ne hne) hwS'
    · by_contra hne
      exact hmin' S hS hcard (h.ssubset_of_ne (Ne.symm hne)) hwS
    · classical
      obtain ⟨R, hRmem, hRmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun R => IsCluster l z R ∧ S ⊆ R ∧ S' ⊆ R) Finset.card
        ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, isCluster_univ,
          Finset.subset_univ _, Finset.subset_univ _⟩⟩
      obtain ⟨-, hR, hSR, hS'R⟩ := Finset.mem_filter.1 hRmem
      obtain ⟨i, hi⟩ := hS.1
      obtain ⟨j, hj⟩ := hS'.1
      have hne : S ≠ R := fun he => Finset.disjoint_left.1 h hj (he ▸ hS'R hj)
      have hne' : S' ≠ R := fun he => Finset.disjoint_left.1 h (he ▸ hSR hi) hi
      have hRc : 1 < R.card := hcard.trans_le (Finset.card_le_card hSR)
      obtain ⟨g1, -, g3⟩ := hD R hR hRc
      have hij : child l z R i ≠ child l z R j := fun he => by
        have hlt := Finset.card_lt_card (child_ssubset hz hRc i : child l z R i ⊂ R)
        refine not_le.2 hlt (hRmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hR.isCluster_child hz hRc (hSR hi), ?_, ?_⟩))
        · exact hS.subset_child hz hRc (hSR.ssubset_of_ne hne) hi
        · exact he ▸ hS'.subset_child hz hRc (hS'R.ssubset_of_ne hne') hj
      exact absurd (g1 S' hS' hcard' (hS'R.ssubset_of_ne hne') j hj hwS') (Set.disjoint_left.1
        (g3 i (hSR hi) j (hS'R hj) hij) (g1 S hS hcard (hSR.ssubset_of_ne hne) i hi hwS))
  · obtain ⟨i, hi, rfl⟩ := mem_children.1 hT
    obtain ⟨j, hj, rfl⟩ := mem_children.1 hT'
    by_contra hne
    exact Set.disjoint_left.1 ((hD S hS hcard).2.2 j hj i hi hne) hwT' hwT

/-- **The points.**  Eventually the zone of a cluster holds just its points, and each lies in the
disc of its child. -/
theorem eventually_points (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∀ᶠ D in l, ∀ S, IsCluster l z S → 1 < S.card → ∀ i,
      (z i D ∈ zone z δ S D ↔ i ∈ S) ∧ (i ∈ S → z i D ∈ disc z δ S (child l z S i) D) := by
  simp only [eventually_all]
  intro S hS hcard i
  by_cases hi : i ∈ S
  · have h1 := (tendsto_point hz hcard hi).sub
      (tendsto_coord_center hz hcard (hS.isCluster_child hz hcard hi)
        (child_ssubset hz hcard i) (mem_child hi))
    rw [sub_self] at h1
    filter_upwards [eventually_radius_pos hz hcard,
      (tendsto_norm_zero.comp h1).eventually_lt_const hδ] with D hD h2
    refine ⟨iff_of_true ?_ hi, fun _ => h2⟩
    obtain ⟨c, hc, hcD⟩ := exists_mem_eq_center (z := z) hS.1 D
    rw [zone, mem_ofPred, coord, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
    refine le_trans ((div_le_one hD).2 (hcD ▸ norm_sub_le_radius hi hc D)) ?_
    rw [le_div_iff₀ hδ]
    linarith
  · filter_upwards [(hS.tendsto_norm_coord_atTop hz hcard hi).eventually_gt_atTop (1 / δ)]
      with D hD
    exact ⟨iff_of_false (fun h => absurd (h : _ ≤ _) (not_le.2 hD)) hi, fun h => absurd h hi⟩

end StableMappingClass.Moduli.Cluster
