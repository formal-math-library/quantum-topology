import Canon.Other.Proofs.Lemmas.Manifold.PL.RimWalk

/-!
# Rims over a linear projection

An essential rim of a disc of triangles above a linear projection has, below, non-trivial product
of labels: the labels of a segment above and of its image agree.
-/

open Set Topology Geometry
open Canon.TriangleSurface

noncomputable section

namespace Canon

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Y] {R : Set E} {R' : Set F}

/-- An essential rim above gives a rim with non-trivial product of labels below. -/
theorem exists_rimProd_ne_one [DecidableEq F] {p : F →L[ℝ] E} {K : SimplicialComplex ℝ F}
    {T : Finset (Finset F)} (hT : IsDisc T) (hTK : ∀ t ∈ T, t ∈ K.faces) (hp : MapsTo p R' R)
    (ρ : C(R, Y)) (ρ' : C(R', Y)) (hρ : ∀ z : R', ρ' z = ρ ⟨p z, hp z.2⟩)
    (hess : IsEssential R' ρ' (⋃ e ∈ boundary T, convexHull ℝ (e : Set F))) :
    ∃ (y₀ : Y) (l : List F), IsRim T l ∧ rimProd (rimLabel y₀ ρ) (l.map p) ≠ 1 := by
  classical
  obtain rfl : ρ' = ρ.comp ⟨hp.restrict p R' R, p.continuous.continuousOn.mapsToRestrict hp⟩ :=
    ContinuousMap.ext fun z ↦ hρ z
  obtain ⟨l, hl⟩ := hT.exists_rim
  obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := by
    cases l with
    | nil => exact absurd hl.three_le (by simp)
    | cons x t => exact ⟨x, t, rfl⟩
  set n := (x :: t).length with hn
  have h3 := hl.three_le
  have hpairs : ∀ q ∈ cyclicPairs (x :: t), ({q.1, q.2} : Finset F) ∈ boundary T := fun q hq ↦ by
    rw [← hl.toFinset_eq, List.mem_toFinset]
    exact List.mem_map.2 ⟨q, hq, rfl⟩
  have hseg : ∀ q : F × F, segment ℝ q.1 q.2 =
      convexHull ℝ (({q.1, q.2} : Finset F) : Set F) := fun q ↦ by
    rw [Finset.coe_pair, convexHull_pair]
  have hU : ⋃ e ∈ boundary T, convexHull ℝ (e : Set F) =
      ⋃ q ∈ cyclicPairs (x :: t), segment ℝ q.1 q.2 := by
    refine Subset.antisymm (iUnion₂_subset fun e he z hz ↦ ?_)
      (iUnion₂_subset fun q hq ↦ ?_)
    · rw [← hl.toFinset_eq, List.mem_toFinset, List.mem_map] at he
      obtain ⟨q, hq, rfl⟩ := he
      exact mem_iUnion₂.2 ⟨q, hq, (hseg q).symm ▸ hz⟩
    · rw [hseg q]
      exact subset_iUnion₂_of_subset _ (hpairs q hq) subset_rfl
  obtain ⟨hsub, -⟩ := id hess
  have hsegR : ∀ q ∈ cyclicPairs (x :: t), segment ℝ q.1 q.2 ⊆ R' := fun q hq z hz ↦
    hsub (hU.superset (mem_iUnion₂.2 ⟨q, hq, hz⟩))
  have hget : ∀ i (hi : i < n),
      ((x :: t)[i], (x :: t)[(i + 1) % n]'(Nat.mod_lt _ (by omega))) ∈ cyclicPairs (x :: t) := by
    intro i hi
    refine List.mem_iff_getElem.2 ⟨i, by simpa [cyclicPairs, hn, Nat.lt_succ_iff] using hi, ?_⟩
    simp only [cyclicPairs, List.getElem_zip, List.getElem_rotate, hn]
  have hx : x ∈ R' := hsegR _ (hget 0 (by omega)) (left_mem_segment ℝ _ _)
  have hsimple : ∀ a ∈ cyclicPairs (x :: t), ∀ b ∈ cyclicPairs (x :: t), a ≠ b →
      segment ℝ a.1 a.2 ∩ segment ℝ b.1 b.2 ⊆ ({a.1, a.2} ∩ {b.1, b.2} : Set F) := by
    intro a ha b hb hab
    have hf : ∀ q ∈ cyclicPairs (x :: t), ({q.1, q.2} : Finset F) ∈ K.faces ∧
        ({q.1, q.2} : Finset F).card = 2 := fun q hq ↦ by
      obtain ⟨hc, s, hs, hes⟩ := mem_edges.1 (boundary_subset_edges (hpairs q hq))
      exact ⟨K.down_closed (hTK s hs) hes (Finset.insert_nonempty _ _), hc⟩
    have hne : ({a.1, a.2} : Finset F) ≠ {b.1, b.2} := fun he ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
      simp only [cyclicPairs, List.getElem_zip, List.getElem_rotate] at he hab
      simp only [cyclicPairs, List.length_zip, List.length_rotate, min_self] at hi hk
      have hnd := hl.nodup
      rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at he
      rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact hab (Prod.ext e₁ e₂)
      · rw [hnd.getElem_inj_iff] at e₁ e₂
        have hmod : ∀ m < (x :: t).length, (m + 1) % (x :: t).length = m + 1 ∨
            (m + 1 = (x :: t).length ∧ (m + 1) % (x :: t).length = 0) := fun m hm ↦ by
          rcases (Nat.succ_le_of_lt hm).eq_or_lt with h | h
          · exact .inr ⟨h, by rw [← h, Nat.mod_self]⟩
          · exact .inl (Nat.mod_eq_of_lt h)
        rcases hmod i hi with h | ⟨h', h⟩ <;> rcases hmod k hk with h'' | ⟨h''', h''⟩ <;> omega
    rw [hseg a, hseg b]
    refine (K.inter_subset_convexHull (hf a ha).1 (hf b hb).1).trans ?_
    rw [← Finset.coe_inter]
    have hle : (({a.1, a.2} : Finset F) ∩ {b.1, b.2}).card ≤ 1 := by
      by_contra hlt
      have h1 := (hf a ha).2
      have h2 := (hf b hb).2
      have e1 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left (s₁ := ({a.1, a.2} : Finset F)) (s₂ := {b.1, b.2})) (by omega)
      have e2 := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_right (s₁ := ({a.1, a.2} : Finset F)) (s₂ := {b.1, b.2})) (by omega)
      exact hne (e1.symm.trans e2)
    rw [(Finset.card_le_one_iff_subsingleton.1 hle).convex.convexHull_eq, Finset.coe_inter,
      Finset.coe_pair, Finset.coe_pair]
  set ρ' := ρ.comp ⟨hp.restrict p R' R, p.continuous.continuousOn.mapsToRestrict hp⟩
  set y₀ := ρ' ⟨x, hx⟩
  refine ⟨y₀, x :: t, hl, ?_⟩
  have hne := (rimProd_ne_one_iff_isEssential ρ' hl.nodup (by simp at h3; omega) hsegR hsimple hx
    (Joined.refl _)).2 (hU ▸ hess)
  suffices heq : rimProd (rimLabel y₀ ρ) ((x :: t).map p) = rimProd (rimLabel y₀ ρ') (x :: t) by
    rw [heq]; exact hne
  rw [rimProd, rimProd, cyclicPairs, cyclicPairs, ← List.map_rotate, List.zip_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun q hq ↦ ?_)
  have hq' : q ∈ cyclicPairs (x :: t) := hq
  have hs : segment ℝ q.2 q.1 ⊆ R' := segment_symm ℝ q.1 q.2 ▸ hsegR q hq'
  exact (rimLabel_comp ρ _ (fun _ ↦ rfl) hs (g := p.toContinuousAffineMap) fun _ _ ↦ rfl).symm

end Canon
