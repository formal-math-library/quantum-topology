import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutHomeomorph

/-!
# Leaving the rounded cut

A point where the cut function is at most one half is joined to the boundary where it stays so:
down the collar, or across the slab to the surface and along the component of the surface. Without
a boundary it is joined to a whole component of the surface.

## Main results

* `Canon.CutFrame.exists_preconnected_escape`
* `Canon.CutFrame.exists_preconnected_to_boundary`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.CutFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  [IsManifold (𝓡∂ 3) ∞ M] (D : CutFrame S)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point where the cut function is at most one half is joined to the boundary or to a component
of the surface by a connected set where it stays so. -/
theorem exists_preconnected_escape {x : M} (hx : D.cutFunction x ≤ 1 / 2) :
    ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∀ z ∈ C, D.cutFunction z ≤ 1 / 2) ∧
      ((∃ z ∈ C, z ∈ manifoldBoundary 3 M) ∨ ∃ s ∈ S, connectedComponentIn S s ⊆ C) := by
  have hmono : Monotone (collarProfile D.depth) := fun a b hab =>
    Real.smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab zero_le_two) D.depth_pos.le) 1)
  by_cases hc : ∃ p, D.collar p = x ∧ (p.2 : ℝ) ≤ D.depth
  · obtain ⟨p, rfl, hp⟩ := hc
    refine ⟨(fun t => D.collar (p.1, t)) '' {t | (t : ℝ) ≤ p.2}, ?_,
      ⟨p.2, le_refl (p.2 : ℝ), rfl⟩, ?_,
      .inl ⟨D.collar (p.1, ⟨0, by simp⟩), ⟨⟨0, by simp⟩, p.2.2.1, rfl⟩, ?_⟩⟩
    · refine IsPreconnected.image ?_ _
        (D.isCollar.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert isPreconnected_Icc (a := (0 : ℝ)) (b := p.2) using 1
      ext t
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2.1, hu⟩,
        fun ht => ⟨⟨t, ht.1, ht.2.trans_lt p.2.2.2⟩, ht.2, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [cutFunction, collarFactor_collar, D.slabFactor_collar hp] at hx
      rw [cutFunction, collarFactor_collar, D.slabFactor_collar (p := (p.1, t))
        (le_trans (show (t : ℝ) ≤ p.2 from ht) hp)]
      exact le_trans (mul_le_mul_of_nonneg_right (hmono ht) (D.slabFactor_mem _).1) hx
    · rw [D.isCollar.apply_zero]
      exact p.1.2
  · have h1 : D.collarFactor x = 1 := by
      rw [collarFactor]
      split_ifs with hr
      · obtain ⟨p, rfl⟩ := hr
        rw [D.isCollar.height_apply]
        exact collarProfile_eq_one D.depth_pos (le_of_not_ge fun hle => hc ⟨p, rfl, hle⟩)
      · rfl
    rw [cutFunction, h1, one_mul] at hx
    by_cases hk : x ∈ range D.slab
    swap
    · rw [slabFactor, if_neg hk] at hx
      norm_num at hx
    obtain ⟨p, rfl⟩ := hk
    refine ⟨(fun q => D.slab (p.1, q)) '' {q | |(q : ℝ)| ≤ |(p.2 : ℝ)|} ∪
      connectedComponentIn S p.1, ?_, .inl ⟨p.2, le_refl |(p.2 : ℝ)|, rfl⟩, ?_,
      .inr ⟨p.1, p.1.2, subset_union_right⟩⟩
    · refine IsPreconnected.union (p.1 : M) ⟨⟨0, by norm_num⟩, ?_, D.slab_zero _⟩
        (mem_connectedComponentIn p.1.2) (IsPreconnected.image ?_ _
          (D.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn)
        isPreconnected_connectedComponentIn
      · show |(0 : ℝ)| ≤ |(p.2 : ℝ)|
        simp
      · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        convert isPreconnected_Icc (a := -|(p.2 : ℝ)|) (b := |(p.2 : ℝ)|) using 1
        ext t
        exact ⟨fun ⟨u, hu, e⟩ => e ▸ abs_le.1 hu, fun ht =>
          ⟨⟨t, abs_lt.1 ((abs_le.2 ht).trans_lt (abs_lt.2 p.2.2))⟩, abs_le.2 ht, rfl⟩⟩
    · rintro w (⟨q, hq, rfl⟩ | hw)
      · refine (mul_le_of_le_one_left (D.slabFactor_mem _).1 (D.collarFactor_mem _).2).trans ?_
        rw [slabFactor_slab] at hx ⊢
        exact (Real.smoothTransition.monotone (div_le_div_of_nonneg_right
          (sq_le_sq.2 hq) zero_le_two)).trans hx
      · rw [D.cutFunction_eq_zero (connectedComponentIn_subset _ _ hw)]
        norm_num

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point where the cut function is at most one half is joined to the boundary by a connected
set where it stays so, if each component of the surface meets the boundary. -/
theorem exists_preconnected_to_boundary
    (hb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) {x : M}
    (hx : D.cutFunction x ≤ 1 / 2) :
    ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∀ z ∈ C, D.cutFunction z ≤ 1 / 2) ∧
      ∃ z ∈ C, z ∈ manifoldBoundary 3 M := by
  obtain ⟨C, hC, hxC, hle, hz | ⟨s, hs, hsC⟩⟩ := D.exists_preconnected_escape hx
  · exact ⟨C, hC, hxC, hle, hz⟩
  · obtain ⟨z, hz, hzb⟩ := hb s hs
    exact ⟨C, hC, hxC, hle, z, hsC hz, hzb⟩

end Canon.CutFrame
