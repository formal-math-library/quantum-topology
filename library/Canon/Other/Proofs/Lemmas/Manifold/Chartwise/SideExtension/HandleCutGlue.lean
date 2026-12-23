import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction

/-!
# Gluing across a cut

A germ defined near a meridian disc is a germ for the two cut sides, and an extension of it over
the cut sides, together with the germ itself on the slabs, is an extension over the sides.

## Main results

* `Canon.Chartwise.IsHandleCut.isSideGerm`, `Canon.Chartwise.IsHandleCut.exists_extension`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  {h h₁ : N → ℝ} {h' h₁' : N' → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- The cut side lies in the side. -/
theorem IsHandleCut.pos_of_pos (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e) {x : N}
    (hx : 0 < h₁ x) : 0 < h x := by
  by_cases hm : x ∈ e '' slab τ
  · obtain ⟨p, hp, rfl⟩ := hm
    have h1 := ((hc.pos_iff_chart p (hc.slab_subset hp)).1 hx).trans_le (handleModel_le τ p)
    exact (he.pos_iff p (hc.slab_subset hp)).2 (by nlinarith [norm_nonneg p.1])
  · exact (hc.pos_iff x hm).1 hx

/-- The closed cut side lies in the closed side. -/
theorem IsHandleCut.nonneg_of_nonneg (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e) {x : N}
    (hx : 0 ≤ h₁ x) : 0 ≤ h x := by
  rcases hx.lt_or_eq with hlt | heq
  · exact (hc.pos_of_pos he hlt).le
  by_cases hm : x ∈ e '' slab τ
  · obtain ⟨p, hp, rfl⟩ := hm
    have h1 := handleModel_le τ p
    rw [(hc.eq_zero_iff_chart p (hc.slab_subset hp)).1 heq.symm] at h1
    rcases (show ‖p.1‖ ≤ 1 by nlinarith [norm_nonneg p.1]).lt_or_eq with h2 | h2
    · exact ((he.pos_iff p (hc.slab_subset hp)).2 h2).le
    · exact ((he.eq_zero_iff p (hc.slab_subset hp)).2 h2).ge
  · exact ((hc.eq_zero_iff x hm).1 heq.symm).ge

/-- A germ defined on the slab respects the cuts made along it and along its image. -/
theorem IsHandleCut.isSideGerm (hc : IsHandleCut h e τ h₁) {Θ : OpenPartialHomeomorph N N'}
    (hc' : IsHandleCut h' (e.trans Θ) τ h₁') (hΘ : IsSideGerm h h' Θ) :
    IsSideGerm h₁ h₁' Θ := by
  have hslab : e '' slab τ ⊆ Θ.source := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hc'.slab_subset hp).2
  have himg : ∀ x ∈ Θ.source, Θ x ∈ (e.trans Θ) '' slab τ → x ∈ e '' slab τ := by
    rintro x hx ⟨p, hp, hpx⟩
    exact ⟨p, hp, Θ.injOn (hc'.slab_subset hp).2 hx hpx⟩
  have hsigns : ∀ x ∈ Θ.source, (0 < h₁' (Θ x) ↔ 0 < h₁ x) ∧ (h₁' (Θ x) = 0 ↔ h₁ x = 0) :=
    fun x hx => by
    by_cases hm : x ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hm
      exact ⟨(hc'.pos_iff_chart p (hc'.slab_subset hp)).trans
          (hc.pos_iff_chart p (hc.slab_subset hp)).symm,
        (hc'.eq_zero_iff_chart p (hc'.slab_subset hp)).trans
          (hc.eq_zero_iff_chart p (hc.slab_subset hp)).symm⟩
    · have hm' := fun hm' => hm (himg x hx hm')
      exact ⟨((hc'.pos_iff _ hm').trans (hΘ.pos_iff x hx)).trans (hc.pos_iff x hm).symm,
        ((hc'.eq_zero_iff _ hm').trans (hΘ.eq_zero_iff hx)).trans (hc.eq_zero_iff x hm).symm⟩
  have hsrc : {x | h₁ x = 0} ⊆ Θ.source := fun x hx => by
    by_cases hm : x ∈ e '' slab τ
    · exact hslab hm
    · exact hΘ.subset_source ((hc.eq_zero_iff x hm).1 hx)
  refine ⟨hΘ.contMDiffOn, hΘ.contMDiffOn_symm, hsrc, ?_, fun x hx => (hsigns x hx).1⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (hsigns x (hsrc hx)).2.2 hx
  · have hy' : y ∈ Θ.target := by
      by_cases hm : y ∈ (e.trans Θ) '' slab τ
      · obtain ⟨p, hp, rfl⟩ := hm
        exact Θ.map_source (hc'.slab_subset hp).2
      · obtain ⟨x, hx, rfl⟩ := hΘ.image_eq.superset ((hc'.eq_zero_iff y hm).1 hy)
        exact Θ.map_source (hΘ.subset_source hx)
    have hy0 : h₁' (Θ (Θ.symm y)) = 0 := by rw [Θ.right_inv hy']; exact hy
    exact ⟨Θ.symm y, (hsigns _ (Θ.map_target hy')).2.1 hy0, Θ.right_inv hy'⟩

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ N'] [T2Space N']

/-- An extension over the cut sides of a germ defined on the slab gives an extension of it over
the sides. -/
theorem IsHandleCut.exists_extension (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hh : IsRegularSide h) {Θ : OpenPartialHomeomorph N N'}
    (hc' : IsHandleCut h' (e.trans Θ) τ h₁') (he' : IsMeridianChart h' (e.trans Θ))
    (hΘ : IsSideGerm h h' Θ) {Ψ₁ : OpenPartialHomeomorph N N'}
    (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ₁ Ψ₁.source)
    (hΨ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ₁.symm Ψ₁.target) (hΨsrc : {x | 0 ≤ h₁ x} ⊆ Ψ₁.source)
    (hΨimg : Ψ₁ '' {x | 0 ≤ h₁ x} = {y | 0 ≤ h₁' y})
    (hnear : ∀ᶠ x in 𝓝ˢ {x | h₁ x = 0}, Ψ₁ x = Θ x) :
    ∃ Ψ : OpenPartialHomeomorph N N', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target ∧ {x | 0 ≤ h x} ⊆ Ψ.source ∧
      Ψ '' {x | 0 ≤ h x} = {y | 0 ≤ h' y} ∧ ∀ᶠ x in 𝓝ˢ {x | h x = 0}, Ψ x = Θ x := by
  classical
  have : Nonempty N := let ⟨x, _⟩ := hh.isConnected_zeros.nonempty; ⟨x⟩
  have hg := hc.isSideGerm hc' hΘ
  have hcont := hc.contMDiff.continuous
  set G : Set N := interior {x | x ∈ Ψ₁.source ∧ x ∈ Θ.source ∧ Ψ₁ x = Θ x}
  have hG : IsOpen G := isOpen_interior
  have hSG : {x | h₁ x = 0} ⊆ G := fun x hx => mem_interior_iff_mem_nhds.2 (by
    filter_upwards [Ψ₁.open_source.mem_nhds (hΨsrc hx.ge),
      Θ.open_source.mem_nhds (hg.subset_source hx),
      hnear.filter_mono (nhds_le_nhdsSet hx)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩)
  set P : Set N := Ψ₁.source ∩ {x | 0 < h₁ x}
  set M : Set N := Θ.source ∩ {x | h₁ x < 0}
  have hP : IsOpen P := Ψ₁.open_source.inter (isOpen_lt continuous_const hcont)
  have hM : IsOpen M := Θ.open_source.inter (isOpen_lt hcont continuous_const)
  let f : N → N' := fun x => if 0 < h₁ x then Ψ₁ x else Θ x
  have hfP : ∀ x ∈ P, f x = Ψ₁ x := fun x hx => if_pos hx.2
  have hfM : ∀ x ∈ M, f x = Θ x := fun x hx => if_neg (not_lt.2 hx.2.le)
  have hfG : ∀ x ∈ G, f x = Θ x := fun x hx => by
    by_cases hp : 0 < h₁ x
    · exact (if_pos hp).trans (interior_subset hx).2.2
    · exact if_neg hp
  -- a point of the side outside the open cut side is in the source of the germ
  have hrest : ∀ x, 0 ≤ h x → h₁ x ≤ 0 → x ∈ Θ.source := fun x hx hx1 => by
    by_cases hm : x ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hm
      exact (hc'.slab_subset hp).2
    · exact hΘ.subset_source
        (le_antisymm (not_lt.1 fun hp => hx1.not_gt ((hc.pos_iff x hm).2 hp)) hx)
  have hKU : {x | 0 ≤ h x} ⊆ P ∪ M ∪ G := fun x hx => by
    rcases lt_trichotomy (h₁ x) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hrest x hx hlt.le, hlt⟩)
    · exact Or.inr (hSG heq)
    · exact Or.inl (Or.inl ⟨hΨsrc hgt.le, hgt⟩)
  have hpos : ∀ x, 0 < h₁ x → 0 < h₁' (Ψ₁ x) := fun x hx => by
    have h1 : 0 ≤ h₁' (Ψ₁ x) := hΨimg.subset (mem_image_of_mem _ (hx.le : 0 ≤ h₁ x))
    refine h1.lt_of_ne fun h0 => ?_
    obtain ⟨z, hz, hzx⟩ := hg.image_eq.superset (h0.symm : h₁' (Ψ₁ x) = 0)
    rw [← (interior_subset (hSG hz)).2.2] at hzx
    have h2 := Ψ₁.injOn (hΨsrc (hz : h₁ z = 0).ge) (hΨsrc hx.le) hzx
    rw [h2] at hz
    exact hx.ne' hz
  have hnonpos : ∀ x, x ∈ Θ.source → ¬ 0 < h₁ x → h₁' (Θ x) ≤ 0 := fun x hx hx1 =>
    not_lt.1 fun h1 => hx1 ((hg.pos_iff x hx).1 h1)
  have hmaps : ∀ x, 0 ≤ h x → 0 ≤ h' (f x) := fun x hx => by
    by_cases hp : 0 < h₁ x
    · simp only [f, if_pos hp]
      exact (hc'.pos_of_pos he' (hpos x hp)).le
    · simp only [f, if_neg hp]
      have hxs := hrest x hx (not_lt.1 hp)
      rcases hx.lt_or_eq with hlt | heq
      · exact ((hΘ.pos_iff x hxs).2 hlt).le
      · exact ((hΘ.eq_zero_iff hxs).2 heq.symm).ge
  have hinj : InjOn f {x | 0 ≤ h x} := fun x hx y hy hxy => by
    simp only [f] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact Ψ₁.injOn (hΨsrc h1.le) (hΨsrc h2.le) hxy
    · exact absurd (hxy ▸ hpos x h1) (hnonpos y (hrest y hy (not_lt.1 h2)) h2).not_gt
    · exact absurd (hxy.symm ▸ hpos y h2) (hnonpos x (hrest x hx (not_lt.1 h1)) h1).not_gt
    · exact Θ.injOn (hrest x hx (not_lt.1 h1)) (hrest y hy (not_lt.1 h2)) hxy
  have hfs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (P ∪ M ∪ G) := by
    rintro x ((hx | hx) | hx)
    · exact ((hΨ.contMDiffAt (Ψ₁.open_source.mem_nhds hx.1)).congr_of_eventuallyEq
        (eventually_of_mem (hP.mem_nhds hx) hfP)).contMDiffWithinAt
    · exact ((hΘ.contMDiffOn.contMDiffAt (Θ.open_source.mem_nhds hx.1)).congr_of_eventuallyEq
        (eventually_of_mem (hM.mem_nhds hx) hfM)).contMDiffWithinAt
    · exact ((hΘ.contMDiffOn.contMDiffAt (Θ.open_source.mem_nhds
        (interior_subset hx).2.1)).congr_of_eventuallyEq
          (eventually_of_mem (hG.mem_nhds hx) hfG)).contMDiffWithinAt
  obtain ⟨Ψ, hKΨ, -, hΨf, hΨs, hΨs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓡 3) (J := 𝓡 3) rfl hh.isCompact (hP.union hM |>.union hG) hKU hfs hinj fun x hx => by
    rcases hKU hx with (hxP | hxM) | hxG
    · refine ⟨Ψ₁.symm, ?_, eventually_of_mem (hP.mem_nhds hxP) fun y hy => by
        rw [hfP y hy, Ψ₁.left_inv hy.1]⟩
      rw [hfP x hxP]
      exact hΨ'.contMDiffAt (Ψ₁.open_target.mem_nhds (Ψ₁.map_source hxP.1))
    · refine ⟨Θ.symm, ?_, eventually_of_mem (hM.mem_nhds hxM) fun y hy => by
        rw [hfM y hy, Θ.left_inv hy.1]⟩
      rw [hfM x hxM]
      exact hΘ.contMDiffOn_symm.contMDiffAt (Θ.open_target.mem_nhds (Θ.map_source hxM.1))
    · refine ⟨Θ.symm, ?_, eventually_of_mem (hG.mem_nhds hxG) fun y hy => by
        rw [hfG y hy, Θ.left_inv (interior_subset hy).2.1]⟩
      rw [hfG x hxG]
      exact hΘ.contMDiffOn_symm.contMDiffAt
        (Θ.open_target.mem_nhds (Θ.map_source (interior_subset hxG).2.1))
  refine ⟨Ψ, hΨs, hΨs', hKΨ, ?_, eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  · rw [hΨf]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hmaps x hx
    by_cases hy1 : 0 < h₁' y
    · obtain ⟨x, hx, rfl⟩ := hΨimg.superset (hy1.le : 0 ≤ h₁' y)
      have hxp : 0 < h₁ x := (show 0 ≤ h₁ x from hx).lt_of_ne fun h0 => hy1.ne' (by
        rw [(interior_subset (hSG h0.symm)).2.2]
        exact (hg.eq_zero_iff (hg.subset_source h0.symm)).2 h0.symm)
      exact ⟨x, (hc.pos_of_pos he hxp).le, if_pos hxp⟩
    · have hy' : y ∈ Θ.target := by
        by_cases hm : y ∈ (e.trans Θ) '' slab τ
        · obtain ⟨p, hp, rfl⟩ := hm
          exact Θ.map_source (hc'.slab_subset hp).2
        · obtain ⟨x, hx, rfl⟩ := hΘ.image_eq.superset
            (le_antisymm (not_lt.1 fun hp => hy1 ((hc'.pos_iff y hm).2 hp)) hy)
          exact Θ.map_source (hΘ.subset_source hx)
      have hxs := Θ.map_target hy'
      have hyx := Θ.right_inv hy'
      refine ⟨Θ.symm y, ?_, ?_⟩
      · change 0 ≤ h (Θ.symm y)
        by_contra hneg
        have h2 : h' (Θ (Θ.symm y)) ≠ 0 := fun h0 =>
          (not_le.1 hneg).ne ((hΘ.eq_zero_iff hxs).1 h0)
        rw [hyx] at h2
        have h3 := (hΘ.pos_iff _ hxs).1 (hyx.symm ▸ (show 0 ≤ h' y from hy).lt_of_ne h2.symm)
        exact (not_le.1 hneg).not_gt h3
      · have hn : ¬ 0 < h₁ (Θ.symm y) := fun hp => hy1 (hyx ▸ (hg.pos_iff _ hxs).2 hp)
        exact (if_neg hn).trans hyx
  · rw [hΨf]
    have hx0 : h₁ x ≤ 0 := not_lt.1 fun hp => (hc.pos_of_pos he hp).ne' hx
    rcases hx0.lt_or_eq with hlt | heq
    · exact eventually_of_mem (hM.mem_nhds ⟨hΘ.subset_source hx, hlt⟩) hfM
    · exact eventually_of_mem (hG.mem_nhds (hSG heq)) hfG

end Canon.Chartwise
