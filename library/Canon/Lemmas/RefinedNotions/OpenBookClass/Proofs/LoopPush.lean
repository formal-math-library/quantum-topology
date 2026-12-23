/-
Loops in a surface off finitely many points.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LoopAnnulus
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Moving loops off points

Finitely many loops in a surface are moved off finitely many points by a diffeomorphism that is the
identity on a closed set off the loops.

## Main results

* `RefinedNotions.OpenBookClass.exists_diffeomorph_forall_notMem`: the diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {g : ℝ → P}

/-- A diffeomorphism that fixes the boundary carries loops to loops. -/
theorem IsReachingLoop.comp_diffeomorph (hg : IsReachingLoop g) (D : P ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ P)
    (hD : ∀ x ∈ (𝓡∂ 2).boundary P, D x = x) : IsReachingLoop (D ∘ g) where
  contMDiff := D.contMDiff.comp hg.contMDiff
  periodic t := congrArg D (hg.periodic t)
  mfderiv_ne_zero t h := hg.mfderiv_ne_zero t <| by
    have h1 := mfderiv_comp t (D.contMDiff.mdifferentiable (by simp) (g t))
      (hg.contMDiff.mdifferentiable (by simp) t)
    rw [h] at h1
    refine ContinuousLinearMap.ext fun v => (D.mfderivToContinuousLinearEquiv (by simp)
      (g t)).injective ?_
    exact (DFunLike.congr_fun h1 v).symm.trans (map_zero _).symm
  eq_add_int t t' he := hg.eq_add_int t t' (D.injective he)
  isInteriorPoint t := by
    by_contra h
    have h1 : D (g t) ∈ (𝓡∂ 2).boundary P := by
      rw [← ModelWithCorners.compl_interior]
      exact h
    have h2 : g t ∈ (𝓡∂ 2).boundary P := by
      rwa [← D.injective (hD _ h1)]
    exact Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (hg.isInteriorPoint t) h2
  exists_reaching p hp := by
    obtain ⟨E, hE, hpE, ⟨x, hxE, hxB⟩, hEg⟩ := hg.exists_reaching (D.symm p) fun ⟨t, ht⟩ =>
      hp ⟨t, (congrArg D ht).trans (D.apply_symm_apply p)⟩
    refine ⟨D '' E, hE.image _ D.continuous.continuousOn, ⟨_, hpE, D.apply_symm_apply p⟩,
      ⟨x, ⟨x, hxE, hD x hxB⟩, hxB⟩, ?_⟩
    rw [range_comp]
    exact (disjoint_image_iff D.injective).2 hEg

variable [IsManifold (𝓡∂ 2) ∞ P] [T2Space P]

/-- A loop has dense complement. -/
theorem dense_compl_range (oP : Manifold.Orientation (𝓡∂ 2) P)
    (hg : Skein.KCF.IsLoop (𝓡∂ 2) g) : Dense (range g)ᶜ := by
  intro p
  by_cases hp : p ∈ range g
  · obtain ⟨s, rfl⟩ := hp
    obtain ⟨τ, hτ, hτg, -⟩ := Surface.AnnulusExtension.exists_band_of_isLoop (by simp) oP hg
      isClosed_empty fun t h => h
    have h1 : Tendsto (fun t : ℝ => τ (s, t)) (𝓝[>] 0) (𝓝 (g s)) := by
      rw [← hτg]
      exact (((hτ.1 0).continuous.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).tendsto
        0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rintro ⟨u, hu⟩
    rw [← hτg] at hu
    exact ht.1.ne (hτ.2.2.2.1 0 0 u 0 s t (by simp) (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩) hu).2.1
  · exact subset_closure hp

/-- **Moving loops off points.** -/
theorem exists_diffeomorph_forall_notMem [CompactSpace P]
    (oP : Manifold.Orientation (𝓡∂ 2) P) {ι : Type*} [Finite ι] {g : ι → ℝ → P}
    (hg : ∀ i, Skein.KCF.IsLoop (𝓡∂ 2) (g i)) {C Z : Set P} (hC : IsClosed C)
    (hB : (𝓡∂ 2).boundary P ⊆ C) (hgC : ∀ i u, g i u ∉ C) (hZ : Z.Finite) :
    ∃ D : P ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ P, (∀ x ∈ C, D x = x) ∧ ∀ i u, D (g i u) ∉ Z := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, fun x _ => rfl, fun i u h => h⟩
  | @insert z Z hz hZ ih =>
    obtain ⟨D, hD, hDZ⟩ := ih
    by_cases hzC : z ∈ C
    · refine ⟨D, hD, fun i u h => h.elim (fun h => ?_) (hDZ i u)⟩
      exact hgC i u ((D.injective (h.trans (hD z hzC).symm)) ▸ hzC)
    have hzi : (𝓡∂ 2).IsInteriorPoint z := by
      by_contra h
      refine hzC (hB ?_)
      rw [← ModelWithCorners.compl_interior]
      exact h
    have hd : Dense (D '' ⋂ i, (range (g i))ᶜ) :=
      D.surjective.denseRange.dense_image D.continuous (dense_iInter_of_isOpen
        (fun i => ((hg i).periodic.compact_of_continuous one_ne_zero
          (hg i).contMDiff.continuous).isClosed.isOpen_compl) fun i => dense_compl_range oP (hg i))
    obtain ⟨_, ⟨b, hb, rfl⟩, φ, hφ, hφW, -, -⟩ := hd.inter_nhds_nonempty
      (Manifold.eventually_exists_diffeomorph_apply_eq hzi
        ((hC.union hZ.isClosed).isOpen_compl.mem_nhds fun h => h.elim hzC hz))
    have hfix : ∀ x ∈ C ∪ Z, φ.symm x = x := fun x hx =>
      φ.injective ((φ.apply_symm_apply x).trans (hφW x fun h => h hx).symm)
    refine ⟨D.trans φ.symm, fun x hx => ?_, fun i u h => ?_⟩
    · show φ.symm (D x) = x
      rw [hD x hx, hfix x (Or.inl hx)]
    · have h1 : φ.symm (D (g i u)) ∈ insert z Z := h
      rcases h1 with h1 | h1
      · have h2 : D (g i u) = D b := by rw [← hφ, ← h1, φ.apply_symm_apply]
        exact mem_iInter.1 hb i ⟨u, D.injective h2⟩
      · refine hDZ i u ?_
        rwa [← φ.apply_symm_apply (D (g i u)), hφW _ fun h => h (Or.inr h1)]

end RefinedNotions.OpenBookClass
