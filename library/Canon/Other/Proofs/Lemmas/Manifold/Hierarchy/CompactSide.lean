import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Compact sides and their small levels

A compact side is the set `0 ≤ h` of a smooth function, compact, with no critical zero; neither it
nor its edge need be connected. Its edge has a slab on which `h` is a multiple of the height, and
the levels at all small heights are again edges of compact sides.

## Main definitions

* `Canon.Chartwise.IsCompactSide`

## Main results

* `Canon.Chartwise.IsCompactSide.exists_slab`
* `Canon.Chartwise.IsCompactSide.exists_pos_sub`: the side moved to a small height.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Near a point where a smooth function is regular it is regular. -/
theorem eventually_mfderiv_ne_zero {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : N}
    (hx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) : ∀ᶠ y in 𝓝 x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := IsManifold.chart_mem_maximalAtlas x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hg : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hc : ContinuousAt (fun y => fderiv ℝ (f ∘ e.symm) (e y)) x :=
    ((hg.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
      (e.open_target.mem_nhds (e.map_source hxe))).comp (e.continuousAt hxe)
  have h0 : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := by
    intro h
    refine hx (ContinuousLinearMap.ext fun v => ?_)
    refine (Chartwise.mfderiv_eq_fderiv_chartAt ((hf x).mdifferentiableAt (by simp)) v).trans ?_
    rw [h]
    rfl
  filter_upwards [hc.eventually_ne h0, e.open_source.mem_nhds hxe] with y hy hye hd
  refine hy ?_
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f (e.symm (e y)) 0 := by
    rw [e.left_inv hye, ← hd]
    exact ((hf y).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hye))).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e y) = 0 := by
    rw [(h1.comp (e y) h2.hasMFDerivAt).mfderiv]
    exact ContinuousLinearMap.zero_comp _
  rw [mfderiv_eq_fderiv] at h3
  exact h3

namespace Chartwise

/-- The set `0 ≤ h` of a smooth function is compact and the function has no critical zero. -/
structure IsCompactSide (h : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  regular : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  isCompact : IsCompact {x | 0 ≤ h x}

variable {h : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The edge of a compact side is compact. -/
theorem IsCompactSide.isCompact_zeros (hh : IsCompactSide h) : IsCompact {x | h x = 0} :=
  hh.isCompact.of_isClosed_subset (isClosed_eq hh.contMDiff.continuous continuous_const)
    fun _ hx => hx.ge

omit [IsManifold (𝓡 3) ∞ N] in
/-- The open side is open. -/
theorem IsCompactSide.isOpen_pos (hh : IsCompactSide h) : IsOpen {x | 0 < h x} :=
  isOpen_lt continuous_const hh.contMDiff.continuous

/-- The side moved to a small height is a compact side, and every zero of the moved function is
as near to the old edge as we like. -/
theorem IsCompactSide.exists_pos_sub [T2Space N] (hh : IsCompactSide h) {U : Set N}
    (hU : IsOpen U) (hzU : {x | h x = 0} ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 ≤ ε → ε ≤ δ →
      IsCompactSide (fun x => h x - ε) ∧ {x | 0 ≤ h x ∧ h x ≤ ε} ⊆ U := by
  set O := U ∩ interior {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0}
  have hzO : {x | h x = 0} ⊆ O := fun x hx => ⟨hzU hx,
    mem_interior_iff_mem_nhds.2 (eventually_mfderiv_ne_zero hh.contMDiff (hh.regular x hx))⟩
  have hK : IsCompact ({x | 0 ≤ h x} \ O) := IsCompact.diff hh.isCompact (hU.inter isOpen_interior)
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ {x | 0 ≤ h x} \ O, δ < h x := by
    rcases ({x | 0 ≤ h x} \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd (he ▸ hx) (notMem_empty x)⟩
    obtain ⟨m, hm, hle⟩ := hK.exists_isMinOn hne hh.contMDiff.continuous.continuousOn
    have hpos : 0 < h m := lt_of_le_of_ne hm.1 fun h0 => hm.2 (hzO h0.symm)
    exact ⟨h m / 2, half_pos hpos, fun x hx => lt_of_lt_of_le (half_lt_self hpos) (hle hx)⟩
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  have hnear : {x | 0 ≤ h x ∧ h x ≤ ε} ⊆ O := fun x hx =>
    by_contra fun hxO => (hmin x ⟨hx.1, hxO⟩).not_ge (hx.2.trans hεδ)
  refine ⟨⟨hh.contMDiff.sub contMDiff_const, fun x hx hd => ?_, ?_⟩,
    hnear.trans inter_subset_left⟩
  · have hx' : h x = ε := sub_eq_zero.1 hx
    refine interior_subset (hnear (show 0 ≤ h x ∧ h x ≤ ε from ⟨hx' ▸ hε, hx'.le⟩)).2 ?_
    have h1 := ((hh.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h2 := ((hasFDerivAt_id (h x)).sub_const ε).hasMFDerivAt.comp x h1
    exact (ContinuousLinearMap.id_comp _).symm.trans (h2.mfderiv.symm.trans hd)
  · exact hh.isCompact.of_isClosed_subset
      (isClosed_le continuous_const (hh.contMDiff.continuous.sub continuous_const))
      fun x (hx : 0 ≤ h x - ε) => show 0 ≤ h x by linarith

/-- The edge of a compact side has a slab on which the function is a multiple of the height and
the projection is a smooth retraction. -/
theorem IsCompactSide.exists_slab_retraction [T2Space N] [SigmaCompactSpace N]
    (hh : IsCompactSide h) :
    ∃ (ε : ℝ) (r : N → N) (c : {x | h x = 0} × Ioo (-1 : ℝ) 1 → N), 0 < ε ∧ IsOpenEmbedding c ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ r (range c) ∧ (∀ s t, r (c (s, t)) = s ∧ h (c (s, t)) = ε * t) ∧
      ∀ s, c (s, ⟨0, by simp⟩) = s := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  obtain ⟨ε, r, c, hε, hc, -, -, hr, hrc, hmid, -⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood_of_isCompact (U := univ)
      hh.isCompact_zeros isOpen_univ (contMDiffOn_spaceHalfCharts hh.contMDiff.contMDiffOn)
      (by simp) fun x hx => by
        obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v ≠ (0 : ℝ) := by
          by_contra! hall
          exact hh.regular x hx (ContinuousLinearMap.ext hall)
        exact ⟨_, fun hb => absurd hb (by simp [boundary_halfSpaceChartedSpace (𝓡 3)
            (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]),
          fun h0 => hv ((mfderiv_spaceHalfCharts_apply isOpen_univ hh.contMDiff.contMDiffOn
            (mem_univ x) v).trans h0)⟩
  exact ⟨ε, r, c, hε, hc, ((contMDiff_id_of_halfSpace _ _).comp_contMDiffOn hr).comp
    (contMDiff_id_to_halfSpace _ _).contMDiffOn (fun _ hy => hy), hrc, hmid⟩

/-- The edge of a compact side has a slab on which the function is a multiple of the height. -/
theorem IsCompactSide.exists_slab [T2Space N] [SigmaCompactSpace N] (hh : IsCompactSide h) :
    ∃ (ε : ℝ) (c : {x | h x = 0} × Ioo (-1 : ℝ) 1 → N), 0 < ε ∧ IsOpenEmbedding c ∧
      (∀ s t, h (c (s, t)) = ε * t) ∧ ∀ s, c (s, ⟨0, by simp⟩) = s :=
  have ⟨ε, _, c, hε, hc, _, hrc, hmid⟩ := hh.exists_slab_retraction
  ⟨ε, c, hε, hc, fun s t => (hrc s t).2, hmid⟩

end Chartwise

end Canon
