/-
Smooth images of codimension two or more do not disconnect a manifold.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Topology.Grid.SideFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Complements of images of small dimension

If the image of a second countable manifold of dimension `m`, possibly with boundary, meets an
open set of a vector space of dimension greater than `m + 1`, then from two points outside it
almost every third point is seen along segments which miss it.  So such an image does not
disconnect a convex open set, and, read in charts, it does not disconnect an open set of interior
points of a manifold, whose other points it leaves nonempty.

## Main results

* `Convex.isPreconnected_sdiff_of_image`: the statement in a convex open set.
* `Manifold.isPreconnected_sdiff_of_image`: the statement on a manifold.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ P HP}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HP S] [IsManifold J 1 S]
  [SecondCountableTopology S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Images of small dimension do not disconnect a convex open set.** -/
theorem Convex.isPreconnected_sdiff_of_image {B : Set E} (hB : Convex ℝ B) (hBo : IsOpen B)
    (hdim : finrank ℝ P + 1 < finrank ℝ E) {G : Set E} {s : Set S} (hs : IsOpen s) {g : S → E}
    (hg : ContMDiffOn J 𝓘(ℝ, E) 1 g s) (hG : G ∩ B ⊆ g '' s) :
    IsPreconnected (B \ G) := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  classical
  -- the cones over the image from the two points
  set Φ : S × ℝ → E := fun u =>
    if u.2 < 0 then p + (-u.2) • (g u.1 - p) else q + u.2 • (g u.1 - q) with hΦdef
  set D : Set (S × ℝ) := s ×ˢ (Iio 0 ∪ Ioi 0)
  have hD : IsOpen D := hs.prod (isOpen_Iio.union isOpen_Ioi)
  have hΦ : ContMDiffOn (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) 1 Φ D := by
    intro u hu
    have h1 : ContMDiffWithinAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) 1 (fun u : S × ℝ => g u.1) D u :=
      (hg u.1 hu.1).comp u contMDiffWithinAt_fst fun v hv => hv.1
    have h2 : ContMDiffWithinAt (J.prod 𝓘(ℝ)) 𝓘(ℝ) 1 (fun u : S × ℝ => u.2) D u :=
      contMDiffWithinAt_snd
    rcases hu.2 with hu2 | hu2
    · refine (((contDiff_const.add (contDiff_fst.neg.smul (contDiff_snd.sub contDiff_const)) :
          ContDiff ℝ 1 fun v : ℝ × E => p + (-v.1) • (v.2 - p)).contMDiff.contMDiffAt
          ).comp_contMDiffWithinAt u (h2.prodMk_space h1)).congr_of_eventuallyEq
        (f₁ := Φ) ?_ (if_pos hu2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage continuous_snd).mem_nhds hu2)] with v hv
      exact if_pos hv
    · refine (((contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const)) :
          ContDiff ℝ 1 fun v : ℝ × E => q + v.1 • (v.2 - q)).contMDiff.contMDiffAt
          ).comp_contMDiffWithinAt u (h2.prodMk_space h1)).congr_of_eventuallyEq
        (f₁ := Φ) ?_ (if_neg (not_lt.2 (le_of_lt hu2)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds hu2)] with v hv
      exact if_neg (not_lt.2 (le_of_lt hv))
  obtain ⟨r, hr, hrn⟩ := (Manifold.dense_compl_image_of_contMDiffOn hD hΦ
    (by simpa [finrank_prod] using hdim)).inter_open_nonempty B hBo ⟨p, hp.1⟩
  have key : ∀ c ∈ B \ G, (∀ a : ℝ, 0 < a → ∀ x ∈ s, g x = c + a • (r - c) → False) →
      segment ℝ c r ⊆ B \ G := by
    intro c hc h y hy
    refine ⟨hB.segment_subset hc.1 hr hy, fun hyG => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hG ⟨hyG, hB.segment_subset hc.1 hr hy⟩
    rw [segment_eq_image'] at hy
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hy
    rcases ha.eq_or_lt with rfl | ha
    · exact hc.2 (by simpa using hyG)
    · exact h a ha x hx hxy
  have hsolve : ∀ (c : E) (a : ℝ), 0 < a → ∀ x, g x = c + a • (r - c) →
      c + a⁻¹ • (g x - c) = r := by
    intro c a ha x hx
    rw [hx, add_sub_cancel_left, inv_smul_smul₀ ha.ne', add_sub_cancel]
  have h1 : segment ℝ p r ⊆ B \ G := key p hp fun a ha x hx hxy =>
    hrn ⟨(x, -a⁻¹), ⟨hx, Or.inl (neg_lt_zero.2 (inv_pos.2 ha))⟩, by
      simp [hΦdef, inv_pos.2 ha, hsolve p a ha x hxy]⟩
  have h2 : segment ℝ q r ⊆ B \ G := key q hq fun a ha x hx hxy =>
    hrn ⟨(x, a⁻¹), ⟨hx, Or.inr (inv_pos.2 ha)⟩, by
      simp [hΦdef, not_lt.2 (inv_pos.2 ha).le, hsolve q a ha x hxy]⟩
  exact ⟨segment ℝ p r ∪ segment ℝ q r, union_subset h1 h2,
    Or.inl (left_mem_segment ℝ p r), Or.inr (left_mem_segment ℝ q r),
    ((convex_segment p r).isPreconnected).union r (right_mem_segment ℝ p r)
      (right_mem_segment ℝ q r) (convex_segment q r).isPreconnected⟩

namespace Manifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Images of small dimension do not disconnect.**  An open preconnected set of interior points
stays preconnected without a set that is covered there by the image of a manifold of codimension
two or more, and it stays nonempty. -/
theorem isPreconnected_sdiff_of_image (hdim : finrank ℝ P + 1 < finrank ℝ E) {V G : Set M}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVi : ∀ x ∈ V, I.IsInteriorPoint x) {c : S → M}
    (hc : ContMDiff J I 1 c) (hG : G ∩ V ⊆ range c) :
    IsPreconnected (V \ G) ∧ (V.Nonempty → (V \ G).Nonempty) := by
  -- the statement in a small chart at a point
  have hloc : ∀ z ∈ V, ∀ U ∈ 𝓝 z, ∃ W ∈ 𝓝 z, W ⊆ U ∧ IsPreconnected ((W ∩ V) \ G) ∧
      ((W ∩ V) \ G).Nonempty := by
    intro z hz U hU
    have h1 : (extChartAt I z).target ∈ 𝓝 (extChartAt I z z) := by
      have h := extChartAt_target_mem_nhdsWithin (I := I) z
      rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint (hVi z hz))] at h
    have h2 : (extChartAt I z).symm ⁻¹' (U ∩ V) ∈ 𝓝 (extChartAt I z z) :=
      extChartAt_preimage_mem_nhds (inter_mem hU (hV.mem_nhds hz))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
    set B := Metric.ball (extChartAt I z z) r
    set W := (extChartAt I z).symm '' B with hW
    have hWo : IsOpen W := by
      rw [hW, (extChartAt I z).symm_image_eq_source_inter_preimage fun y hy => (hball hy).1]
      exact (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
        Metric.isOpen_ball
    have hso : IsOpen (c ⁻¹' W) := hWo.preimage hc.continuous
    have hWs : W ⊆ (extChartAt I z).source := by
      rintro _ ⟨y, hy, rfl⟩
      exact (extChartAt I z).map_target (hball hy).1
    have hcs : ContMDiffOn J 𝓘(ℝ, E) 1 (extChartAt I z ∘ c) (c ⁻¹' W) :=
      contMDiffOn_extChartAt.comp hc.contMDiffOn fun x hx => by
        simpa only [extChartAt_source, mem_preimage] using hWs hx
    have hGB : (extChartAt I z).symm ⁻¹' G ∩ B ⊆ (extChartAt I z ∘ c) '' (c ⁻¹' W) := by
      intro y hy
      obtain ⟨x, hxy⟩ := hG ⟨hy.1, (hball hy.2).2.2⟩
      exact ⟨x, mem_preimage.2 (hxy ▸ mem_image_of_mem _ hy.2),
        (congrArg (extChartAt I z) hxy).trans ((extChartAt I z).right_inv (hball hy.2).1)⟩
    have hWV : W ∩ V = W := inter_eq_left.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      exact (hball hy).2.2
    have himg : W \ G = (extChartAt I z).symm '' (B \ (extChartAt I z).symm ⁻¹' G) := by
      rw [image_sdiff_preimage]
    refine ⟨W, hWo.mem_nhds ⟨_, Metric.mem_ball_self hr, extChartAt_to_inv z⟩,
      fun x ⟨y, hy, h⟩ => h ▸ (hball hy).2.1, ?_, ?_⟩ <;> rw [hWV, himg]
    · exact ((convex_ball _ r).isPreconnected_sdiff_of_image Metric.isOpen_ball hdim hso hcs
        hGB).image _ ((continuousOn_extChartAt_symm z).mono fun y hy => (hball hy.1).1)
    · obtain ⟨y, hy, hyn⟩ := (dense_compl_image_of_contMDiffOn hso hcs
        (by omega)).inter_open_nonempty B Metric.isOpen_ball ⟨_, Metric.mem_ball_self hr⟩
      exact ⟨_, mem_image_of_mem _ ⟨hy, fun hG' => hyn (hGB ⟨hG', hy⟩)⟩⟩
  refine ⟨hVc.sdiff_of_forall_exists_nhds fun z hz => hloc z hz.1, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨W, -, -, -, x, hx⟩ := hloc z hz univ univ_mem
  exact ⟨x, hx.1.2, hx.2⟩

end Manifold
