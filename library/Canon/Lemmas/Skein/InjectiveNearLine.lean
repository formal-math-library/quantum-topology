/-
A map of a rectangle which embeds its middle line embeds a thinner rectangle about it.
-/
import Canon.Lemmas.Skein.TangleStack
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Injectivity near the middle line of a rectangle

A continuously differentiable map of a convex set with injective differential at a point of the
set is injective near that point within the set, also at the edges and corners.  So a map of the
closed rectangle `[0, 1] × [-1, 1]` which is injective on the middle line, with injective
differential there, is injective on every thin enough rectangle about that line.

## Main results

* `Skein.exists_injOn_nhdsWithin_of_injective_mfderivWithin`: injectivity near a point.
* `Skein.exists_pos_injOn_thinRect`: injectivity near the middle line.
-/

noncomputable section

open Filter Function Set
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ G H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J 1 N]

/-- A continuously differentiable map of a convex set with injective differential at a point of
the set is injective near the point within the set. -/
theorem exists_injOn_nhdsWithin_of_injective_mfderivWithin [FiniteDimensional ℝ E] {f : E → N}
    {s : Set E} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    (hf : ContMDiffOn 𝓘(ℝ, E) J 1 f s) {x : E} (hx : x ∈ s)
    (hinj : Injective (mfderivWithin 𝓘(ℝ, E) J f s x)) :
    ∃ U ∈ 𝓝[s] x, InjOn f U := by
  set e := extChartAt J (f x)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
    ((hf x hx).continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := J) _))
  set t := Metric.ball x ε ∩ s
  set h : E → G := e ∘ f
  have ht : Convex ℝ t := (convex_ball _ _).inter hs
  have htu : UniqueDiffOn ℝ t := by
    rw [show t = s ∩ Metric.ball x ε from inter_comm _ _]
    exact hsu.inter Metric.isOpen_ball
  have hht : ContDiffOn ℝ 1 h t := by
    refine contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp (hf.mono inter_subset_right) ?_)
    intro y hy
    have := hεs hy
    rwa [mem_preimage, extChartAt_source] at this
  have hd : fderivWithin ℝ h t x = mfderivWithin 𝓘(ℝ, E) J f s x := by
    rw [show t = s ∩ Metric.ball x ε from inter_comm _ _,
      fderivWithin_inter (Metric.ball_mem_nhds _ hε),
      ((hf x hx).mdifferentiableWithinAt one_ne_zero).mfderivWithin]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, CompTriple.comp_eq, preimage_id_eq, id_eq, modelWithCornersSelf_coe,
      range_id, inter_univ]
    rfl
  have hxt : x ∈ t := ⟨Metric.mem_ball_self hε, hx⟩
  have hAi : Injective (fderivWithin ℝ h t x) := by
    rw [hd]
    exact hinj
  set A := fderivWithin ℝ h t x
  obtain ⟨K, hK, hAK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hAi)
  set C : ℝ := ((K : ℝ)⁻¹) / 2
  have hK0 : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1
    (hht.continuousOn_fderivWithin htu le_rfl x hxt) C hC
  refine ⟨Metric.ball x δ ∩ t, inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ))
    (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)) self_mem_nhdsWithin),
    fun y hy z hz hyz => ?_⟩
  have key := ((convex_ball x δ).inter ht).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := h) (f' := fderivWithin ℝ h t) (φ := A) (C := C)
    (fun w hw => ((hht.differentiableOn one_ne_zero w hw.2).hasFDerivWithinAt).mono
      inter_subset_right)
    (fun w hw => by
      have := hclose hw.2 (Metric.mem_ball.1 hw.1)
      rw [dist_eq_norm] at this
      exact this.le) hy hz
  rw [show h y = h z from congrArg e hyz, sub_self, zero_sub, norm_neg] at key
  have hlow := hAK.le_mul_dist (z - y) 0
  simp only [map_zero, dist_zero_right, ContinuousLinearMap.coe_coe] at hlow
  have : ‖z - y‖ ≤ 2⁻¹ * ‖z - y‖ := by
    calc ‖z - y‖ ≤ K * ‖A (z - y)‖ := hlow
      _ ≤ K * (C * ‖z - y‖) := by gcongr
      _ = 2⁻¹ * ‖z - y‖ := by simp only [C]; field_simp
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (z - y)]))).symm

/-- A map of the rectangle `[0, 1] × [-1, 1]` which is injective on the middle line with injective
differential there is injective on every thin enough rectangle about that line. -/
theorem exists_pos_injOn_thinRect [T2Space N] {φ : ℝ × ℝ → N}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J 1 φ bandRect)
    (hline : InjOn (fun t => φ (t, 0)) (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J φ bandRect (t, 0))) :
    ∃ δ > 0, δ ≤ 1 ∧ InjOn φ (Icc 0 1 ×ˢ Icc (-δ) δ) := by
  have hconv : Convex ℝ bandRect := (convex_Icc _ _).prod (convex_Icc _ _)
  have hu : UniqueDiffOn ℝ bandRect := uniqueMDiffOn_iff_uniqueDiffOn.1
    TangleStack.uniqueMDiffOn_bandRect
  set g : bandRect → N := fun p => φ p
  set L : Set bandRect := {p | (p : ℝ × ℝ).2 = 0}
  have : CompactSpace bandRect := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hLc : IsCompact L :=
    (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).isCompact
  have hLi : InjOn g L := by
    rintro ⟨⟨s, x⟩, hs⟩ (rfl : x = 0) ⟨⟨t, y⟩, ht⟩ (rfl : y = 0) e
    exact Subtype.ext (Prod.ext (hline hs.1 ht.1 e) rfl)
  obtain ⟨W, hW, hWi⟩ := hLi.exists_mem_nhdsSet hLc
    (fun p _ => hφ.continuousOn.domRestrict.continuousAt) (by
      rintro ⟨⟨t, x⟩, hp⟩ (rfl : x = 0)
      obtain ⟨U, hU, hUi⟩ :=
        exists_injOn_nhdsWithin_of_injective_mfderivWithin hconv hu hφ hp (hd t hp.1)
      refine ⟨Subtype.val ⁻¹' U, ?_, fun a ha b hb e => Subtype.ext (hUi ha hb e)⟩
      rw [nhds_subtype_eq_comap_nhdsWithin]
      exact preimage_mem_comap hU)
  obtain ⟨O, hO, hLO, hOW⟩ := mem_nhdsSet_iff_exists.1 hW
  obtain ⟨O', hO', rfl⟩ := hO
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ p ∈ bandRect, |p.2| ≤ δ → p ∈ O' := by
    obtain ⟨u, v, huo, hvo, h0u, h0v, huv⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ))) hO'
      (fun p hp => by
        obtain ⟨t, x⟩ := p
        obtain rfl : x = 0 := hp.2
        exact hLO (show (⟨(t, 0), hp.1, by norm_num⟩ : bandRect) ∈ L from rfl))
    obtain ⟨d, hd0, hdv⟩ := Metric.isOpen_iff.1 hvo 0 (h0v rfl)
    refine ⟨d / 2, by linarith, fun p hp hpd => huv ⟨h0u hp.1, hdv ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun p hp q hq e => ?_⟩
  have key : ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-min δ 1) (min δ 1), r ∈ bandRect ∧ r ∈ O' := by
    intro r hr
    have h1 := min_le_right δ 1
    have hr' : r ∈ bandRect := ⟨hr.1, by linarith [hr.2.1], by linarith [hr.2.2]⟩
    exact ⟨hr', hδO r hr' ((abs_le.2 hr.2).trans (min_le_left _ _))⟩
  exact congrArg Subtype.val (hWi (hOW (show (⟨p, (key p hp).1⟩ : bandRect) ∈ _ from (key p hp).2))
    (hOW (show (⟨q, (key q hq).1⟩ : bandRect) ∈ _ from (key q hq).2)) e)

end Skein
