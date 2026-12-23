/-
Smooth families of arcs continue beyond their ends.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Tangle.FramingClass
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth families of arcs continue beyond their ends

A smooth family of curves in a manifold without boundary, defined for parameters in `[0, 1]`, is
near any time the restriction of a smooth family of curves defined on the line.

## Main results

* `Links5.SurfaceSkein.exists_extension`: the continuation.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.SurfaceSkein

/-- A smooth clock that runs normally near a time and always stays near it. -/
theorem exists_clock (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ᶠ t in 𝓝 a, τ t = t) ∧ ∀ t, |τ t - a| < r := by
  obtain ⟨ρ, hρ, hid, hmem⟩ := TangleB.Curve.exists_contDiff_clamp (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨fun t => a + (ρ ((t - a) / r + 1 / 2) - 1 / 2) * r, ?_, ?_, fun t => ?_⟩
  · exact contDiff_const.add (((hρ.comp (((contDiff_id.sub contDiff_const).div_const _).add
      contDiff_const)).sub contDiff_const).mul contDiff_const)
  · have hc : ContinuousAt (fun t => (t - a) / r + 1 / 2) a := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (Icc_mem_nhds (a := 0) (b := 1) (by simp)
      (by norm_num))] with t ht
    rw [hid _ ht, add_sub_cancel_right, div_mul_cancel₀ _ hr.ne', add_sub_cancel]
  · obtain ⟨h₁, h₂⟩ := hmem ((t - a) / r + 1 / 2)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_left hr (abs_lt.2 ⟨by linarith, by linarith⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {f : ℝ × ℝ → N} {a : ℝ}
  (hf : ∀ᶠ t in 𝓝 a, ∀ s ∈ Icc (0 : ℝ) 1,
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (univ ×ˢ Icc 0 1) (t, s))
include hf

/-- A smooth family of arcs continues beyond an end, near each time. -/
theorem exists_eventually_contMDiffAt {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ g : ℝ × ℝ → N, ∀ᶠ z in 𝓝 (a, c), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g z ∧
      (z.2 ∈ Icc (0 : ℝ) 1 → g z = f z) := by
  set φ := extChartAt I (f (a, c))
  obtain ⟨δ, hδ, hsrc⟩ : ∃ δ > 0, ∀ z ∈ Metric.closedBall (a, c) δ, z.2 ∈ Icc (0 : ℝ) 1 →
      f z ∈ φ.source ∧ ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (univ ×ˢ Icc 0 1) z := by
    have h := eventually_nhdsWithin_iff.1
      ((hf.self_of_nhds c hc).continuousWithinAt.preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds (I := I) (f (a, c))))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      (h.and ((continuousAt_fst (p := (a, c))).eventually hf))
    refine ⟨δ / 2, half_pos hδ, fun z hz hz' => ?_⟩
    obtain ⟨h₁, h₂⟩ := h (y := z) (lt_of_le_of_lt hz (half_lt_self hδ))
    exact ⟨h₁ ⟨trivial, hz'⟩, h₂ z.2 hz'⟩
  have hlt : max 0 (c - δ) < min 1 (c + δ) :=
    max_lt (lt_min one_pos (by linarith [hc.1])) (lt_min (by linarith [hc.2]) (by linarith))
  have hmem : ∀ {z : ℝ × ℝ}, z ∈ Icc (a - δ) (a + δ) ×ˢ Icc (max 0 (c - δ)) (min 1 (c + δ)) ↔
      z ∈ Metric.closedBall (a, c) δ ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
    intro z
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
    simp only [mem_prod, mem_Icc, max_le_iff, le_min_iff]
    tauto
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (convex_Icc (a - δ) (a + δ)) (by
      rw [interior_Icc]
      exact nonempty_Ioo.2 (by linarith)) isClosed_Icc hlt (f := φ ∘ f)
    (contMDiffOn_iff_contDiffOn.1 fun z hz => by
      obtain ⟨h₁, h₂⟩ := hsrc z (hmem.1 hz).1 (hmem.1 hz).2
      exact (contMDiffAt_extChartAt' (extChartAt_source I (f (a, c)) ▸ h₁)).comp_contMDiffWithinAt z
        (h₂.mono fun z hz => ⟨trivial, (hmem.1 hz).2⟩))
  have hball : Metric.ball (a, c) δ ⊆ Icc (a - δ) (a + δ) ×ˢ univ := fun z hz => by
    have h := Metric.ball_subset_closedBall hz
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc] at h
    exact ⟨h.1, trivial⟩
  have hgat : ∀ z ∈ Metric.ball (a, c) δ, ContDiffAt ℝ ∞ g z := fun z hz =>
    hg.contDiffAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hball)
  have hgac : g (a, c) = φ (f (a, c)) := by
    have h := hmem.2 ⟨Metric.mem_closedBall_self hδ.le, hc⟩
    exact hgf a h.1 c h.2
  refine ⟨φ.symm ∘ g, ?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hδ,
    (hgat _ (Metric.mem_ball_self hδ)).continuousAt.preimage_mem_nhds
      (hgac ▸ extChartAt_target_mem_nhds (I := I) (f (a, c)))] with z hz hz'
  refine ⟨((contMDiffOn_extChartAt_symm _).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds hz')).comp z (hgat z hz).contMDiffAt, fun h => ?_⟩
  have hm := hmem.2 ⟨Metric.ball_subset_closedBall hz, h⟩
  exact (congrArg φ.symm (hgf z.1 hm.1 z.2 hm.2)).trans
    (φ.left_inv (hsrc z (Metric.ball_subset_closedBall hz) h).1)

/-- **A smooth family of arcs extends to a smooth family of curves**, near each time. -/
theorem exists_extension : ∃ F : ℝ × ℝ → N, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F ∧
    ∀ᶠ t in 𝓝 a, ∀ s ∈ Icc (0 : ℝ) 1, F (t, s) = f (t, s) := by
  obtain ⟨g, hg⟩ := exists_eventually_contMDiffAt hf ⟨le_rfl, zero_le_one⟩
  obtain ⟨g', hg'⟩ := exists_eventually_contMDiffAt hf ⟨zero_le_one, le_rfl⟩
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff.1 hg
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff.1 hg'
  obtain ⟨r₃, hr₃, h₃⟩ := Metric.eventually_nhds_iff.1 hf
  obtain ⟨r, hr, hr1, hr₁', hr₂', hr₃'⟩ : ∃ r > 0, r < 1 ∧ r < r₁ ∧ r < r₂ ∧ r < r₃ := by
    obtain ⟨r, hr, h⟩ := exists_between (lt_min one_pos (lt_min hr₁ (lt_min hr₂ hr₃)))
    simp only [lt_min_iff] at h
    exact ⟨r, hr, h⟩
  set F : ℝ × ℝ → N := fun z => if z.2 < 0 then g z else if 1 < z.2 then g' z else f z with hF
  have hFs : ∀ t, |t - a| < r → ∀ s ∈ Ioo (-r) (1 + r),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ F (t, s) := fun t ht s hs => by
    have hta : ∀ᶠ z in 𝓝 (t, s), |z.1 - a| < r :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ht
    have hsc : ∀ c, |s - c| < r → ∀ᶠ z in 𝓝 (t, s), |z.2 - c| < r := fun c hc =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hc
    rcases le_or_gt s 0 with h₀ | h₀
    · have hs0 : |s - 0| < r := by rw [sub_zero, abs_of_nonpos h₀]; linarith [hs.1]
      refine (h₁ (y := (t, s)) (max_lt (ht.trans hr₁') (hs0.trans hr₁'))).1.congr_of_eventuallyEq ?_
      filter_upwards [hta, hsc 0 hs0] with z hz hz'
      by_cases hz₀ : z.2 < 0
      · exact if_pos hz₀
      · have hz₁ : z.2 ≤ 1 := by linarith [(abs_lt.1 hz').2]
        simp only [hF, if_neg hz₀, if_neg hz₁.not_gt]
        exact ((h₁ (y := z) (max_lt (hz.trans hr₁') (hz'.trans hr₁'))).2 ⟨not_lt.1 hz₀, hz₁⟩).symm
    rcases le_or_gt 1 s with h₀' | h₀'
    · have hs1 : |s - 1| < r := by rw [abs_of_nonneg (sub_nonneg.2 h₀')]; linarith [hs.2]
      refine (h₂ (y := (t, s)) (max_lt (ht.trans hr₂') (hs1.trans hr₂'))).1.congr_of_eventuallyEq ?_
      filter_upwards [hta, hsc 1 hs1] with z hz hz'
      have hz₀ : 0 ≤ z.2 := by linarith [(abs_lt.1 hz').1]
      by_cases hz₁ : 1 < z.2
      · simp only [hF, if_neg hz₀.not_gt, if_pos hz₁]
      · simp only [hF, if_neg hz₀.not_gt, if_neg hz₁]
        exact ((h₂ (y := z) (max_lt (hz.trans hr₂') (hz'.trans hr₂'))).2 ⟨hz₀, not_lt.1 hz₁⟩).symm
    · have hev : ∀ᶠ z in 𝓝 (t, s), z.2 ∈ Ioo (0 : ℝ) 1 :=
        continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds h₀ h₀')
      refine ((h₃ (y := t) (ht.trans hr₃') s ⟨h₀.le, h₀'.le⟩).contMDiffAt
        (hev.mono fun z hz => ⟨trivial, Ioo_subset_Icc_self hz⟩)).congr_of_eventuallyEq
          (hev.mono fun z hz => ?_)
      simp only [hF, if_neg hz.1.le.not_gt, if_neg hz.2.le.not_gt]
  obtain ⟨τ, hτ, hτa, hτr⟩ := exists_clock a hr
  obtain ⟨ρ, hρ, hρid, hρr⟩ := TangleB.Curve.exists_contDiff_clamp (half_pos hr)
  refine ⟨fun z => F (τ z.1, ρ z.2), fun z => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hρr z.2
    exact (hFs (τ z.1) (hτr z.1) (ρ z.2) ⟨by linarith, by linarith⟩).comp z
      ((hτ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd)).contMDiff.contMDiffAt
  · filter_upwards [hτa] with t ht s hs
    simp only [ht, hρid s hs, F]
    rw [if_neg hs.1.not_gt, if_neg hs.2.not_gt]

end Links5.SurfaceSkein

end
