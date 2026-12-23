import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Crossing
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The sides of the curves of a planar network

A coherent orientation of the regions of a curve system says on which side of a curve the positive
region lies, by the points on the normals of the curve. The same holds for all paths that leave the
curve transversally.

## Main results

* `PlanarAlgebra.CurveSystem.IsCoherent.eventually_mem`: paths to the left of a curve start in the
  positive region.
* `PlanarAlgebra.CurveSystem.IsCoherent.eventually_mem_sdiff`: paths to the right of a curve start
  in the negative region.
-/

open Set Filter Topology Metric FurtherNotions.PlanarIsotopy

namespace PlanarAlgebra

/-- If the set `X` touches a line at the point `z`, two paths that leave `z` on the same side of the
line start in the same region of the complement of `X`. -/
theorem eventually_mem_connectedComponentIn {X : Set ℂ} {z : ℂ} {l : ℂ →L[ℝ] ℝ}
    (hX : ∀ κ > 0, ∀ᶠ w in 𝓝 z, w ∈ X → ‖l (w - z)‖ ≤ κ * ‖w - z‖) {p q : ℝ → ℂ} {a b : ℂ}
    (hp : HasDerivAt p a 0) (hp0 : p 0 = z) (ha : 0 < l a) (hq : HasDerivAt q b 0) (hq0 : q 0 = z)
    (hb : 0 < l b) : ∀ᶠ r in 𝓝[>] (0 : ℝ), q r ∈ connectedComponentIn Xᶜ (p r) := by
  obtain ⟨κ, hκ, hκa, hκb⟩ : ∃ κ > 0, κ * ‖a‖ < l a ∧ κ * ‖b‖ < l b := by
    have h0 : ∀ a : ℂ, Tendsto (fun κ : ℝ => κ * ‖a‖) (𝓝[>] 0) (𝓝 0) := fun a =>
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (zero_mul _))
    obtain ⟨κ, ⟨h1, h2⟩, h3⟩ := (((h0 a).eventually_lt_const ha).and
      ((h0 b).eventually_lt_const hb) |>.and self_mem_nhdsWithin).exists
    exact ⟨κ, h3, h1, h2⟩
  obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff_ball.1 (hX κ hκ)
  set W : Set ℂ := {w | κ * ‖w - z‖ < l (w - z)} ∩ ball z δ
  have hW : W ⊆ Xᶜ := fun w hw hwX =>
    (hw.1.trans_le ((le_abs_self _).trans (hδX w hw.2 hwX))).false
  have hWc : IsPreconnected W := by
    have h1 : ConvexOn ℝ univ fun w : ℂ => κ * ‖w‖ - l w :=
      (convexOn_univ_norm.smul hκ.le).sub (l.toLinearMap.concaveOn convex_univ)
    have h2 := (h1.translate_right (-z)).convex_lt 0
    refine (Convex.inter ?_ (convex_ball z δ)).isPreconnected
    simpa [Function.comp_def, neg_add_eq_sub, sub_neg] using h2
  have key : ∀ {p : ℝ → ℂ} {a : ℂ}, HasDerivAt p a 0 → p 0 = z → κ * ‖a‖ < l a →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), p r ∈ W := fun {p a} hp hp0 ha => by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hp).mono_left
      (nhdsWithin_mono 0 fun r (hr : 0 < r) => hr.ne')
    have h2 : Continuous fun w : ℂ => l w - κ * ‖w‖ := by fun_prop
    have h3 : ball z δ ∈ 𝓝 (p 0) := hp0 ▸ ball_mem_nhds z hδ
    filter_upwards [(h2.tendsto a).comp h1 |>.eventually_const_lt (sub_pos.2 ha),
      self_mem_nhdsWithin, nhdsWithin_le_nhds (hp.continuousAt.eventually_mem h3)] with r h4 h5 h6
    refine ⟨?_, h6⟩
    have h7 : (0 : ℝ) < r := h5
    rw [Function.comp_apply, slope_def_module, hp0, sub_zero, map_smul, norm_smul, norm_inv,
      Real.norm_of_nonneg h7.le, smul_eq_mul, mul_left_comm, ← mul_sub] at h4
    exact sub_pos.1 ((mul_pos_iff_of_pos_left (inv_pos.2 h7)).1 h4)
  filter_upwards [key hp hp0 hκa, key hq hq0 hκb] with r h1 h2
  exact hWc.subset_connectedComponentIn h1 hW h2

namespace CurveSystem

variable {C : CurveSystem} {B P : Set ℂ} {s : Fin C.m ⊕ Fin C.l} {t : ℝ}

/-- The curves of a system touch the tangents of its curves. -/
theorem eventually_le (ht : t ∈ Icc (0 : ℝ) 1) (hne : C.curve s t ∉ range C.endpoint)
    {l : ℂ →L[ℝ] ℝ} (hl : l (deriv (C.curve s) t) = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ w in 𝓝 (C.curve s t), w ∈ C.support → ‖l (w - C.curve s t)‖ ≤ κ * ‖w - C.curve s t‖ := by
  have h1 := ((C.smooth s).differentiable (by simp) t).hasDerivAt
  have h2 := (HasDerivAtFilter.isTheta_sub h1 (C.regular s t)).isBigO_symm.comp_tendsto
    (tendsto_id.prodMk tendsto_const_pure)
  have h3 := (l.hasFDerivAt.comp_hasDerivAt t h1).isLittleO
  rw [← eventually_nhdsWithin_iff, ← map_nhds_curve C ht hne, eventually_map]
  simp only [hl, Function.comp_apply, smul_zero, sub_zero] at h3
  simpa using (h3.trans_isBigO h2).bound hκ

/-- Two paths that leave a curve on the same side start in the same region. -/
theorem eventually_mem_region (hB : IsClosed B) (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : C.curve s t ∉ range C.endpoint) (hzB : C.curve s t ∉ B) {σ : ℝ} (hσ : σ ≠ 0) {q : ℝ → ℂ}
    {v : ℂ} (hq : HasDerivAt q v 0) (h0 : q 0 = C.curve s t)
    (hv : 0 < σ * (starRingEnd ℂ (deriv (C.curve s) t) * v).im) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, q r ∈ connectedComponentIn (C.support ∪ B)ᶜ
      (C.curve s t + σ * r * Complex.I * deriv (C.curve s) t) := by
  set d := deriv (C.curve s) t
  let l : ℂ →L[ℝ] ℝ :=
    σ • Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ d))
  have hl : ∀ w, l w = σ * (starRingEnd ℂ d * w).im := fun w => rfl
  have hld : l d = 0 := by
    rw [hl, mul_comm _ d, Complex.mul_conj, Complex.ofReal_im, mul_zero]
  have hlI : l (σ * Complex.I * d) = σ ^ 2 * Complex.normSq d := by
    have h1 : starRingEnd ℂ d * (σ * Complex.I * d) = σ * Complex.I * (d * starRingEnd ℂ d) := by
      ring
    rw [hl, h1, Complex.mul_conj]
    simp [sq, mul_assoc]
  refine eventually_mem_connectedComponentIn (z := C.curve s t) (l := l) (fun κ hκ => ?_)
    (a := σ * Complex.I * d) ?_ (by simp) ?_ hq h0 hv
  · filter_upwards [eventually_le ht hne hld hκ, hB.isOpen_compl.mem_nhds hzB] with w h1 h2 h3
    exact h1 (h3.resolve_right h2)
  · have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (σ * Complex.I * d)).const_add (C.curve s t)
    simpa [mul_right_comm] using h1
  · rw [hlI]
    exact mul_pos (by positivity) (Complex.normSq_pos.2 (C.regular s t))

namespace IsCoherent

variable (h : C.IsCoherent B P) (hB : IsClosed B) (ht : t ∈ Icc (0 : ℝ) 1)
  (hne : C.curve s t ∉ range C.endpoint) (hzB : C.curve s t ∉ B) {q : ℝ → ℂ} {v : ℂ}
  (hq : HasDerivAt q v 0) (h0 : q 0 = C.curve s t)
include h hB ht hne hzB hq h0

/-- **Paths that leave a curve to the left start in the positive region.** -/
theorem eventually_mem (hv : 0 < (starRingEnd ℂ (deriv (C.curve s) t) * v).im) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), q r ∈ P := by
  filter_upwards [h.2.2 s t ht hne, eventually_mem_region hB ht hne hzB one_ne_zero hq h0
    (by rwa [one_mul])] with r h1 h2
  rw [Complex.ofReal_one, one_mul] at h2
  exact h.2.1 _ h1.1 h2

/-- **Paths that leave a curve to the right start in the negative region.** -/
theorem eventually_mem_sdiff (hv : (starRingEnd ℂ (deriv (C.curve s) t) * v).im < 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), q r ∈ (C.support ∪ B)ᶜ \ P := by
  filter_upwards [h.2.2 s t ht hne, eventually_mem_region hB ht hne hzB (σ := -1) (by norm_num) hq
    h0 (by linarith)] with r h1 h2
  have h3 : C.curve s t + (-1 : ℝ) * r * Complex.I * deriv (C.curve s) t =
      C.curve s t - r * Complex.I * deriv (C.curve s) t := by
    push_cast
    ring
  rw [h3] at h2
  refine ⟨connectedComponentIn_subset _ _ h2, fun h4 => h1.2.2 (h.2.1 _ h4 ?_)⟩
  rw [← connectedComponentIn_eq h2]
  exact mem_connectedComponentIn h1.2.1

end IsCoherent

end CurveSystem

end PlanarAlgebra
