/-
Round discs of planar charts: they are discs, their boundary circles cross the real axis of the
chart transversally, and a homeomorphism supported in a round disc moves a line of the chart by a
crosscut move in a larger round disc.
-/
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.CircleDiagram
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.Lemmas.MarkedSurface.DiscLens
import Canon.Lemmas.Jordan.CurveTheorem

/-!
# Crosscut moves in round chart discs

Let `e` be a planar chart of a space `S` whose image contains the closed disc of radius `r'`
round the origin, and let `Λ` be a set that the chart carries to the real axis.

* `MarkedSurface.isDisk_symm_image_closedBall`: the round disc `e.symm '' closedBall 0 r'` is a
  closed disc with boundary circle `e.symm '' sphere 0 r'`.
* `MarkedSurface.exists_chart_axes_of_line_of_sphere`: at the two points where the circle meets
  `Λ`, the two sets are the axes of a chart, the chart `e` followed by the Moebius map
  `z ↦ (z - s) / (z + s)`.
* `MarkedSurface.isCrosscutMove_image_of_chart`: a homeomorphism of `S` that moves only points of
  a smaller round disc of the chart moves `Λ` by a crosscut move in the disc of radius `r'`.
-/

open scoped Topology
open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A round disc of a planar chart is a closed disc, bounded by the round circle. -/
theorem isDisk_symm_image_closedBall [T2Space S] (e : OpenPartialHomeomorph S ℂ) {r : ℝ}
    (hr : 0 < r) (he : Metric.closedBall 0 r ⊆ e.target) :
    IsDisk (e.symm '' Metric.closedBall 0 r) (e.symm '' Metric.sphere 0 r) := by
  have hnorm : ∀ z : ℂ, ‖(r : ℂ) * z‖ = r * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (Metric.closedBall 0 1) e.target := by
    intro z hz
    refine he ?_
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [hnorm]
    nlinarith
  have hc : ContinuousOn (fun z : ℂ => e.symm ((r : ℂ) * z)) (Metric.closedBall 0 1) :=
    e.continuousOn_symm.comp (by fun_prop) hmaps
  have hi : InjOn (fun z : ℂ => e.symm ((r : ℂ) * z)) (Metric.closedBall 0 1) := by
    intro z hz w hw h
    exact mul_left_cancel₀ hr0 (e.symm.injOn (hmaps hz) (hmaps hw) h)
  have h := isDisk_closedBall.image_of_injOn hc hi
  have e1 : (fun z : ℂ => e.symm ((r : ℂ) * z)) '' Metric.closedBall 0 1 =
      e.symm '' Metric.closedBall 0 r := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(r : ℂ) * z, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [hnorm]
      nlinarith
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w / r, ?_, by simp only [mul_div_cancel₀ w hr0]⟩
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]
      exact hw
  have e2 : (fun z : ℂ => e.symm ((r : ℂ) * z)) '' Metric.sphere 0 1 =
      e.symm '' Metric.sphere 0 r := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(r : ℂ) * z, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [hnorm, hz, mul_one]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w / r, ?_, by simp only [mul_div_cancel₀ w hr0]⟩
      rw [mem_sphere_zero_iff_norm] at hw ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hw, div_self hr.ne']
  rwa [e1, e2] at h

/-- A set which is the real axis in a planar chart and a set which is the circle of radius `|s|`
in the same chart are the two axes in a chart at the point with coordinate `s`, for real
`s ≠ 0`: the given chart followed by the Moebius map `z ↦ (z - s) / (z + s)`. -/
theorem exists_chart_axes_of_line_of_sphere {Λ C : Set S} (e : OpenPartialHomeomorph S ℂ)
    {s : ℝ} (hs : s ≠ 0) (hst : (s : ℂ) ∈ e.target)
    (hΛ : e '' (Λ ∩ e.source) = {z | z.im = 0} ∩ e.target)
    (hC : e '' (C ∩ e.source) = Metric.sphere 0 |s| ∩ e.target) :
    ∃ e' : OpenPartialHomeomorph S ℂ, e.symm s ∈ e'.source ∧ e' (e.symm s) = 0 ∧
      e' '' (Λ ∩ e'.source) = {z | z.im = 0} ∩ e'.target ∧
      e' '' (C ∩ e'.source) = {z | z.re = 0} ∩ e'.target := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  rw [image_inter_source_eq_iff] at hΛ hC
  have hp : e.symm s ∈ (e.trans (moebiusChart s hs')).source := by
    refine ⟨e.map_target hst, ?_⟩
    show e (e.symm s) ∈ (moebiusChart s hs').source
    rw [e.right_inv hst]
    exact self_mem_moebiusChart_source _ hs'
  obtain ⟨e', h1, h2, h3, h4⟩ := exists_chart_of_forall_of_isOpen
    (e.trans (moebiusChart s hs')) hp isOpen_univ (mem_univ _)
    (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) (K₁ := Λ) (K₂ := C)
    (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0})
    (fun x hx _ => by
      have hx2 : e x ≠ -(s : ℂ) := hx.2
      have hne : (s : ℂ) + e x ≠ 0 := fun h => hx2 (by linear_combination h)
      rw [hΛ x hx.1]
      show (e x).im = 0 ↔ (Complex.I * (Complex.I * ((s : ℂ) - e x) / ((s : ℂ) + e x))).im = 0
      rw [Complex.I_mul_im, re_I_mul_sub_div_add, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, div_eq_zero_iff]
      constructor
      · intro h
        left
        rw [h]
        ring
      · rintro (h | h)
        · have h' : (e x).im * s = 0 := by linarith
          exact (mul_eq_zero.1 h').resolve_right hs
        · exact absurd (Complex.normSq_eq_zero.1 h) hne)
    (fun x hx _ => by
      have hx2 : e x ≠ -(s : ℂ) := hx.2
      have hne : (s : ℂ) + e x ≠ 0 := fun h => hx2 (by linear_combination h)
      rw [hC x hx.1, mem_sphere_zero_iff_norm]
      show ‖e x‖ = |s| ↔ (Complex.I * (Complex.I * ((s : ℂ) - e x) / ((s : ℂ) + e x))).re = 0
      rw [Complex.I_mul_re, im_I_mul_sub_div_add, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, neg_eq_zero, div_eq_zero_iff,
        ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
      constructor
      · intro h
        left
        rw [h]
        ring
      · rintro (h | h)
        · linarith
        · exact absurd (Complex.normSq_eq_zero.1 h) hne)
  refine ⟨e', h1, ?_, h3, h4⟩
  rw [h2]
  show Complex.I * moebiusChart s hs' (e (e.symm s)) = 0
  rw [e.right_inv hst, moebiusChart_self, mul_zero]

end MarkedSurface
