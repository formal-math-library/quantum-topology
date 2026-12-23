import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Interpolation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Germs of increasing functions

A germ of a smooth function with positive derivative extends to such a function of the line, and
so does its inverse. With the interpolation of two increasing functions this gives changes of
parameter with given germs at both ends of an interval.

## Main results

* `Canon.exists_increasing_of_germ`, `Canon.exists_increasing_inverse`.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff

namespace Canon

/-- A smooth function with positive derivative near a point continues to one on the whole line. -/
theorem exists_increasing_of_germ {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x) (hd : 0 < deriv f a) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ F =ᶠ[𝓝 a] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  set B := Metric.ball a r
  have hon : ContDiffOn ℝ ∞ f B := fun x hx => (hball x hx).contDiffWithinAt
  have hderiv : ContDiffOn ℝ ∞ (deriv f) B := hon.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have hev : ∀ᶠ x in 𝓝 a, 0 < deriv f x :=
    ((hderiv.continuousOn.continuousAt (Metric.ball_mem_nhds a hr)).eventually
      (eventually_gt_nhds hd))
  obtain ⟨s, hs, hpos⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set e := min r s / 4
  have he : 0 < e := by positivity
  have her : 4 * e ≤ r := by have := min_le_left r s; simp only [e]; linarith
  have hes : 4 * e ≤ s := by have := min_le_right r s; simp only [e]; linarith
  let χ : ContDiffBump a := ⟨e, 2 * e, he, by linarith⟩
  set d : ℝ → ℝ := fun x => deriv f x * χ x + (1 - χ x) with hd_def
  have hsmooth : ContDiff ℝ ∞ d := by
    refine ContDiff.add (contDiff_iff_contDiffAt.2 fun x => ?_) (contDiff_const.sub χ.contDiff)
    by_cases hx : x ∈ B
    · exact (hderiv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).mul χ.contDiff.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hfar : 2 * e < dist x a := by
        have : r ≤ dist x a := not_lt.1 fun h => hx (Metric.mem_ball.2 h)
        linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (eventually_gt_nhds hfar)] with y hy
      rw [χ.zero_of_le_dist (show χ.rOut ≤ dist y a from hy.le), mul_zero]
  have hdpos : ∀ x, 0 < d x := fun x => by
    rcases eq_or_ne (χ x) 0 with h | h
    · simp [hd_def, h]
    · have hx : dist x a < s := by
        by_contra hfar
        exact h (χ.zero_of_le_dist (show 2 * e ≤ dist x a by linarith [not_lt.1 hfar]))
      have hp := hpos x (Metric.mem_ball.2 hx)
      have h1 : 0 < χ x := lt_of_le_of_ne χ.nonneg (Ne.symm h)
      have h2 := χ.le_one (x := x)
      simp only [hd_def]
      nlinarith [mul_pos hp h1]
  set F : ℝ → ℝ := fun x => f a + ∫ t in a..x, d t
  have hF : ∀ x, HasDerivAt F (d x) x := fun x =>
    (Skein.Plumbing.hasDerivAt_primitive hsmooth.continuous a x).const_add (f a)
  have hFd : deriv F = d := funext fun x => (hF x).deriv
  refine ⟨F, contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt, hFd ▸ hsmooth⟩,
    fun x => hFd ▸ hdpos x, ?_⟩
  have hsub : Metric.ball a e ⊆ B := Metric.ball_subset_ball (by linarith)
  have hcon : IsPreconnected (Metric.ball a e) := (convex_ball a e).isPreconnected
  have heq : ∀ x ∈ Metric.ball a e, deriv F x = deriv f x := fun x hx => by
    rw [hFd, hd_def]
    simp [χ.one_of_mem_closedBall (show x ∈ Metric.closedBall a χ.rIn from
      Metric.ball_subset_closedBall hx)]
  filter_upwards [Metric.ball_mem_nhds a he] with x hx
  exact Metric.isOpen_ball.eqOn_of_deriv_eq hcon
    (fun y _ => (hF y).differentiableAt.differentiableWithinAt)
    ((hon.mono hsub).differentiableOn (by simp)) heq (Metric.mem_ball_self he)
    (by simp [F]) hx

/-- A smooth increasing function of the line has, near a point, an inverse that is one too. -/
theorem exists_increasing_inverse {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x)
    (a : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧ g (f a) = a ∧
      (∀ᶠ u in 𝓝 a, g (f u) = u) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  have hd : ∀ u, HasDerivAt f (deriv f u) u := fun u => (hf.differentiable (by simp) u).hasDerivAt
  set e := hf.contDiffAt.toOpenPartialHomeomorph f
    ((hd a).hasFDerivAt_equiv (hf' a).ne') (by simp) with he
  have hfe : ⇑e = f := by simp [he]
  have has : a ∈ e.source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source ((hd a).hasFDerivAt_equiv (hf' a).ne')
      (by simp)
  have hat : f a ∈ e.target := hfe ▸ e.map_source has
  have hinv : e.symm (f a) = a := by
    have := e.left_inv has
    rwa [hfe] at this
  have hder : HasDerivAt e.symm (deriv f a)⁻¹ (f a) :=
    e.hasDerivAt_symm hat (hf' a).ne' (by rw [hinv, hfe]; exact hd a)
  have hsm : ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ e.symm y := by
    filter_upwards [e.open_target.mem_nhds hat] with y hy
    refine e.contDiffAt_symm_deriv (hf' (e.symm y)).ne' hy ?_ (hfe ▸ hf.contDiffAt)
    rw [hfe]
    exact hd _
  obtain ⟨g, hg, hg', hge⟩ :=
    exists_increasing_of_germ hsm (by rw [hder.deriv]; exact inv_pos.2 (hf' a))
  refine ⟨g, hg, hg', hge.self_of_nhds.trans hinv, ?_, ?_⟩
  · filter_upwards [(hf.continuous.tendsto a).eventually hge, e.open_source.mem_nhds has]
      with u hu hs
    rw [hu]
    have := e.left_inv hs
    rwa [hfe] at this
  · filter_upwards [hge, e.open_target.mem_nhds hat] with y hy ht
    rw [hy]
    have := e.right_inv ht
    rwa [hfe] at this

end Canon

end
