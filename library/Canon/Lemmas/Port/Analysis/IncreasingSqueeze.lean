import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing an interval towards a point

A smooth increasing function that is the identity outside an interval and brings a given closed
subinterval as near as wished to one of its points, and the family of convex combinations that
joins it to the identity. A smooth increasing function may also fix a half line and be bounded
by any number beyond its end.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Port

/-- For `a < b` there is a smooth function with positive derivative that fixes every point up to
`a` and takes no value from `b` on. -/
theorem exists_bounded_squeeze {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ≤ a, f t = t) ∧ ∀ t, f t < b := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u => u ^ 2 * deriv smoothTransition u)
    ((continuous_id.pow 2).mul (smoothTransition.contDiff.continuous_deriv (n := ∞)
      (by simp))).continuousOn
  set C : ℝ := 1 / (|K| + 1) with hC
  have hC0 : 0 < C := by positivity
  let w : ℝ → ℝ := fun u => 1 + C * (smoothTransition u * u)
  have hw : ∀ u, 1 ≤ w u := fun u => by
    have : 0 ≤ smoothTransition u * u := by
      rcases le_or_gt u 0 with h | h
      · simp [smoothTransition.zero_of_nonpos h]
      · exact mul_nonneg (smoothTransition.nonneg u) h.le
    have := mul_nonneg hC0.le this
    simp only [w]; linarith
  let φ : ℝ → ℝ := fun u => u / w u
  have hwd : ContDiff ℝ ∞ w :=
    contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.mul contDiff_id))
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.div hwd fun u => by linarith [hw u]
  have hbound : ∀ u, C * (u ^ 2 * deriv smoothTransition u) < 1 := fun u => by
    rcases lt_or_ge u 0 with h | h
    · have he : smoothTransition =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds h] with v hv
        exact smoothTransition.zero_of_nonpos hv.le
      simp [he.deriv_eq]
    · rcases lt_or_ge 1 u with h1 | h1
      · have he : smoothTransition =ᶠ[𝓝 u] fun _ => 1 := by
          filter_upwards [eventually_gt_nhds h1] with v hv
          exact smoothTransition.one_of_one_le hv.le
        simp [he.deriv_eq]
      · calc C * (u ^ 2 * deriv smoothTransition u) ≤ C * |K| :=
              mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hK u ⟨h, h1⟩)).trans
                (le_abs_self K)) hC0.le
          _ < 1 := by rw [hC, one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
  have hφd : ∀ u, 0 < deriv φ u := fun u => by
    have hd : HasDerivAt φ
        ((1 * w u - u * (C * (deriv smoothTransition u * u + smoothTransition u * 1))) / w u ^ 2)
        u :=
      (hasDerivAt_id' u).div ((((smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
        u).hasDerivAt.mul (hasDerivAt_id' u)).const_mul C |>.const_add 1) (by linarith [hw u])
    rw [hd.deriv]
    refine div_pos ?_ (by have := hw u; positivity)
    calc (0 : ℝ) < 1 - C * (u ^ 2 * deriv smoothTransition u) := by linarith [hbound u]
      _ = _ := by simp only [w]; ring
  have hφu : ∀ u, φ u < 1 + 1 / C := fun u => by
    have hpos : 0 < 1 / C := by positivity
    rw [div_lt_iff₀ (by linarith [hw u])]
    rcases le_or_gt 1 u with h | h
    · have : (1 + 1 / C) * w u = 1 + 1 / C + (C + 1) * u := by
        simp only [w, smoothTransition.one_of_one_le h]
        field_simp
      rw [this]
      nlinarith
    · nlinarith [hw u]
  set ε : ℝ := (b - a) / (1 + 1 / C) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  refine ⟨fun t => a + ε * φ ((t - a) / ε),
    contDiff_const.add
      (contDiff_const.mul (hφ.comp ((contDiff_id.sub contDiff_const).div_const ε))),
    fun t => ?_, fun t ht => ?_, fun t => ?_⟩
  · have hd : HasDerivAt (fun t => a + ε * φ ((t - a) / ε))
        (ε * (deriv φ ((t - a) / ε) * (1 / ε))) t :=
      ((((hφ.differentiable (by simp)) _).hasDerivAt.comp t
        (((hasDerivAt_id' t).sub_const a).div_const ε)).const_mul ε).const_add a
    rw [hd.deriv]
    exact mul_pos hε0 (mul_pos (hφd _) (by positivity))
  · have : smoothTransition ((t - a) / ε) = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le)
    simp [φ, w, this]
    field_simp
    linarith
  · have h := mul_lt_mul_of_pos_left (hφu ((t - a) / ε)) hε0
    rw [hε, div_mul_cancel₀ _ (by positivity), ← hε] at h
    linarith

end Port
