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

namespace Canon

/-- For `l < l' ≤ m ≤ r' < r` and `δ > 0` there is a smooth function with positive derivative
that fixes every point outside `(l, r)` and maps `[l', r']` into `(m - δ, m + δ)`. -/
theorem exists_increasing_squeeze {l l' m r' r δ : ℝ} (hl : l < l') (hl' : l' ≤ m) (hr' : m ≤ r')
    (hr : r' < r) (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t, t ∉ Ioo l r → f t = t) ∧
      ∀ t ∈ Icc l' r', |f t - m| < δ := by
  let ε : ℝ := min (1 / 2) (δ / (2 * (r' - l' + 1)))
  have hD : 0 < r' - l' + 1 := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let a : ℝ → ℝ := fun t => smoothTransition ((t - l) / (l' - l))
  let b : ℝ → ℝ := fun t => smoothTransition ((r - t) / (r - r'))
  let f : ℝ → ℝ := fun t => t - (1 - ε) * (a t * b t * (t - m))
  have ha : ContDiff ℝ ∞ a :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hb : ContDiff ℝ ∞ b :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_id.sub (contDiff_const.mul ((ha.mul hb).mul (contDiff_id.sub contDiff_const)))
  have ha1 : ∀ t, l' ≤ t → a t = 1 := fun t ht => smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by linarith)]; linarith)
  have hb1 : ∀ t, t ≤ r' → b t = 1 := fun t ht => smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by linarith)]; linarith)
  have ham : Monotone a := fun x y hxy => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hbm : Antitone b := fun x y hxy => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  refine ⟨f, hf, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hd : HasDerivAt f (1 - (1 - ε) * ((deriv a t * b t + a t * deriv b t) * (t - m) +
        a t * b t)) t := by
      refine ((hasDerivAt_id' t).sub ((((ha.differentiable (by simp) t).hasDerivAt.mul
        (hb.differentiable (by simp) t).hasDerivAt).mul
          ((hasDerivAt_id' t).sub_const m)).const_mul (1 - ε))).congr_deriv ?_
      simp
    have h1 : deriv a t * (t - m) ≤ 0 := by
      rcases le_or_gt t m with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos ham.deriv_nonneg (by linarith)
      · have he : a =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [eventually_gt_nhds (hl'.trans_lt h)] with u hu
          exact ha1 u hu.le
        simp [he.deriv_eq]
    have h2 : deriv b t * (t - m) ≤ 0 := by
      rcases le_or_gt m t with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg hbm.deriv_nonpos (by linarith)
      · have he : b =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [eventually_lt_nhds (h.trans_le hr')] with u hu
          exact hb1 u hu.le
        simp [he.deriv_eq]
    rw [hd.deriv]
    have hab : a t * b t ≤ 1 := mul_le_one₀ (smoothTransition.le_one _)
      (smoothTransition.nonneg _) (smoothTransition.le_one _)
    have e1 : (deriv a t * b t + a t * deriv b t) * (t - m) =
        (deriv a t * (t - m)) * b t + a t * (deriv b t * (t - m)) := by ring
    have h3 : (deriv a t * (t - m)) * b t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 (smoothTransition.nonneg _)
    have h4 : a t * (deriv b t * (t - m)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) h2
    rw [e1]
    nlinarith
  · have h0 : a t * b t = 0 := by
      rcases not_and_or.1 ht with h | h <;> push Not at h
      · exact mul_eq_zero_of_left (smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _
      · exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    simp [f, h0]
  · have he : f t - m = ε * (t - m) := by
      simp only [f, ha1 t ht.1, hb1 t ht.2]; ring
    have h1 : |t - m| ≤ r' - l' + 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : ε * (2 * (r' - l' + 1)) ≤ δ :=
      (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    rw [he, abs_mul, abs_of_pos hε0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hε0.le]

/-- The convex combinations of the identity and a function with positive derivative, along a
smooth parameter in `[0, 1]`, are strictly increasing. -/
lemma strictMono_squeeze_family {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t)
    (s : ℝ) :
    StrictMono (fun t => t + smoothTransition s * (f t - t)) ∧
      ∀ t, 0 < deriv (fun t => t + smoothTransition s * (f t - t)) t := by
  have h : ∀ t, HasDerivAt (fun t => t + smoothTransition s * (f t - t))
      (1 + smoothTransition s * (deriv f t - 1)) t := fun t =>
    ((hasDerivAt_id' t).add (((hf.differentiable (by simp) t).hasDerivAt.sub
      (hasDerivAt_id' t)).const_mul _))
  have hp : ∀ t, 0 < 1 + smoothTransition s * (deriv f t - 1) := fun t => by
    rcases (smoothTransition.le_one s).lt_or_eq with h1 | h1
    · nlinarith [hd t, smoothTransition.nonneg s]
    · rw [h1]; linarith [hd t]
  exact ⟨strictMono_of_hasDerivAt_pos h hp, fun t => by rw [(h t).deriv]; exact hp t⟩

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

end Canon
