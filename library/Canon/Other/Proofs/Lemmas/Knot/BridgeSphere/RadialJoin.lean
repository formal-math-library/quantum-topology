import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Joining the points just beyond a hypersurface

Near a point at which a hypersurface `{f = 0}` is crossed by the radial lines, the points just
beyond it in a radial direction, on the negative side, are joined to one of them through negative
points further out in that direction.

## Main result

* `Canon.exists_radial_join`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon

/-- If the derivative of `f` along the radial lines, times `s`, is negative along a radial
segment, `f` falls along the segment in the direction `s`. -/
lemma lt_along_radial_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {s : ℝ} {u : E} {r r' : ℝ}
    (hlt' : 0 < s * (r' - r))
    (hmem : ∀ τ ∈ Icc (0 : ℝ) 1, s * fderiv ℝ f ((r + τ * (r' - r)) • u)
      ((r + τ * (r' - r)) • u) < 0)
    (hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r + τ * (r' - r)) :
    f (r' • u) < f (r • u) := by
  set k : ℝ → ℝ := fun τ => f ((r + τ * (r' - r)) • u)
  have hk : ∀ τ, HasDerivAt k ((r' - r) * fderiv ℝ f ((r + τ * (r' - r)) • u) u) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => (r + τ * (r' - r)) • u) ((r' - r) • u) τ := by
      simpa using (((hasDerivAt_id τ).mul_const (r' - r)).const_add r).smul_const u
    simpa [k, Function.comp_def] using
      (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ h1
  have hneg : ∀ τ ∈ Icc (0 : ℝ) 1, (r' - r) * fderiv ℝ f ((r + τ * (r' - r)) • u) u < 0 := by
    intro τ hτ
    have hb := hmem τ hτ
    rw [map_smul, smul_eq_mul] at hb
    set T := fderiv ℝ f ((r + τ * (r' - r)) • u) u
    have : s * T < 0 := by
      by_contra hh
      nlinarith [mul_nonneg (hpos τ hτ).le (not_lt.1 hh)]
    by_contra hge
    nlinarith [mul_pos hlt' (neg_pos.2 this), mul_nonneg (mul_self_nonneg s) (not_lt.1 hge)]
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) (f := k)
    (fun τ _ => (hk τ).continuousAt.continuousWithinAt) fun τ hτ => by
      rw [interior_Icc] at hτ
      rw [(hk τ).deriv]
      exact hneg τ (Ioo_subset_Icc_self hτ)
  simpa [k] using hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

/-- The segment between two unit vectors at distance less than one, pushed out to the sphere,
keeps at most their distance from the first. -/
lemma dist_normalise_segment_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u u₀ : E} (hun : ‖u‖ = 1) (hu₀ : ‖u₀‖ = 1) (hd : dist u u₀ < 1) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    u₀ + τ • (u - u₀) ≠ 0 ∧
      dist (‖u₀ + τ • (u - u₀)‖⁻¹ • (u₀ + τ • (u - u₀))) u₀ ≤ dist u u₀ := by
  set k : ℝ := 1 - dist u u₀ ^ 2 / 2
  have hk : ⟪u₀, u⟫ = k := by
    show ⟪u₀, u⟫ = 1 - dist u u₀ ^ 2 / 2
    rw [dist_eq_norm, norm_sub_sq_real, hun, hu₀, real_inner_comm]; ring
  set v := u₀ + τ • (u - u₀)
  have hv : ⟪u₀, v⟫ = 1 - τ * (1 - k) := by
    simp [v, inner_add_right, inner_sub_right, real_inner_smul_right, hu₀, hk]; ring
  have hvn : ‖v‖ ≤ 1 := by
    rw [show v = (1 - τ) • u₀ + τ • u by simp [v, sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    simp [norm_smul, hu₀, hun, abs_of_nonneg hτ.1, abs_of_nonneg (sub_nonneg.2 hτ.2)]
  have hv0 : v ≠ 0 := fun h => by
    have h' : (1 : ℝ) - τ * (1 - k) = 0 := by simpa [h] using hv.symm
    simp only [k] at h'
    have hd1 : dist u u₀ < 1 := hd
    nlinarith [hτ.1, hτ.2, dist_nonneg (x := u) (y := u₀), mul_self_lt_mul_self
      (dist_nonneg (x := u) (y := u₀)) hd1]
  refine ⟨hv0, ?_⟩
  rw [dist_eq_norm, dist_eq_norm,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_sub_sq_real, norm_sub_sq_real,
    show ‖‖v‖⁻¹ • v‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) hv0, hun, hu₀,
    real_inner_smul_left, real_inner_comm u₀ v, real_inner_comm u₀ u, hv, hk]
  have hk1 : k ≤ 1 := by simp only [k]; nlinarith [dist_nonneg (x := u) (y := u₀)]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  suffices k * ‖v‖ ≤ 1 - τ * (1 - k) by
    have : k ≤ ‖v‖⁻¹ * (1 - τ * (1 - k)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hvpos]; exact this
    linarith
  have hk0 : 0 ≤ k := by
    have := mul_self_lt_mul_self (dist_nonneg (x := u) (y := u₀)) hd
    simp only [k]; nlinarith
  nlinarith [mul_le_of_le_one_right hk0 hvn, hτ.1, hτ.2]

/-- If the zero set of `f` is crossed at `y₀` by the radial line in the direction `s = ± 1` into
negative values, near `y₀` each zero `p` is adherent to a preconnected set through one fixed
point of negative values, lying beyond `p` or beyond `y₀` in that direction. -/
theorem exists_radial_join {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {y₀ : E} (hy₀ : y₀ ≠ 0) (h0 : f y₀ = 0) {s : ℝ} (hs : s * s = 1)
    (hlt : s * fderiv ℝ f y₀ y₀ < 0) :
    ∃ N ∈ 𝓝 y₀, ∃ q : E, ∀ p ∈ N, f p = 0 → ∃ T : Set E, IsPreconnected T ∧ q ∈ T ∧
      p ∈ closure T ∧ ∀ z ∈ T, f z < 0 ∧
        (s * ‖p‖ ^ 2 < s * ‖z‖ ^ 2 ∨ s * ‖y₀‖ ^ 2 < s * ‖z‖ ^ 2) := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ q ∈ Metric.ball y₀ δ, s * fderiv ℝ f q q < 0 := by
    have hcont : Continuous fun q => s * fderiv ℝ f q q :=
      continuous_const.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_id)
    exact Metric.eventually_nhds_iff_ball.1 (hcont.continuousAt.eventually (gt_mem_nhds hlt))
  set R := ‖y₀‖ with hRdef
  have hR : 0 < R := norm_pos_iff.2 hy₀
  set u₀ := R⁻¹ • y₀ with hu₀def
  have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy₀
  have hRu : R • u₀ = y₀ := by simp [hu₀def, smul_smul, hR.ne']
  set η : ℝ := min (δ / 4) (R / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hsabs : |s| = 1 := by
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
  set R₁ := R + s * η with hR₁
  have hR₁' : |R₁ - R| ≤ η := by simp [hR₁, abs_mul, hsabs, abs_of_pos hη]
  have hpos : ∀ {r}, |r - R| ≤ η → 0 < r := fun h => by
    linarith [(abs_le.1 h).1, min_le_right (δ / 4) (R / 2)]
  have hin : ∀ u, ‖u‖ = 1 → dist u u₀ < δ / (4 * R) → ∀ r, |r - R| ≤ η →
      r • u ∈ Metric.ball y₀ δ := fun u hu hd r hr => by
    rw [Metric.mem_ball, dist_eq_norm, ← hRu,
      show r • u - R • u₀ = (r - R) • u + R • (u - u₀) by simp [smul_sub, sub_smul]]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR,
      ← dist_eq_norm]
    have hd' : R * dist u u₀ < R * (δ / (4 * R)) := mul_lt_mul_of_pos_left hd hR
    rw [show R * (δ / (4 * R)) = δ / 4 by field_simp] at hd'
    linarith [hr.trans (min_le_left _ _)]
  have hbetween : ∀ u, ‖u‖ = 1 → dist u u₀ < δ / (4 * R) → ∀ r r', |r - R| ≤ η →
      |r' - R| ≤ η → 0 < s * (r' - r) → f (r' • u) < f (r • u) := by
    intro u hu hd r r' hr hr' hlt'
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, |r + τ * (r' - r) - R| ≤ η := fun τ hτ => by
      obtain ⟨a1, a2⟩ := abs_le.1 hr
      obtain ⟨b1, b2⟩ := abs_le.1 hr'
      rw [abs_le]
      constructor <;> nlinarith [hτ.1, hτ.2]
    exact lt_along_radial_segment hf hlt' (fun τ hτ => hball _ (hin u hu hd _ (hmem τ hτ)))
      fun τ hτ => hpos (hmem τ hτ)
  have htop : f (R₁ • u₀) < 0 := by
    have := hbetween u₀ hu₀ (by rw [dist_self]; positivity) R R₁ (by simp [hη.le]) hR₁'
      (by rw [hR₁, add_sub_cancel_left, ← mul_assoc, hs, one_mul]; exact hη)
    rwa [hRu, h0] at this
  obtain ⟨δ', hδ', hcap, hδ'1⟩ : ∃ δ' > 0, (∀ u, ‖u‖ = 1 → dist u u₀ < δ' →
      dist u u₀ < δ / (4 * R) ∧ f (R₁ • u) < 0) ∧ δ' ≤ 1 := by
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff_ball.1
      (((hf.continuous.comp (continuous_const_smul R₁)).continuousAt (x := u₀)).eventually
        (gt_mem_nhds htop))
    exact ⟨min d (min 1 (δ / (4 * R))), lt_min hd (lt_min one_pos (by positivity)),
      fun u _ h' => ⟨h'.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
        hd' u (h'.trans_le (min_le_left _ _))⟩, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hgrow : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < s * (b - a) → s * a ^ 2 < s * b ^ 2 :=
    fun {a b} ha hb h => by
      nlinarith [mul_pos h (add_pos ha hb)]
  have hu : ContinuousAt (fun p : E => ‖p‖⁻¹ • p) y₀ :=
    (continuousAt_id.norm.inv₀ (by simpa using hy₀)).smul continuousAt_id
  have hN : ∀ᶠ p in 𝓝 y₀, dist (‖p‖⁻¹ • p) u₀ < δ' ∧ |‖p‖ - R| < η ∧ 0 < s * (R₁ - ‖p‖) := by
    refine ((((continuous_id.dist continuous_const).continuousAt).comp hu).eventually
      (gt_mem_nhds ?_)).and
      (((continuous_norm.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds ?_)).and
        ((continuous_const.mul (continuous_const.sub continuous_norm)).continuousAt.eventually
          (lt_mem_nhds ?_)))
    · show dist (‖y₀‖⁻¹ • y₀) u₀ < δ'
      rw [← hRdef, ← hu₀def, dist_self]; exact hδ'
    · show |‖y₀‖ - R| < η
      simpa [← hRdef] using hη
    · show 0 < s * (R₁ - ‖y₀‖)
      rw [← hRdef, hR₁, add_sub_cancel_left, ← mul_assoc, hs, one_mul]; exact hη
  refine ⟨_, hN, R₁ • u₀, fun p ⟨hpd, hpr, hps⟩ hfp => ?_⟩
  have hp0 : 0 < ‖p‖ := hpos hpr.le
  set u := ‖p‖⁻¹ • p with hudef
  have hun : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hp0)
  have hpu : ‖p‖ • u = p := by simp [hudef, smul_smul, hp0.ne']
  obtain ⟨hud, -⟩ := hcap u hun hpd
  set S : Set E := (fun τ : ℝ => (‖p‖ + τ * (R₁ - ‖p‖)) • u) '' Ioc 0 1
  set L : Set E := (fun τ : ℝ => R₁ • ‖u₀ + τ • (u - u₀)‖⁻¹ • (u₀ + τ • (u - u₀))) '' Icc 0 1
  have hline : ∀ τ ∈ Icc (0 : ℝ) 1, u₀ + τ • (u - u₀) ≠ 0 ∧
      dist (‖u₀ + τ • (u - u₀)‖⁻¹ • (u₀ + τ • (u - u₀))) u₀ < δ' := fun τ hτ =>
    ⟨(dist_normalise_segment_le hun hu₀ (hpd.trans_le hδ'1) hτ).1,
      (dist_normalise_segment_le hun hu₀ (hpd.trans_le hδ'1) hτ).2.trans_lt hpd⟩
  refine ⟨S ∪ L, ?_, Or.inr ⟨0, by simp, by simp [hu₀]⟩, ?_, ?_⟩
  · refine IsPreconnected.union (R₁ • u) ⟨1, by simp, by simp⟩ ⟨1, by simp, by simp [hun]⟩
      (isPreconnected_Ioc.image _ (by fun_prop)) (isPreconnected_Icc.image _ ?_)
    refine (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun τ hτ =>
      norm_ne_zero_iff.2 (hline τ hτ).1) (by fun_prop)).const_smul R₁
  · refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun τ : ℝ => (‖p‖ + τ * (R₁ - ‖p‖)) • u) ?_ ?_
    · have hc1 : Continuous fun τ : ℝ => (‖p‖ + τ * (R₁ - ‖p‖)) • u := by fun_prop
      have := (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hpu] using this
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with τ hτ
      exact Or.inl ⟨τ, hτ, rfl⟩
  · rintro z (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · have habs : |‖p‖ + τ * (R₁ - ‖p‖) - R| ≤ η := by
        obtain ⟨a1, a2⟩ := abs_le.1 hpr.le
        obtain ⟨b1, b2⟩ := abs_le.1 hR₁'
        rw [abs_le]
        constructor <;> nlinarith [hτ.1, hτ.2]
      have hd : 0 < s * (‖p‖ + τ * (R₁ - ‖p‖) - ‖p‖) := by
        rw [add_sub_cancel_left, mul_left_comm]; exact mul_pos hτ.1 hps
      have hlt' := hbetween u hun hud ‖p‖ _ hpr.le habs hd
      rw [hpu, hfp] at hlt'
      refine ⟨hlt', Or.inl ?_⟩
      rw [norm_smul, hun, mul_one, Real.norm_eq_abs, abs_of_pos (hpos habs)]
      exact hgrow hp0 (hpos habs) hd
    · obtain ⟨hv0, hvd⟩ := hline τ hτ
      set w := ‖u₀ + τ • (u - u₀)‖⁻¹ • (u₀ + τ • (u - u₀))
      have hwn : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv0
      refine ⟨(hcap w hwn hvd).2, Or.inr ?_⟩
      show s * ‖y₀‖ ^ 2 < s * ‖R₁ • w‖ ^ 2
      rw [norm_smul, hwn, mul_one, Real.norm_eq_abs, abs_of_pos (hpos hR₁'), ← hRdef]
      exact hgrow hR (hpos hR₁') (by
        rw [hR₁, add_sub_cancel_left, ← mul_assoc, hs, one_mul]; exact hη)

end Canon
