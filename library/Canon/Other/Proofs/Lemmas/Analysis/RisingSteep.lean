import Canon.Other.Proofs.Lemmas.Analysis.RisingFunction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Level sets of a rising function

Where a function rises along a vector, the differences of nearby points with equal values stay
away from the line of that vector. So a strictly differentiable map whose differential kills at
most that line is bi-Lipschitz on the level.
-/

open Set Filter Metric
open scoped Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : E → ℝ} {v x : E}

/-- Near a point where a function rises along `v`, the difference of two points with one value is
no longer than a fixed multiple of its distance from each multiple of `v`. -/
theorem RisesWithinAt.eventually_norm_sub_le (h : RisesWithinAt g v univ x) :
    ∃ T > 0, ∀ᶠ q in 𝓝 (x, x), g q.1 = g q.2 →
      ∀ a : ℝ, ‖q.1 - q.2‖ ≤ T * ‖q.1 - q.2 - a • v‖ := by
  obtain ⟨ε, hε, κ, hκ, h⟩ := h
  refine ⟨1 + ‖v‖ / ε, by positivity, ?_⟩
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hε) (ball_mem_nhds x hε)] with q hq heq
  have key : ∀ y y', dist y x < ε → dist y' x < ε → g y = g y' → ∀ a > 0,
      ε * a < ‖y' - y - a • v‖ := by
    intro y y' hy hy' he a ha
    by_contra! hle
    have hu : dist (a⁻¹ • (y' - y)) v ≤ ε := by
      rw [dist_eq_norm, show a⁻¹ • (y' - y) - v = a⁻¹ • (y' - y - a • v) by
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha]
      linarith
    have hy'' : y + a • a⁻¹ • (y' - y) = y' := by
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
    have := h a y (a⁻¹ • (y' - y)) ha.le trivial trivial hy (by rwa [hy'']) hu
    rw [hy'', he] at this
    nlinarith
  intro a
  have hbd : |a| * ε ≤ ‖q.1 - q.2 - a • v‖ := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have := key q.1 q.2 hq.1 hq.2 heq (-a) (neg_pos.2 ha)
      rw [show q.2 - q.1 - (-a) • v = -(q.1 - q.2 - a • v) by module, norm_neg] at this
      rw [abs_of_neg ha]; linarith
    · simp
    · have := key q.2 q.1 hq.2 hq.1 heq.symm a ha
      rw [abs_of_pos ha]; linarith
  calc ‖q.1 - q.2‖ ≤ ‖q.1 - q.2 - a • v‖ + ‖a • v‖ := norm_le_norm_sub_add _ _
    _ = ‖q.1 - q.2 - a • v‖ + ‖v‖ / ε * (|a| * ε) := by
        rw [norm_smul, Real.norm_eq_abs]; field_simp
    _ ≤ ‖q.1 - q.2 - a • v‖ + ‖v‖ / ε * ‖q.1 - q.2 - a • v‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hbd (by positivity))
    _ = (1 + ‖v‖ / ε) * ‖q.1 - q.2 - a • v‖ := by ring

/-- On a level of a function rising along `v`, a strictly differentiable map whose differential
kills only multiples of `v` is bi-Lipschitz near the point. -/
theorem RisesWithinAt.eventually_norm_sub_le_map [FiniteDimensional ℝ E]
    (h : RisesWithinAt g v univ x) {f : E → F} {D : E →L[ℝ] F} (hf : HasStrictFDerivAt f D x)
    (hker : ∀ u, D u = 0 → ∃ a : ℝ, u = a • v) :
    ∃ c₀ > 0, ∀ᶠ q in 𝓝 (x, x), g q.1 = g q.2 → c₀ * ‖q.1 - q.2‖ ≤ ‖f q.1 - f q.2‖ := by
  obtain ⟨T, hT, hTq⟩ := h.eventually_norm_sub_le
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (D : E →ₗ[ℝ] F).ker
  obtain ⟨C, hC, hCD⟩ := LinearMap.exists_antilipschitzWith ((D : E →ₗ[ℝ] F).comp Q.subtype)
    (LinearMap.ker_eq_bot'.2 fun w hw ↦ Subtype.ext
      (Submodule.disjoint_def.1 hQ.disjoint w.1 hw w.2))
  refine ⟨1 / (2 * T * C), by positivity, ?_⟩
  filter_upwards [hTq, hf.isLittleO.def (show (0 : ℝ) < 1 / (2 * T * C) by positivity)]
    with q hq hsmall he
  set d := q.1 - q.2
  obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.1
    (hQ.codisjoint.eq_top.symm ▸ Submodule.mem_top : d ∈ (D : E →ₗ[ℝ] F).ker ⊔ Q)
  obtain ⟨a, rfl⟩ := hker k hk
  have hDd : D d = D w := by
    rw [← hkw, map_add]
    simp [show D (a • v) = 0 from hk]
  have h1 : ‖d‖ ≤ T * (C * ‖D d‖) := by
    refine (hq he a).trans (mul_le_mul_of_nonneg_left ?_ hT.le)
    rw [hDd, show d - a • v = w by rw [← hkw, add_sub_cancel_left]]
    simpa [dist_eq_norm] using hCD.le_mul_dist ⟨w, hw⟩ 0
  have h2 : ‖D d‖ ≤ ‖f q.1 - f q.2‖ + 1 / (2 * T * C) * ‖d‖ :=
    (norm_le_norm_add_norm_sub (f q.1 - f q.2) (D d)).trans (add_le_add le_rfl hsmall)
  have h3 : 1 / (T * C) * ‖d‖ ≤ ‖D d‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h4 : 1 / (T * C : ℝ) = 1 / (2 * T * C) + 1 / (2 * T * C) := by field_simp; ring
  rw [h4, add_mul] at h3
  linarith

end Canon
