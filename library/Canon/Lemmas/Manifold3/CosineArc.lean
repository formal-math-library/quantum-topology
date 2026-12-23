/-
Arcs of a surface pushed off it by a cosine profile.
-/
import Canon.Lemmas.Manifold3.PushedArc

/-!
# Arcs pushed by a cosine profile

Let the point `P t δ` move along a curve of a surface with the parameter `t`, of period `2 π`, and
off the surface with the number `δ`.  Then the curve over an interval of length less than `2 π`,
pushed into one side by a difference of cosines that vanishes at the two ends, is a pushed arc.

## Main results

* `Manifold3.isPushedArc_of_cosine`: the pushed arc.
-/

open Real Set

namespace Manifold3

/-- For a point `u` of the closed unit disc and `0 < c ≤ π`, the number
`cos (c Re u) - cos (c |u|)` lies in `[0, 2]`, and it vanishes exactly when `u` is real. -/
private theorem cos_re_sub_cos_norm {c : ℝ} (hc0 : 0 < c) (hc : c ≤ π) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    0 ≤ cos (c * u.re) - cos (c * ‖u‖) ∧ cos (c * u.re) - cos (c * ‖u‖) ≤ 2 ∧
      (cos (c * u.re) - cos (c * ‖u‖) = 0 ↔ u.im = 0) := by
  have h1 : cos (c * u.re) = cos (c * |u.re|) := by
    rw [← cos_abs (c * u.re), abs_mul, abs_of_pos hc0]
  have h2 : c * |u.re| ≤ c * ‖u‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) hc0.le
  have h3 : c * ‖u‖ ≤ π := by nlinarith [norm_nonneg u]
  have h4 : 0 ≤ c * |u.re| := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    linarith [cos_le_cos_of_nonneg_of_le_pi h4 h3 h2]
  · linarith [cos_le_one (c * u.re), neg_one_le_cos (c * ‖u‖)]
  · rw [h1, sub_eq_zero]
    constructor
    · intro h
      have h5 := injOn_cos ⟨h4, h2.trans h3⟩ ⟨by positivity, h3⟩ h
      exact Complex.abs_re_eq_norm.1 (mul_left_cancel₀ hc0.ne' h5)
    · intro h
      rw [Complex.abs_re_eq_norm.2 h]

/-- **An arc pushed by a cosine profile is a pushed arc.**  Let `0 < c < π` and `σ = ±1`, and let
the handlebody `H` contain the points pushed by numbers `δ` with `0 ≤ σ δ ≤ 1 / 2`, of which
exactly the points with `δ = 0` lie in `H'`.  If the arc `t₀ - c ≤ t ≤ t₀ + c` of the curve misses
`C`, then the arc `t ↦ P t (σ (cos (t - t₀) - cos c) / 4)` over the same interval is this arc of
the surface with its interior pushed into `H`. -/
theorem isPushedArc_of_cosine {M : Type*} [TopologicalSpace M] {P : ℝ → ℝ → M}
    (hP : Continuous fun p : ℝ × ℝ => P p.1 p.2)
    (hinj : ∀ {t t' δ δ' : ℝ}, |δ| ≤ 1 / 2 → |δ'| ≤ 1 / 2 → P t δ = P t' δ' →
      δ = δ' ∧ ∃ k : ℤ, t - t' = k * (2 * π))
    {H H' C : Set M} {t₀ c σ : ℝ} (hc0 : 0 < c) (hc : c < π) (hσ : σ * σ = 1)
    (hH : ∀ t δ, 0 ≤ σ * δ → σ * δ ≤ 1 / 2 → P t δ ∈ H)
    (hH' : ∀ t δ, 0 ≤ σ * δ → σ * δ ≤ 1 / 2 → (P t δ ∈ H' ↔ δ = 0))
    (hC : ∀ x : ℝ, |x| ≤ 1 → P (t₀ + c * x) 0 ∉ C) :
    IsPushedArc H H' C (P (t₀ - c) 0) (P (t₀ + c) 0)
      ((fun t => P t (σ * (cos (t - t₀) - cos c) / 4)) '' Icc (t₀ - c) (t₀ + c)) := by
  have hπ := pi_gt_three
  -- the push of the point `u` of the half disc
  have hσd : ∀ u : ℂ, σ * (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4) =
      (cos (c * u.re) - cos (c * ‖u‖)) / 4 := fun u => by
    linear_combination (cos (c * u.re) - cos (c * ‖u‖)) / 4 * hσ
  have hd0 : ∀ u : ℂ, ‖u‖ ≤ 1 → 0 ≤ σ * (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4) ∧
      σ * (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4) ≤ 1 / 2 := fun u hu => by
    rw [hσd]
    obtain ⟨h1, h2, -⟩ := cos_re_sub_cos_norm hc0 hc.le hu
    constructor <;> linarith
  have hdz : ∀ u : ℂ, ‖u‖ ≤ 1 →
      (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4 = 0 ↔ u.im = 0) := fun u hu => by
    rw [← (cos_re_sub_cos_norm hc0 hc.le hu).2.2]
    constructor
    · intro h
      have h1 := hσd u
      rw [h, mul_zero] at h1
      linarith
    · intro h
      rw [h]
      ring
  have habs : ∀ u : ℂ, ‖u‖ ≤ 1 → |σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4| ≤ 1 / 2 :=
    fun u hu => by
      have h1 := hd0 u hu
      have hσ1 : |σ| = 1 := by
        have h2 : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
        nlinarith [abs_nonneg σ]
      calc |σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4|
          = |σ| * |σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4| := by rw [hσ1, one_mul]
        _ = σ * (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4) := by
          rw [← abs_mul, abs_of_nonneg h1.1]
        _ ≤ 1 / 2 := h1.2
  refine ⟨fun u => P (t₀ + c * u.re) (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Continuous fun u : ℂ =>
        (t₀ + c * u.re, σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4) := by fun_prop
    exact (hP.comp h).continuousOn
  · rintro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ huv
    obtain ⟨hduv, k, hk⟩ := hinj (habs u hu1) (habs v hv1) huv
    have hre : u.re = v.re := by
      have h1 : c * (u.re - v.re) = k * (2 * π) := by linarith
      have hur := abs_le.1 ((Complex.abs_re_le_norm u).trans hu1)
      have hvr := abs_le.1 ((Complex.abs_re_le_norm v).trans hv1)
      have h2 : |u.re - v.re| ≤ 2 :=
        abs_le.2 ⟨by linarith [hur.1, hvr.2], by linarith [hur.2, hvr.1]⟩
      have h3 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
        have h4 : |(k : ℝ) * (2 * π)| = |(k : ℝ)| * (2 * π) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        rw [← h4, ← h1, abs_mul, abs_of_pos hc0]
        nlinarith
      have h5 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right h3 (by positivity)
      have h6 : |k| < 1 := by exact_mod_cast h5
      rw [Int.abs_lt_one_iff.1 h6, Int.cast_zero, zero_mul] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hc0.ne'
      · linarith
    have hnorm : ‖u‖ = ‖v‖ := by
      have h1 : cos (c * ‖u‖) = cos (c * ‖v‖) := by
        have hu' := hσd u
        rw [hduv, hσd v, hre] at hu'
        linarith
      have h2 := injOn_cos ⟨by positivity, by nlinarith [norm_nonneg u]⟩
        ⟨by positivity, by nlinarith [norm_nonneg v]⟩ h1
      exact mul_left_cancel₀ hc0.ne' h2
    have him : u.im = v.im := by
      have h1 := Complex.sq_norm u
      have h2 := Complex.sq_norm v
      rw [Complex.normSq_apply] at h1 h2
      rw [hnorm, hre] at h1
      exact (sq_eq_sq₀ hu2 hv2).1 (by nlinarith)
    exact Complex.ext hre him
  · rintro _ ⟨u, ⟨hu1, -⟩, rfl⟩
    exact hH _ _ (hd0 u hu1).1 (hd0 u hu1).2
  · rintro u ⟨hu1, -⟩
    rw [hH' _ _ (hd0 u hu1).1 (hd0 u hu1).2, hdz u hu1]
  · have h1 : σ * (cos (c * (-1 : ℂ).re) - cos (c * ‖(-1 : ℂ)‖)) / 4 = 0 :=
      (hdz (-1) (by simp)).2 (by simp)
    change P (t₀ + c * (-1 : ℂ).re) _ = _
    rw [h1]
    congr 1
    simp
    ring
  · have h1 : σ * (cos (c * (1 : ℂ).re) - cos (c * ‖(1 : ℂ)‖)) / 4 = 0 :=
      (hdz 1 (by simp)).2 (by simp)
    change P (t₀ + c * (1 : ℂ).re) _ = _
    rw [h1]
    congr 1
    simp
  · ext y
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have hur := abs_le.1 ((Complex.abs_re_le_norm u).trans hu1.le)
      refine ⟨t₀ + c * u.re, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      change P (t₀ + c * u.re) (σ * (cos (t₀ + c * u.re - t₀) - cos c) / 4) =
        P (t₀ + c * u.re) (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4)
      rw [hu1, mul_one, add_sub_cancel_left]
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hx1 : -1 ≤ (t - t₀) / c := by
        rw [le_div_iff₀ hc0]
        linarith
      have hx2 : (t - t₀) / c ≤ 1 := by
        rw [div_le_iff₀ hc0]
        linarith
      have hx3 : 0 ≤ 1 - ((t - t₀) / c) ^ 2 := by nlinarith
      have hn : ‖(⟨(t - t₀) / c, √(1 - ((t - t₀) / c) ^ 2)⟩ : ℂ)‖ = 1 := by
        rw [norm_eq_one_iff_sq]
        change ((t - t₀) / c) ^ 2 + √(1 - ((t - t₀) / c) ^ 2) ^ 2 = 1
        rw [Real.sq_sqrt hx3]
        ring
      have hcx : c * ((t - t₀) / c) = t - t₀ := mul_div_cancel₀ _ hc0.ne'
      refine ⟨⟨(t - t₀) / c, √(1 - ((t - t₀) / c) ^ 2)⟩, ⟨hn, Real.sqrt_nonneg _⟩, ?_⟩
      change P (t₀ + c * ((t - t₀) / c)) (σ * (cos (c * ((t - t₀) / c)) -
        cos (c * ‖(⟨(t - t₀) / c, √(1 - ((t - t₀) / c) ^ 2)⟩ : ℂ)‖)) / 4) =
        P t (σ * (cos (t - t₀) - cos c) / 4)
      rw [hn, mul_one, hcx, add_sub_cancel]
  · rintro u ⟨hu1, -⟩ him
    change P (t₀ + c * u.re) (σ * (cos (c * u.re) - cos (c * ‖u‖)) / 4) ∉ C
    rw [(hdz u hu1).2 him]
    exact hC u.re ((Complex.abs_re_le_norm u).trans hu1)

end Manifold3
