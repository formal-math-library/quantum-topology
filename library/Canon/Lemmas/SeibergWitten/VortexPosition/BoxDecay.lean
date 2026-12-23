/-
The curvature of a solution away from its zeros in coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTrace

/-!
# Solutions away from their zeros

On a ball without zeros a solution of the Seiberg-Witten equations with a large perturbation `r` is
exponentially close to the vacuum, in lengths `1 / √r`. So its curvature is bounded there.

## Main results

* `SeibergWitten.VortexPosition.exists_one_sub_norm_sq_alphaPath_le_of_closedBall`: the length of
  the spinor.
* `SeibergWitten.VortexPosition.exists_abs_connectionCurvature_le`: the curvature.
-/

open Complex EmbeddedContact Filter Manifold Metric Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

/-- The vector of a spinor is near `v` if the part `α` has length one and `β` is small. -/
theorem norm_spinorVector_sub_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) :
    ‖imQ (spinorVector n φ) - imQ v‖ ≤ |‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2 - 1| +
      2 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) := by
  have h1 := (norm_sq_eq_add_commutator hv (imQ (spinorVector n φ))).1
  have h2 := norm_commutator_spinorVector_le hv hn φ
  rw [norm_sub_rev] at h2
  have h3 : ⟪imQ (spinorVector n φ), imQ v⟫ = ‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2 := by
    rw [inner_imQ, sum_spinorVector_mul]
  rw [h3, imQ_re, Quaternion.coe_zero, sub_zero] at h1
  set c := ‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2
  have h4 : ‖imQ (spinorVector n φ) - c • imQ v‖ ≤
      2 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [h1]
    nlinarith [norm_nonneg (imQ v * imQ (spinorVector n φ) - imQ (spinorVector n φ) * imQ v)]
  have h5 : ‖(c - 1) • imQ v‖ = |c - 1| := by rw [norm_smul, norm_imQ hv, mul_one, Real.norm_eq_abs]
  have h6 := norm_add_le ((c - 1) • imQ v) (imQ (spinorVector n φ) - c • imQ v)
  rw [h5, sub_smul, one_smul, add_comm, sub_add_sub_cancel] at h6
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {Φ : ℂ × ℂ → ℝ × Y}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]} {U V : Set (ℂ × ℂ)}
  (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) (hV : IsOpen V)
  (hΦ : IsBox (leftMul he v) V Φ J)

include hdir hn hv hv1 hb hUc hUV hV hΦ

/-- **Exponential decay** in coordinates. -/
theorem exists_one_sub_norm_sq_alphaPath_le_of_closedBall : ∃ K, 1 ≤ K ∧ ∀ r, K ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ p s, 0 ≤ s → closedBall p s ⊆ U →
    (∀ q ∈ closedBall p s, 1 / 2 ≤ ‖alphaPath he u v z (Φ q).1 (Φ q).2‖ ^ 2) →
    1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 ≤ K * (Real.exp (-(√r * s / K)) + 1 / r) := by
  obtain ⟨c, hc, h1⟩ := exists_barrier he hΦ hV hUc hUV
  obtain ⟨κ, hκ, h2⟩ := exists_one_sub_norm_sq_alphaPath_le hdir hn hv hv1 hb
  obtain ⟨R, hR⟩ := hUc.isBounded.exists_norm_le
  set D := 1 + 2 * |R|
  have hR0 := abs_nonneg R
  have hD : 1 ≤ D := by linarith
  have hDc : 0 < 5 * D / c := by positivity
  refine ⟨3 + κ + D + 5 * D / c, by linarith, fun r hr z B hz hB p s hs hp hα => ?_⟩
  set K := 3 + κ + D + 5 * D / c
  have hK : 0 < K := by positivity
  have hr0 : 0 < r := by linarith
  have hs0 : s ≤ D := by
    have h3 : p + (((s : ℝ) : ℂ), 0) ∈ closedBall p s := by
      simp [Prod.norm_def, abs_of_nonneg hs, hs]
    have h4 := hR _ (subset_closure (hp h3))
    have h5 := hR _ (subset_closure (hp (mem_closedBall_self hs)))
    have h6 := norm_sub_le (p + (((s : ℝ) : ℂ), 0)) p
    have h7 : ‖((((s : ℝ) : ℂ), 0) : ℂ × ℂ)‖ = s := by simp [Prod.norm_def, abs_of_nonneg hs, hs]
    rw [add_sub_cancel_left, h7] at h6
    linarith [le_abs_self R]
  rcases lt_or_ge (√r * s) D with h3 | h3
  · have h4 : Real.exp (-1) ≤ Real.exp (-(√r * s / K)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, div_le_one hK]
      simp only [K]
      linarith
    have h5 : 1 ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have h6 : 3 * Real.exp (-1) ≤ K * (Real.exp (-(√r * s / K)) + 1 / r) := by
      have h7 : 0 ≤ 1 / r := by positivity
      gcongr
      · simp only [K]
        linarith
      · linarith
    linarith [sq_nonneg ‖alphaPath he u v z (Φ p).1 (Φ p).2‖]
  · have hs1 : 0 < s := pos_of_mul_pos_right (by linarith) (Real.sqrt_nonneg r)
    have h4 : s / D ≤ s := div_le_self hs hD
    obtain ⟨h, k1, k2, k3, k4, k5⟩ := h1 p (s / D) (by positivity)
      ((div_le_one (by linarith)).2 hs0) ((closedBall_subset_closedBall h4).trans hp)
    have h5 := h2 r (by simp only [K] at hr; linarith) z B hz hB h k1 k2
      (fun t y => le_trans (neg_le_neg ?_) (k3 t y)) (fun t y ht => ?_) (Φ p).1 (Φ p).2
    · rw [k4] at h5
      have h6 : √r * s / K ≤ √r * (c * (s / D)) / 5 := by
        rw [div_le_iff₀ hK]
        have h7 : √r * (c * (s / D)) / 5 * (5 * D / c) = √r * s := by field_simp
        rw [← h7]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [K]
        linarith
      have h7 : κ ≤ K := by
        simp only [K]
        linarith
      rw [mul_add, mul_one_div]
      exact h5.trans (add_le_add (mul_le_mul h7 (Real.exp_le_exp.2 (neg_le_neg h6))
        (Real.exp_pos _).le hK.le) (by gcongr))
    · rwa [one_div_div, div_le_iff₀ hs1]
    · by_contra! h6
      obtain ⟨x, hx, hxe⟩ := k5 t y h6
      have h7 := hα x (closedBall_subset_closedBall h4 hx)
      rw [hxe] at h7
      linarith

omit hv in
/-- **The curvature of a solution** is at most a multiple of `r (1 - |α|²) + 1`. -/
theorem exists_abs_connectionCurvature_le (hq : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1)
    {κ : ℝ} (hκ : 0 < κ) : ∃ K, 0 ≤ K ∧ ∀ r, 1 ≤ r → ∀ z, IsPath he u v b r z → ∀ p ∈ U, ∀ m,
      m = 1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + κ / r →
      ‖(z (Φ p).1).2 (Φ p).2‖ ^ 2 ≤ 2 → r * ‖betaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 ≤ κ * m →
      ‖imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)‖ ≤ κ * (r * m + 1) → ∀ x y,
        |connectionCurvature (lineConnection he u (fun t => (z t).1) Φ q) p x y| ≤
          K * (r * m + 1) * ‖x‖ * ‖y‖ := by
  obtain ⟨E, hE, h1⟩ :=
    exists_abs_connectionCurvature_sub_le hdir hn hUc hUV hV hΦ.contMDiffOn hq hq1
  obtain ⟨c, hc⟩ := hUc.exists_bound_of_continuousOn
    ((contDiffOn_boxQuaternion hV hΦ).continuousOn.mono hUV)
  obtain ⟨β, hβ⟩ := isCompact_univ.exists_bound_of_continuousOn
    (imQCLM.continuous.comp hb.continuous).continuousOn
  refine ⟨E + (3 + 4 * κ + |β|) * c ^ 2 / 4, by positivity,
    fun r hr z hz p hp m hm hφ hβm hD x y => ?_⟩
  have hp' := subset_closure hp
  have hr0 : 0 < r := by linarith
  have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_right (le_trans (by positivity) hβm) hκ
  refine (abs_form_le (h1 (fun t => (z t).1) hz.smooth.1 p hp')
    ((boxQuaternion he Φ p).le_of_opNorm_le (hc p hp')) x y).trans ?_
  set D := imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)
  set P := imQ fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1 +
    MonopoleFloer.starCurvature he u (z (Φ p).1).1 (Φ p).2 k with hP
  have h2 : ‖P‖ ≤ (3 + κ) * (r * m) + 3 * κ + |β| := by
    have h3 := norm_spinorVector_sub_le (hv1 (Φ p).2) (hn (Φ p).2) ((z (Φ p).1).2 (Φ p).2)
    change _ ≤ |‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 -
      ‖betaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 - 1| + 2 * (‖alphaPath he u v z (Φ p).1 (Φ p).2‖ *
        ‖betaPath he u v z (Φ p).1 (Φ p).2‖) at h3
    rw [norm_sq_spinor_eq hn hv1] at hφ
    set A := ‖alphaPath he u v z (Φ p).1 (Φ p).2‖
    set B := ‖betaPath he u v z (Φ p).1 (Φ p).2‖
    have hA : 0 ≤ A := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have hA2 : A ≤ 2 := by nlinarith
    have h4 : r * |A ^ 2 - B ^ 2 - 1| ≤ r * m + κ + κ * (r * m) := by
      have h5 : |A ^ 2 - B ^ 2 - 1| ≤ m + κ / r + B ^ 2 := by
        have h6 : 0 ≤ κ / r := by positivity
        rw [hm] at hm0 ⊢
        exact abs_le.2 ⟨by linarith [sq_nonneg B], by linarith [sq_nonneg B]⟩
      have h6 := mul_le_mul_of_nonneg_left h5 hr0.le
      have h7 : r * (κ / r) = κ := mul_div_cancel₀ _ hr0.ne'
      have h8 : κ * m ≤ κ * (r * m) := by
        gcongr
        exact le_mul_of_one_le_left hm0 hr
      linarith
    have h5 : r * B ≤ (κ + r * m) / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h6 := mul_le_mul_of_nonneg_left hβm hr0.le
      nlinarith [sq_nonneg (κ - r * m)]
    have h6 : r * (2 * (A * B)) ≤ 2 * (κ + r * m) := by
      have h7 := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ r * B)
      linarith
    have h7 : ‖imQ (b (Φ p).2)‖ ≤ |β| := (hβ _ (mem_univ _)).trans (le_abs_self β)
    rw [hP, selfDual_eq hz]
    simp only [← imQCLM_apply] at h3 h7 ⊢
    rw [map_add, map_smul, map_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    have h8 := mul_le_mul_of_nonneg_left h3 hr0.le
    linarith
  gcongr
  have h3 : 0 ≤ r * m := by positivity
  have h4 : ‖P‖ + ‖D‖ ≤ (3 + 4 * κ + |β|) * (r * m + 1) := by
    have h5 : 0 ≤ (2 * κ + |β|) * (r * m) := by positivity
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg c)
  have h6 : 0 ≤ E * (r * m) := by positivity
  linarith

end SeibergWitten.VortexPosition
