/-
The positions of the zeros in neighbouring fibres.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SlowChange
import Canon.Lemmas.SeibergWitten.VortexPosition.ZeroMoment
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The zeros in neighbouring fibres

A section near `ℂ × {0}` with one sheet of zeros has zeros in each fibre, in a disc of radius
`C / √r` about their first moment. Between points of distance `B / √r` this moment changes by less
than `η / √r`, for any `η > 0`, if `r` is large: the zeros are flat at larger scales, and the moment
is nearly holomorphic.

## Main results

* `SeibergWitten.VortexPosition.IsNearAxis.exists_norm_sq_lt`: zeros in each fibre.
* `SeibergWitten.VortexPosition.exists_norm_zeroMoment_sub_le`: neighbouring fibres.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open StableMappingClass.Moduli (wirtingerBar)

noncomputable section

namespace SeibergWitten.VortexPosition

/-- There are zeros in each fibre. -/
theorem IsNearAxis.exists_norm_sq_lt {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K C r δ : ℝ}
    {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (h : IsNearAxis J K r δ w A) (hδ : δ < 1)
    (hτ : IsThickCurve J C (1 / √r) (ball 0 2) {p | ‖w p‖ ^ 2 < 3 / 4} (windingForm w A)) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 2) : ∃ z, (x, z) ∈ ball (0 : ℂ × ℂ) 2 ∧ ‖w (x, z)‖ ^ 2 < 3 / 4 := by
  have hT := hτ.isStripForm (fun p hp => h.norm_le p hp.2 hp.1) (hδ.trans_le one_le_two)
  by_contra! hx0
  have h1 := hT.integral_fibre_eq hx
  have h2 (z : ℂ) : (ball 0 2).indicator (windingForm w A) (x, z) = 0 :=
    hτ.indicator_eq_zero fun h => (hx0 z h.2).not_gt h.1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1) (f := fun z =>
    (ball 0 2).indicator (windingForm w A) (0, z) ![(0, 1), (0, I)]) fun z hz => by
      rw [hT.eq_zero (hδ.trans_le (by simpa using hz))]
      rfl] at h1
  have h3 : ∫ z in ball 0 1, (ball 0 2).indicator (windingForm w A) (0, z) ![(0, 1), (0, I)] = 1 :=
    (setIntegral_congr_fun measurableSet_ball fun z hz => by
      simp only [indicator_of_mem (show ((0 : ℂ), z) ∈ ball 0 2 from mem_ball_zero_iff.2
        (max_lt (by simp) ((mem_ball_zero_iff.1 hz).trans one_lt_two)))]).trans h.integral_eq
  simp [h2, h3] at h1

/-- The sum of the bounds in the theorem below. -/
private theorem slow_bound {C₃ C₁ b η T q δ v : ℝ} (hC₃ : 0 ≤ C₃) (hC₁ : 0 < C₁) (hb : 0 < b)
    (hη : 0 < η) (hT : 0 < T) (hq : 0 < q) (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hvb : v ≤ b / q)
    (h1 : 4 * (C₃ + 1) * b * C₁ ≤ T * η) (h2 : 4 * (C₃ + 1) * T * C₁ * δ ≤ η) :
    C₃ * ((η / (4 * (C₃ + 1) * b) * (T / q) + C₁ / q) * (v / (T / q)) + T / q * (C₁ * δ)) ≤
      η / q := by
  have h3 : v / (T / q) ≤ b / T := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hq).1 hvb) hT.le
  have h4 : C₃ * ((η / (4 * (C₃ + 1) * b) * (T / q) + C₁ / q) * (v / (T / q)) +
      T / q * (C₁ * δ)) ≤ (C₃ + 1) * ((η / (4 * (C₃ + 1) * b) * (T / q) + C₁ / q) * (b / T) +
        T / q * (C₁ * δ)) := by
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  refine h4.trans ?_
  have h5 : (C₃ + 1) * ((η / (4 * (C₃ + 1) * b) * (T / q) + C₁ / q) * (b / T) +
      T / q * (C₁ * δ)) = (η / 4 + 4 * (C₃ + 1) * b * C₁ / T / 4 +
        4 * (C₃ + 1) * T * C₁ * δ / 4) / q := by
    field_simp
  rw [h5]
  refine div_le_div_of_nonneg_right ?_ hq.le
  have h6 : 4 * (C₃ + 1) * b * C₁ / T ≤ η := (div_le_iff₀' hT).2 h1
  linarith

/-- **The zeros hardly move** between points whose distance is of the size `1 / √r`. -/
theorem exists_norm_zeroMoment_sub_le (K B : ℝ) {s η : ℝ} (hs : s < 1) (hη : 0 < η) : ∃ C, 0 < C ∧
    ∀ J r δ w A, C ≤ r → C * δ ≤ 1 → 1 ≤ K * δ * √r → IsAlongAxis J K → IsNearAxis J K r δ w A →
      ∀ x y, ‖x‖ ≤ s → ‖y - x‖ ≤ B / √r → ‖zeroMoment w A y - zeroMoment w A x‖ ≤ η / √r := by
  obtain ⟨C₁, hC₁, hmom⟩ := exists_norm_zeroMoment_le K
  obtain ⟨C₂, hC₂, hKC₂, hthick⟩ := exists_isThickCurve K
  obtain ⟨C₃, hC₃, hslow⟩ := exists_norm_sub_centre_le
  set b := |B| + 1 with hb
  have hb0 : 0 < b := by positivity
  set η₁ := η / (4 * (C₃ + 1) * b) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  obtain ⟨δ₁, L, hδ₁, hL, hflat⟩ := exists_flat C₂ hη₁0
  set T := L + 2 * b + 4 * (C₃ + 1) * b * C₁ / η with hT
  have hT1 : 0 ≤ 4 * (C₃ + 1) * b * C₁ / η := by positivity
  have hT0 : 0 < T := by positivity
  have hs0 : 0 < 1 - s := sub_pos.2 hs
  set D := 4 * (C₃ + 1) * T * C₁ / η with hD
  have hD0 : 0 ≤ D := by positivity
  have hδ₂ : 0 < 1 / δ₁ := by positivity
  refine ⟨C₁ + C₂ + 1 / δ₁ + (1 / δ₁) ^ 2 + (T / (1 - s)) ^ 2 + D + 2, by positivity,
    fun J r δ w A hr hδ hKδ hJ hw x y hx hxy => ?_⟩
  have hT2 : 0 ≤ (T / (1 - s)) ^ 2 := sq_nonneg _
  have hδ₃ : 0 ≤ (1 / δ₁) ^ 2 := sq_nonneg _
  have hr0 : 0 < r := by linarith
  have hq : 0 < √r := Real.sqrt_pos.2 hr0
  have hK : 0 ≤ K := hw.isVortexSection.nonneg hr0 (mem_ball_self two_pos)
  have hδ0 : 0 < δ := by
    by_contra! h
    have h1 : K * δ * √r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hK h) hq.le
    exact hKδ.not_gt (h1.trans_lt zero_lt_one)
  have hle {a : ℝ} (ha : a ≤ C₁ + C₂ + 1 / δ₁ + (1 / δ₁) ^ 2 + (T / (1 - s)) ^ 2 + D + 2) :
      a * δ ≤ 1 := (mul_le_mul_of_nonneg_right ha hδ0.le).trans hδ
  have hδ1 : δ ≤ δ₁ := by
    have h1 := hle (a := 1 / δ₁) (by linarith)
    rwa [one_div_mul_eq_div, div_le_one hδ₁] at h1
  have hδ2 : δ < 1 := by linarith [hle (a := 2) (by linarith)]
  have hε : 1 / √r ≤ δ₁ := by
    rw [div_le_iff₀ hq, ← div_le_iff₀' hδ₁]
    exact Real.le_sqrt_of_sq_le (by linarith)
  -- the disc of radius `t` about `x`
  set t := T / √r with ht
  have ht0 : 0 < t := by positivity
  have hts : t ≤ 1 - s := by
    rw [ht, div_le_iff₀ hq, ← div_le_iff₀' hs0]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hball : ball x t ⊆ ball 0 1 := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hτ := hthick J r w A (by linarith) hJ hw.isVortexSection
  obtain ⟨c, hc⟩ := hflat J (1 / √r) _ _ (by positivity) hε (hJ.isNearlyStandard.of_le hKC₂)
    hJ.apply_eq hτ (hw.integral_le.trans hKC₂) hw.integral_eq
    (fun p hp => (hw.norm_le p hp.2 hp.1).trans hδ1) x (hx.trans hs.le) t (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hq.le)
  obtain ⟨hdiff, hzM⟩ := hmom J r δ w A (by linarith) (hle (by linarith)) hKδ hJ hw
  have hyx : ‖y - x‖ ≤ b / √r :=
    hxy.trans (div_le_div_of_nonneg_right (le_add_of_le_of_nonneg (le_abs_self B) zero_le_one)
        hq.le)
  have key := hslow (c := c) (M := η₁ * t + C₁ / √r) (m := C₁ * δ) ht0 (hdiff.mono hball)
    (fun x' hx' => ⟨?_, (hzM x' (hball hx')).2.1⟩) y (hyx.trans ?_)
  · refine key.trans (slow_bound hC₃ hC₁ hb0 hη hT0 hq hδ0.le (norm_nonneg _) hyx ?_ ?_)
    · rw [← div_le_iff₀ hη]
      linarith
    · have h6 := hle (a := D) (by linarith)
      rwa [hD, div_mul_eq_mul_div, div_le_one hη] at h6
  · obtain ⟨z, hz, hz'⟩ := hw.exists_norm_sq_lt hδ2 hτ
      (ball_subset_ball one_le_two (hball hx'))
    have h1 := hc (x', z) ⟨hz', hz⟩ (mem_ball_iff_norm.1 hx').le
      (mem_ball_zero_iff.1 (hball hx')).le
    have h2 := (hzM x' (hball hx')).2.2 z (mem_ball_zero_iff.2
      ((hw.norm_le _ hz hz').trans_lt hδ2)) hz'
    rw [norm_sub_rev] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (zeroMoment w A x') z c
    linarith
  · rw [ht, div_div, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) hq.le

end SeibergWitten.VortexPosition
