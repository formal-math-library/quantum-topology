/-
The model of a box near infinity.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelMap

/-!
# The end of the sum model

Outside a compact part of `ℝ × ℂ` the point of the sphere is next to `(1, 0)`: there the gain is
the inverse of the share of the north, the latitude is small and the angle is its arc tangent, so
the map of the model is the identity.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_isCompact_toBall_near_pole`: the compact part.
* `SeibergWitten.TorsionSide.BallCut.exists_modelMap_eq_self`: outside it the model is the
  identity.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- **Outside a compact part the sphere point is next to the pole `(1, 0)`.** -/
theorem exists_isCompact_toBall_near_pole : ∃ K : Set (ℝ × ℂ), IsCompact K ∧
    ∀ p, p ∉ K → 999 / 1000 ≤ (toBall p).1.re ∧ |(toBall p).1.im| ≤ 1 / 25 := by
  refine ⟨Icc (-50) 50 ×ˢ Metric.closedBall 0 √(levelHeight (13 - 1 / 250)),
    isCompact_Icc.prod (isCompact_closedBall _ _), fun p hp => ?_⟩
  set u := p.1
  set q := levelOf (‖p.2‖ ^ 2)
  set a := (13 - q) / (4 * (1 + u ^ 2))
  have hq : q < 13 := levelOf_lt _
  have hq5 : 5 ≤ q := five_le_levelOf (sq_nonneg _)
  have hre : (toBall p).1.re = 1 - a := toBall_fst_re p
  have him : (toBall p).1.im = a * u := by
    simp only [toBall, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, a, u, q]
    ring
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hau : a * (4 * (1 + u ^ 2)) = 13 - q := div_mul_cancel₀ _ (by positivity)
  have hcase : 50 < |u| ∨ 13 - 1 / 250 < q := by
    by_contra! h
    refine hp ⟨abs_le.1 h.1, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_)⟩
    rw [← levelHeight_levelOf (‖p.2‖ ^ 2)]
    exact (strictMonoOn_levelHeight.le_iff_le hq (show (13 : ℝ) - 1 / 250 < 13 by norm_num)).2 h.2
  have ha' : a ≤ 1 / 1000 := by
    rcases hcase with h | h
    · have : 2500 ≤ u ^ 2 := by nlinarith [sq_abs u]
      nlinarith [mul_le_mul_of_nonneg_left this ha]
    · nlinarith [mul_nonneg ha (sq_nonneg u)]
  refine ⟨by rw [hre]; linarith, ?_⟩
  rw [him, abs_mul, abs_of_nonneg ha]
  rcases le_or_gt |u| 40 with hu | hu
  · calc a * |u| ≤ 1 / 1000 * 40 := mul_le_mul ha' hu (abs_nonneg u) (by norm_num)
      _ = 1 / 25 := by norm_num
  · refine le_of_mul_le_mul_right ?_ (show 0 < |u| by linarith)
    calc a * |u| * |u| = a * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      _ ≤ 1 / 25 * |u| := by rcases hcase with h | h <;> linarith

/-- **The model is the identity at infinity.** -/
theorem exists_modelMap_eq_self : ∃ K : Set (ℝ × ℂ), IsCompact K ∧ ∀ p, p ∉ K →
    p ∈ modelNorth ∧ |modelLatitude p| < 1 / 4 ∧ ∀ e R : ℝ, 1 ≤ R → modelMap e R p = p := by
  obtain ⟨K, hK, hfar⟩ := exists_isCompact_toBall_near_pole
  refine ⟨K, hK, fun p hp => ?_⟩
  obtain ⟨hc, hS⟩ := hfar p hp
  set c := (toBall p).1.re with hc'
  set S := (toBall p).1.im with hS'
  set η := (toBall p).2
  set ρ := poleDist (toBall p)
  have hc0 : 0 < c := by linarith
  have hsum : c ^ 2 + S ^ 2 + ‖η‖ ^ 2 = 1 := by
    have h := sq_norm_toBall p
    rw [← Complex.normSq_eq_norm_sq (toBall p).1, normSq_apply] at h
    linarith
  have hρ2 : ρ ^ 2 = ‖η‖ ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := by nlinarith [sq_nonneg S]
  have hρc : c ≤ ρ := by nlinarith [sq_nonneg ‖η‖]
  have hρ : 0 < ρ := by linarith
  have hnorth : p ∈ modelNorth := show 0 < ρ + c by linarith
  have hgain : axisGain (c / ρ) = ρ / c := by
    rw [axisGain_of_ge (by rw [le_div_iff₀ hρ]; linarith), one_div_div]
  have hlat : modelLatitude p = S / c := by
    show spread (axisGain (c / ρ)) (S / ρ) = S / c
    rw [hgain, spread_of_le (by rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; linarith)]
    field_simp
  have hlt : |S / c| < 1 / 4 := by
    rw [abs_div, abs_of_pos hc0, div_lt_iff₀ hc0]
    linarith
  refine ⟨hnorth, hlat ▸ hlt, fun e R hR => ?_⟩
  have hf : (gainMap (latLong (toBall p))).1 = S / c := (gainMap_latLong_fst hnorth).trans hlat
  have hW : (gainMap (latLong (toBall p))).2 = c⁻¹ • η := by
    show (axisGain (northShare (latLong (toBall p)).2) + 1) • (ρ + c)⁻¹ • η = _
    rw [northShare_latLong hnorth, hgain, smul_smul]
    congr 1
    field_simp
  set n := √(c ^ 2 + S ^ 2)
  have hn : 0 < n := Real.sqrt_pos.2 (by positivity)
  have hn2 : n ^ 2 = c ^ 2 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hs : √(1 + (S / c) ^ 2) = n / c := by
    rw [show 1 + (S / c) ^ 2 = (n / c) ^ 2 by rw [div_pow n, hn2]; field_simp,
      Real.sqrt_sq (by positivity)]
  have haim : (n / c)⁻¹ • c⁻¹ • η = n⁻¹ • η := by
    rw [smul_smul]
    congr 1
    field_simp
  have hsize : √(1 + ‖n⁻¹ • η‖ ^ 2) = n⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
      show 1 + (n⁻¹ * ‖η‖) ^ 2 = n⁻¹ ^ 2 by field_simp; linarith,
      Real.sqrt_sq (inv_nonneg.2 hn.le)]
  have hpoint : aimPoint (Real.arctan (S / c)) (n⁻¹ • η) = toBall p := by
    simp only [aimPoint, hsize, inv_inv]
    refine Prod.ext ?_ (by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul])
    refine Complex.ext ?_ ?_
    · rw [smul_re, exp_ofReal_mul_I_re, Real.cos_arctan, hs, ← hc', smul_eq_mul]
      field_simp
    · rw [smul_im, exp_ofReal_mul_I_im, Real.sin_arctan, hs, ← hS', smul_eq_mul]
      field_simp
  rw [modelMap, hf, hW, turnAngle_of_le (by linarith) (by linarith), modelRatio, if_pos hlt, hs,
    haim, hpoint, ofBall_toBall]

end SeibergWitten.TorsionSide.BallCut

end
