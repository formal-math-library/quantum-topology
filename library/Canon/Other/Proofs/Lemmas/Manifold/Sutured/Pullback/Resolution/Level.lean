import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Profile

/-!
# The level of a resolution

The resolution of a level `g` and a sheet `φ` is `cutGauge φ * g - μ * im φ` with a small profile
`μ` of the height. Off the sheet in the piece its zeros are regular; below a small height they are
transversal to the levels of the height, and along them a vector raises both the height and the
height of every cut.

## Main definitions

* `Canon.Sutured.Piece.resolution`
* `Canon.Sutured.Piece.CrossingFrame.IsFine`

## Main results

* `Canon.Sutured.Piece.CrossingFrame.IsFine.regular`
* `Canon.Sutured.Piece.CrossingFrame.IsFine.exists_descent`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The resolution of a level and a sheet: the gauge times the level less the profiled height
times the imaginary part. -/
def resolution (P : Piece N) (φ : N → ℂ) (g : N → ℝ) (ε : ℝ) (y : N) : ℝ :=
  cutGauge φ y * g y - heightProfile ε (P.height y) * (φ y).im

variable [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {g : N → ℝ} {B η ε : ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
theorem contMDiff_resolution (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.resolution φ g ε) :=
  ((contMDiff_cutGauge hφ.contMDiff).mul hg).sub
    ((contDiff_heightProfile.contMDiff.comp P.isCompactSide.contMDiff).mul hφ.contMDiff_im)

/-- The differential of the resolution. -/
theorem mvfderiv_resolution (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (z : N)
    (v : TangentSpace (𝓡 3) z) :
    mvfderiv (𝓡 3) (P.resolution φ g ε) z v =
      mvfderiv (𝓡 3) (cutGauge φ) z v * g z + cutGauge φ z * mvfderiv (𝓡 3) g z v -
        (deriv (heightProfile ε) (P.height z) * mvfderiv (𝓡 3) P.height z v * (φ z).im +
          heightProfile ε (P.height z) * mvfderiv (𝓡 3) (fun y => (φ y).im) z v) := by
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q z := fun hq => (hq z).mdifferentiableAt (by simp)
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt z v
  have hμ := ((contDiff_heightProfile (ε := ε)).differentiable (by simp)
    (P.height z)).hasDerivAt.comp_of_eq (0 : ℝ) (hc _ (hd P.isCompactSide.contMDiff))
      (by simp [hc0])
  have h := ((hc _ (hd (contMDiff_cutGauge hφ.contMDiff))).mul (hc _ (hd hg))).sub
    (hμ.mul (hc _ (hd hφ.contMDiff_im)))
  refine ((hc _ (hd (contMDiff_resolution hφ hg))).unique h).trans ?_
  simp only [comp_apply, hc0]
  rfl

/-- The differential of the height of a cut. -/
theorem mvfderiv_cutHeight (hφ : P.IsSheet φ) (δ : ℝ) (z : N) (v : TangentSpace (𝓡 3) z) :
    mvfderiv (𝓡 3) (P.cutHeight φ δ) z v =
      mvfderiv (𝓡 3) (cutGauge φ) z v * P.height z +
        cutGauge φ z * mvfderiv (𝓡 3) P.height z v := by
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q z := fun hq => (hq z).mdifferentiableAt (by simp)
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt z v
  have hH := P.isCompactSide.contMDiff
  have hD := contMDiff_cutGauge hφ.contMDiff
  have h := ((hc _ (hd hD)).mul (hc _ (hd hH))).sub_const δ
  refine ((hc _ (hd ((hD.mul hH).sub contMDiff_const))).unique h).trans ?_
  simp only [comp_apply, hc0]
  rfl

/-- Inside the piece near one the gauge moves with the imaginary part. -/
theorem mvfderiv_cutGauge_eq (hφ : P.IsSheet φ) {z : N} (hz : 0 < P.height z)
    (hre : 0 < (φ z).re) (hu : |(φ z).im| ≤ 1 / 2) (v : TangentSpace (𝓡 3) z) :
    mvfderiv (𝓡 3) (cutGauge φ) z v = 2 * (φ z).im / √(1 - (φ z).im ^ 2) *
      mvfderiv (𝓡 3) (fun y => (φ y).im) z v := by
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q z := fun hq => (hq z).mdifferentiableAt (by simp)
  obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt z v
  have hev : ∀ᶠ y in 𝓝 z, cutGauge φ y = gaugeOfIm (φ y).im := by
    filter_upwards [P.continuous_height.continuousAt.eventually_const_lt hz,
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually_const_lt hre]
      with y h1 h2 using normSq_sub_one_eq_gaugeOfIm (hφ.norm_eq_one y h1.le) h2.le
  have h := (hasDerivAt_gaugeOfIm hu).comp_of_eq (0 : ℝ) (hc _ (hd hφ.contMDiff_im))
    (by simp [hc0])
  refine ((hc _ (hd (contMDiff_cutGauge hφ.contMDiff))).congr_of_eventuallyEq ?_).unique h
  exact (hcc.tendsto.eventually (hc0.symm ▸ hev)).mono fun r hr => hr.symm

namespace CrossingFrame

variable (F : P.CrossingFrame φ g)

/-- Small enough numbers: a height, and for it a profile whose slopes lie below `B`. -/
structure IsFine (B η ε : ℝ) : Prop where
  eps_pos : 0 < ε
  eps_le : 4 * ε ≤ η
  height_le : η ≤ F.reach
  height_speed : 16 * F.speed * η < F.radius
  height_gauge :
    η * (F.speed * (1 + 2 * (2 * F.speed + B) / (F.reach / 2) ^ 2)) < (F.reach / 2) ^ 2
  eps_speed : 16 * ε * F.speed ≤ (F.reach / 2) ^ 3
  deriv_mem : ∀ t, deriv (heightProfile ε) t ∈ Icc 0 B

/-- Every small height and profile are fine. -/
theorem exists_isFine : ∃ B : ℝ, ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀, ∃ ε₀ > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, F.IsFine B η ε := by
  obtain ⟨B, hB⟩ := exists_deriv_heightProfile_mem
  have hB0 : 0 ≤ B := (hB one_pos 0).1.trans (hB one_pos 0).2
  have hr := F.reach_pos
  have hC : 0 < F.speed := one_pos.trans_le F.one_le_speed
  set K := F.speed * (1 + 2 * (2 * F.speed + B) / (F.reach / 2) ^ 2)
  have hK : 0 < K := by positivity
  refine ⟨B, min F.reach (min (F.radius / (32 * F.speed)) ((F.reach / 2) ^ 2 / (2 * K))),
    lt_min hr (lt_min (div_pos F.radius_pos (by positivity)) (by positivity)), fun η hη => ?_⟩
  obtain ⟨hη1, hη2, hη3⟩ := And.imp id le_min_iff.1 (le_min_iff.1 hη.2)
  rw [le_div_iff₀ (by positivity)] at hη2 hη3
  refine ⟨min (η / 4) ((F.reach / 2) ^ 3 / (16 * F.speed)),
    lt_min (by linarith [hη.1]) (by positivity), fun ε hε => ?_⟩
  obtain ⟨hε1, hε2⟩ := le_min_iff.1 hε.2
  rw [le_div_iff₀ (by positivity)] at hε2
  exact ⟨hε.1, by linarith, hη1, by nlinarith [F.radius_pos],
    by nlinarith [pow_pos (half_pos hr) 2], by linarith, fun t => hB hε.1 t⟩

variable {F}

namespace IsFine

variable (hF : F.IsFine B η ε)
include hF

theorem height_pos : 0 < η := by linarith [hF.eps_pos, hF.eps_le]

theorem height_le_radius : η ≤ F.radius := by
  linarith [hF.height_le, F.reach_le, F.reach_pos]

/-- A zero of the resolution far from one lies near the level. -/
theorem gauge_and_level_of_far (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.side)
    (hfar : 0 < (φ z).re → F.reach / 2 ≤ |(φ z).im|) (h0 : P.resolution φ g ε z = 0) :
    (F.reach / 2) ^ 2 ≤ cutGauge φ z ∧ |g z| ≤ 2 * ε / (F.reach / 2) ∧
      2 * ε / (F.reach / 2) ≤ F.reach := by
  have hε := hF.eps_pos
  have hw : 0 < F.reach / 2 := half_pos F.reach_pos
  have hw1 : F.reach / 2 ≤ 1 / 2 := by linarith [F.reach_le, F.radius_le, F.reach_pos]
  have hDu : |(φ z).im| ^ 2 ≤ cutGauge φ z := by
    rw [sq_abs]; exact sq_im_le_normSq_sub_one _
  have hD : (F.reach / 2) ^ 2 ≤ cutGauge φ z := by
    rcases lt_or_ge 0 (φ z).re with hre | hre
    · exact (pow_le_pow_left₀ hw.le (hfar hre) 2).trans hDu
    · rw [cutGauge, normSq_sub_one_eq (hφ.norm_eq_one z hz)]
      nlinarith
  have hDpos : 0 < cutGauge φ z := (pow_pos hw 2).trans_le hD
  refine ⟨hD, ?_, ?_⟩
  · have hμ : |heightProfile ε (P.height z)| ≤ 2 * ε := abs_le.2
      ⟨by linarith [min_le_heightProfile (t := P.height z) hε,
        le_min (show (0 : ℝ) ≤ P.height z from hz) hε.le], heightProfile_le hε⟩
    have he : cutGauge φ z * |g z| = |heightProfile ε (P.height z)| * |(φ z).im| := by
      rw [← abs_mul, ← abs_of_pos hDpos, ← abs_mul]
      exact congrArg abs (sub_eq_zero.1 h0)
    have hu : |(φ z).im| * (F.reach / 2) ≤ cutGauge φ z := by
      rcases le_or_gt |(φ z).im| (F.reach / 2) with h | h
      · exact le_trans (by nlinarith [abs_nonneg (φ z).im]) hD
      · exact le_trans (by nlinarith [abs_nonneg (φ z).im]) hDu
    rw [le_div_iff₀ hw]
    refine le_of_mul_le_mul_left ?_ hDpos
    calc cutGauge φ z * (|g z| * (F.reach / 2))
        = |heightProfile ε (P.height z)| * (|(φ z).im| * (F.reach / 2)) := by
          rw [← mul_assoc, he, mul_assoc]
      _ ≤ 2 * ε * cutGauge φ z :=
          mul_le_mul hμ hu (by positivity) (by linarith)
      _ = cutGauge φ z * (2 * ε) := mul_comm _ _
  · rw [div_le_iff₀ hw]
    nlinarith [hF.eps_speed, F.one_le_speed, pow_pos hw 2,
      mul_le_mul_of_nonneg_left hw1 (pow_pos hw 2).le]

/-- The profile is flat where the height is not small. -/
theorem deriv_heightProfile_eq_zero {t : ℝ} (ht : F.radius < t) :
    deriv (heightProfile ε) t = 0 := by
  have hε := hF.eps_pos
  have h2 : 2 * ε < t := by linarith [hF.eps_le, hF.height_le_radius]
  have he : heightProfile ε =ᶠ[𝓝 t] fun _ => 2 * ε :=
    (eventually_gt_nhds h2).mono fun x hx => heightProfile_of_ge hε hx.le
  rw [he.deriv_eq, deriv_const]

/-- Far from one the resolution rises along the field across the level. -/
theorem deriv_levelField (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {z : N}
    (hz : z ∈ P.side) (hfar : 0 < (φ z).re → F.reach / 2 ≤ |(φ z).im|)
    (h0 : P.resolution φ g ε z = 0) :
    cutGauge φ z / 2 ≤ mvfderiv (𝓡 3) (P.resolution φ g ε) z (F.levelField z) := by
  have hε := hF.eps_pos
  obtain ⟨hD, hgz, hle⟩ := hF.gauge_and_level_of_far hφ hz hfar h0
  obtain ⟨hdg, -, hdH⟩ := F.level_deriv z hz (by linarith [F.reach_pos])
  rw [show mvfderiv (𝓡 3) (P.resolution φ g ε) z (F.levelField z) = _ from
    mvfderiv_resolution hφ hg z _, hdg, mul_one]
  have hμ' : deriv (heightProfile ε) (P.height z) *
      mvfderiv (𝓡 3) P.height z (F.levelField z) = 0 := by
    rcases le_or_gt (P.height z) F.radius with h | h
    · rw [hdH h, mul_zero]
    · rw [hF.deriv_heightProfile_eq_zero h, zero_mul]
  rw [hμ', zero_mul, zero_add]
  have hC := F.one_le_speed
  have hw : 0 < F.reach / 2 := half_pos F.reach_pos
  have h1 := (abs_mul _ _).trans_le (mul_le_mul (F.abs_gauge_le z hz).1 hgz (abs_nonneg _)
    (by linarith))
  have h2 := (abs_mul _ _).trans_le (mul_le_mul (abs_le.2
    ⟨by linarith [min_le_heightProfile (t := P.height z) hε,
      le_min (show (0 : ℝ) ≤ P.height z from hz) hε.le], heightProfile_le hε⟩)
    (F.abs_im_le z hz).1 (abs_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * ε))
  have h3 : F.speed * (2 * ε / (F.reach / 2)) + 2 * ε * F.speed ≤ (F.reach / 2) ^ 2 / 2 := by
    have e : F.speed * (2 * ε / (F.reach / 2)) * (F.reach / 2) = 2 * ε * F.speed := by
      rw [mul_assoc, div_mul_cancel₀ _ hw.ne', mul_comm]
    refine le_of_mul_le_mul_right ?_ hw
    nlinarith [hF.eps_speed, e, mul_pos hε (one_pos.trans_le hC),
      show F.reach / 2 ≤ 1 by linarith [F.reach_le, F.radius_le, F.reach_pos]]
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]

/-- Near one the resolution rises along the field across the sheet, and the factor is large. -/
theorem deriv_sheetField (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {z : N}
    (hH : 0 < P.height z) (hre : 0 < (φ z).re) (hu : |(φ z).im| ≤ 2 * F.reach)
    (hne : (φ z).im ≠ 0) (h0 : P.resolution φ g ε z = 0) :
    g z = heightProfile ε (P.height z) * gaugeRatio (φ z).im ∧
      (F.radius < |g z| → |(φ z).im| ≤ heightProfile ε (P.height z) / F.radius) ∧
      ∃ m, mvfderiv (𝓡 3) (P.resolution φ g ε) z (F.sheetField z) = cutGauge φ z * m ∧
        heightProfile ε (P.height z) / (4 * (φ z).im ^ 2) ≤ m := by
  have hε := hF.eps_pos
  have hz : z ∈ P.side := hH.le
  have hτ := F.radius_pos
  have hu2 : |(φ z).im| ≤ 1 / 2 := by linarith [F.reach_le, F.radius_le, F.reach_pos]
  have hD : cutGauge φ z = gaugeOfIm (φ z).im :=
    normSq_sub_one_eq_gaugeOfIm (hφ.norm_eq_one z hz) hre.le
  have hDpos : 0 < cutGauge φ z :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (φ z).im ^ 2) (sq_im_le_normSq_sub_one _)
  set μ := heightProfile ε (P.height z) with hμdef
  set s := (φ z).im with hs
  have hμ : 0 < μ := heightProfile_pos hε hH
  have hκ := gaugeRatio_mul_gaugeOfIm hne hu2
  have hgz : g z = μ * gaugeRatio s := by
    refine mul_left_cancel₀ hDpos.ne' ((sub_eq_zero.1 h0).trans ?_)
    show μ * s = _
    rw [hD]
    linear_combination -μ * hκ
  have hsmall : F.radius < |g z| → |s| ≤ μ / F.radius := fun hbig => by
    rw [le_div_iff₀ hτ]
    have ha : 0 < |s| := abs_pos.2 hne
    have h := mul_le_mul_of_nonneg_left (gaugeRatio_bounds hne hu2).2.1 hμ.le
    rw [← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ, ← hgz] at h
    rw [mul_one_div, le_div_iff₀ ha] at h
    nlinarith
  obtain ⟨d, hd, hdle⟩ := exists_hasDerivAt_gaugeRatio hne hu2
  -- the product rule for the ratio times the gauge
  have hprod : d * gaugeOfIm s + gaugeRatio s * (2 * s / √(1 - s ^ 2)) = 1 := by
    refine (hd.mul (hasDerivAt_gaugeOfIm hu2)).unique
      ((hasDerivAt_id' s).congr_of_eventuallyEq ?_)
    have h1 : ∀ᶠ t in 𝓝 s, |t| < 1 / 2 := continuous_abs.continuousAt.eventually_lt_const
      (by linarith [F.reach_le, F.radius_le, F.reach_pos])
    filter_upwards [h1, eventually_ne_nhds hne] with t ht ht0
      using gaugeRatio_mul_gaugeOfIm ht0 ht.le
  obtain ⟨hdu, hdg, hdH⟩ := F.sheet_deriv z hz hre.le (by linarith [F.reach_pos])
  refine ⟨hgz, hsmall, mvfderiv (𝓡 3) g z (F.sheetField z) - μ * d, ?_, ?_⟩
  · have hμ' : deriv (heightProfile ε) (P.height z) *
        mvfderiv (𝓡 3) P.height z (F.sheetField z) = 0 := by
      rcases le_or_gt (P.height z) F.radius with h | h
      · rw [hdH h, mul_zero]
      · rw [hF.deriv_heightProfile_eq_zero h, zero_mul]
    rw [show mvfderiv (𝓡 3) (P.resolution φ g ε) z (F.sheetField z) = _ from
        mvfderiv_resolution hφ hg z _,
      show mvfderiv (𝓡 3) (cutGauge φ) z (F.sheetField z) = _ from
        mvfderiv_cutGauge_eq hφ hH hre hu2 _, ← hμdef, ← hs, hdu, hμ', hgz, hD]
    linear_combination μ * hprod
  · have hs2 : 0 < s ^ 2 := by positivity
    have hhalf : μ / (2 * s ^ 2) ≤ -(μ * d) := by
      have := mul_le_mul_of_nonneg_left hdle hμ.le
      rw [mul_neg, mul_one_div] at this
      linarith
    have h4 : μ / (4 * s ^ 2) * 2 = μ / (2 * s ^ 2) := by field_simp; ring
    have h40 : 0 ≤ μ / (4 * s ^ 2) := by positivity
    rcases le_or_gt |g z| F.radius with hle | hbig
    · rw [hdg hle]
      linarith
    have hC : F.speed ≤ μ / (4 * s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := hsmall hbig
      rw [le_div_iff₀ hτ] at h1
      have h3 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, sq_abs] at h3
      have hμ2 : μ ≤ 2 * ε := heightProfile_le hε
      have h5 : 8 * ε * F.speed ≤ F.radius ^ 2 := by
        have hw : F.reach / 2 ≤ F.radius := by linarith [F.reach_le, F.reach_pos]
        nlinarith [hF.eps_speed, pow_le_pow_left₀ (half_pos F.reach_pos).le hw 2,
          F.radius_le, F.reach_pos, F.reach_le, mul_pos hε (one_pos.trans_le F.one_le_speed)]
      refine le_of_mul_le_mul_right ?_ (pow_pos hτ 2)
      calc F.speed * (4 * s ^ 2) * F.radius ^ 2 = 4 * F.speed * (s ^ 2 * F.radius ^ 2) := by ring
        _ ≤ 4 * F.speed * μ ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by linarith [F.one_le_speed])
        _ = μ * (4 * F.speed * μ) := by ring
        _ ≤ μ * F.radius ^ 2 := mul_le_mul_of_nonneg_left
            (le_trans (by nlinarith [F.one_le_speed]) h5) hμ.le
    linarith [(abs_le.1 (F.abs_level_le z hz).1).1]

omit hF [IsManifold (𝓡 3) ∞ N] in
theorem im_ne_zero_of_gauge_pos (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.side)
    (hD : 0 < cutGauge φ z) (hre : 0 ≤ (φ z).re) : (φ z).im ≠ 0 := fun h => hD.ne' (by
  rw [cutGauge, hφ.eq_one_of_im_eq_zero hz h hre, sub_self, map_zero])

omit hF [IsManifold (𝓡 3) ∞ N] in
theorem re_pos_of_im_le (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.side) (hre : 0 ≤ (φ z).re)
    (hu : |(φ z).im| ≤ 1 / 2) : 0 < (φ z).re := hre.lt_of_ne fun h => by
  have e : (φ z).re * (φ z).re + (φ z).im * (φ z).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one z hz, one_pow]
  rw [← h] at e
  nlinarith [abs_le.1 hu]

/-- Above the height the zeros of the resolution stay away from the sheet. -/
theorem exists_pos_le_gauge (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    ∃ b > (0 : ℝ), ∀ z ∈ P.side, η ≤ P.height z → 0 < cutGauge φ z →
      P.resolution φ g ε z = 0 → b ≤ cutGauge φ z := by
  have hε := hF.eps_pos
  obtain ⟨A, hA⟩ := P.isCompact_side.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨min ((F.reach / 2) ^ 2) ((ε / max A 1) ^ 2),
    lt_min (pow_pos (half_pos F.reach_pos) 2) (by positivity), fun z hz hη hD h0 => ?_⟩
  by_cases hnear : 0 ≤ (φ z).re ∧ |(φ z).im| ≤ F.reach / 2
  · refine (min_le_right _ _).trans (le_trans ?_ (sq_im_le_normSq_sub_one _))
    have hu2 : |(φ z).im| ≤ 2 * F.reach := by linarith [hnear.2, F.reach_pos]
    have hu4 : |(φ z).im| ≤ 1 / 2 := by linarith [F.reach_le, F.radius_le, F.reach_pos]
    have hne := im_ne_zero_of_gauge_pos hφ hz hD hnear.1
    have hgz := (hF.deriv_sheetField hφ hg (hF.height_pos.trans_le hη)
      (re_pos_of_im_le hφ hz hnear.1 hu4) hu2 hne h0).1
    rw [heightProfile_of_ge hε (by linarith [hF.eps_le])] at hgz
    rw [← sq_abs (φ z).im]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ (by positivity)]
    have h1 := (gaugeRatio_bounds hne hu4).1
    rw [div_le_iff₀ (by have := abs_pos.2 hne; positivity)] at h1
    have h2 : |g z| ≤ max A 1 := (hA z hz).trans (le_max_left _ _)
    rw [hgz, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)] at h2
    nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (φ z).im), abs_nonneg (φ z).im]
  · refine (min_le_left _ _).trans (hF.gauge_and_level_of_far hφ hz (fun h => ?_) h0).1
    exact (lt_of_not_ge fun h' => hnear ⟨h.le, h'⟩).le

/-- Off the sheet in the piece the zeros of the resolution are regular. -/
theorem regular (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {z : N}
    (hH : 0 < P.height z) (hD : 0 < cutGauge φ z) (h0 : P.resolution φ g ε z = 0) :
    ∃ v, 0 < mvfderiv (𝓡 3) (P.resolution φ g ε) z v ∧
      (P.height z ≤ η → mvfderiv (𝓡 3) P.height z v = 0) := by
  have hz : z ∈ P.side := hH.le
  by_cases hnear : 0 ≤ (φ z).re ∧ |(φ z).im| ≤ F.reach / 2
  · have hu2 : |(φ z).im| ≤ 2 * F.reach := by linarith [hnear.2, F.reach_pos]
    have hre := re_pos_of_im_le hφ hz hnear.1
      (by linarith [F.reach_le, F.radius_le, F.reach_pos])
    have hne := im_ne_zero_of_gauge_pos hφ hz hD hre.le
    obtain ⟨-, -, m, hm, hmle⟩ := hF.deriv_sheetField hφ hg hH hre hu2 hne h0
    refine ⟨F.sheetField z, ?_, fun h =>
      (F.sheet_deriv z hz hre.le (by linarith [F.reach_pos])).2.2 (h.trans hF.height_le_radius)⟩
    rw [hm]
    exact mul_pos hD (lt_of_lt_of_le
      (div_pos (heightProfile_pos hF.eps_pos hH) (by positivity)) hmle)
  · have hfar : 0 < (φ z).re → F.reach / 2 ≤ |(φ z).im| := fun h =>
      (lt_of_not_ge fun h' => hnear ⟨h.le, h'⟩).le
    obtain ⟨-, hgz, hle⟩ := hF.gauge_and_level_of_far hφ hz hfar h0
    refine ⟨F.levelField z, lt_of_lt_of_le (half_pos hD) (hF.deriv_levelField hφ hg hz hfar h0),
      fun h => (F.level_deriv z hz (by linarith [F.reach_pos])).2.2
        (h.trans hF.height_le_radius)⟩

/-- Below the height a vector along the zeros raises the height and every cut height, and the
resolution and the height are independent. -/
theorem exists_descent (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {z : N}
    (hH : 0 < P.height z) (hD : 0 < cutGauge φ z) (h0 : P.resolution φ g ε z = 0)
    (hle : P.height z ≤ η) (δ : ℝ) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.resolution φ g ε y, P.height y)) z) ∧
      ∃ v, mvfderiv (𝓡 3) (P.resolution φ g ε) z v = 0 ∧ mvfderiv (𝓡 3) P.height z v = 1 ∧
        0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) z v := by
  have hε := hF.eps_pos
  have hz : z ∈ P.side := hH.le
  have hηr := hF.height_le
  have hτ := F.radius_pos
  obtain ⟨hZH, hZu, hZg⟩ := F.height_deriv z hz (by linarith [F.reach_pos])
  obtain ⟨w, hw, hwH⟩ := hF.regular hφ hg hH hD h0
  specialize hwH hle
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (P.resolution φ g ε) z
  set M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) P.height z
  let w' : EuclideanSpace ℝ (Fin 3) := w
  have hres := contMDiff_resolution (ε := ε) hφ hg
  have hlin : ∀ (q : N → ℝ) (a b : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      mvfderiv (𝓡 3) q z (a + c • b) = mvfderiv (𝓡 3) q z a + c * mvfderiv (𝓡 3) q z b :=
    fun q a b c => by
      let Q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) q z
      show Q (a + c • b) = Q a + c * Q b
      rw [map_add, map_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine (surjective_mfderiv_pair_iff ((hres z).mdifferentiableAt (by simp))
      ((P.isCompactSide.contMDiff z).mdifferentiableAt (by simp))).2 fun a b =>
      ⟨b • F.heightField z + ((a - b * L (F.heightField z)) / L w') • w', ?_, ?_⟩
    · show L _ = a
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        div_mul_cancel₀ _ (show L w' ≠ 0 from hw.ne')]
      ring
    · show M _ = b
      rw [map_add, map_smul, map_smul, show M (F.heightField z) = 1 from hZH,
        show M w' = 0 from hwH, smul_eq_mul, smul_eq_mul]
      ring
  by_cases hnear : 0 ≤ (φ z).re ∧ |(φ z).im| ≤ F.reach / 2
  · have hu2 : |(φ z).im| ≤ 2 * F.reach := by linarith [hnear.2, F.reach_pos]
    have hu4 : |(φ z).im| ≤ 1 / 2 := by linarith [F.reach_le, F.radius_le, F.reach_pos]
    have hre := re_pos_of_im_le hφ hz hnear.1 hu4
    have hne := im_ne_zero_of_gauge_pos hφ hz hD hre.le
    obtain ⟨hgz, hsmall, m, hm, hmle⟩ := hF.deriv_sheetField hφ hg hH hre hu2 hne h0
    obtain ⟨hYu, hYg, hYH⟩ := F.sheet_deriv z hz hre.le (by linarith [F.reach_pos])
    specialize hYH (hle.trans hF.height_le_radius)
    specialize hZu (by linarith [F.reach_le, F.reach_pos]) hre.le
    set s := (φ z).im
    set μ := heightProfile ε (P.height z)
    have hμ : 0 < μ := heightProfile_pos hε hH
    have hs2 : 0 < s ^ 2 := by positivity
    have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hmle
    have hLZ : L (F.heightField z) = cutGauge φ z *
        (mvfderiv (𝓡 3) g z (F.heightField z) -
          deriv (heightProfile ε) (P.height z) * gaugeRatio s) := by
      refine (mvfderiv_resolution hφ hg z _).trans ?_
      rw [show mvfderiv (𝓡 3) (cutGauge φ) z (F.heightField z) = _ from
        mvfderiv_cutGauge_eq hφ hH hre hu4 _, hZu, hZH]
      have hD' : cutGauge φ z = gaugeOfIm s :=
        normSq_sub_one_eq_gaugeOfIm (hφ.norm_eq_one z hz) hre.le
      have hκ := gaugeRatio_mul_gaugeOfIm hne hu4
      rw [hD']
      linear_combination deriv (heightProfile ε) (P.height z) * hκ
    set b := -L (F.heightField z) / L (F.sheetField z)
    refine ⟨F.heightField z + b • F.sheetField z, ?_, ?_, ?_⟩
    · show L _ = 0
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (show L (F.sheetField z) ≠ 0 by
        rw [show L (F.sheetField z) = _ from hm]; exact (mul_pos hD hm0).ne')]
      ring
    · show M _ = 1
      rw [map_add, map_smul, show M (F.heightField z) = 1 from hZH,
        show M (F.sheetField z) = 0 from hYH, smul_zero, add_zero]
    · have hb : b = (deriv (heightProfile ε) (P.height z) * gaugeRatio s -
          mvfderiv (𝓡 3) g z (F.heightField z)) / m := by
        show -L _ / L _ = _
        rw [hLZ, show L (F.sheetField z) = _ from hm]
        field_simp
        ring
      erw [mvfderiv_cutHeight hφ, mvfderiv_cutGauge_eq hφ hH hre hu4]
      have hdu : mvfderiv (𝓡 3) (fun y => (φ y).im) z (F.heightField z + b • F.sheetField z) =
          b := by
        rw [hlin, hZu, hYu, mul_one, zero_add]
      have hdH : mvfderiv (𝓡 3) P.height z (F.heightField z + b • F.sheetField z) = 1 := by
        rw [hlin, hZH, hYH, mul_zero, add_zero]
      rw [hdu, hdH, mul_one]
      set D' := 2 * s / √(1 - s ^ 2)
      have hsame : 0 ≤ D' * gaugeRatio s := by
        have e : D' * gaugeRatio s = 2 / √(1 - s ^ 2) * (s * gaugeRatio s) := by
          show 2 * s / _ * _ = _
          ring
        rw [e]
        refine mul_nonneg (by positivity) ?_
        rcases lt_or_gt_of_ne hne with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos h.le
            (not_lt.1 fun h' => h.not_gt ((gaugeRatio_bounds hne hu4).2.2.1 h'))
        · exact mul_nonneg h.le ((gaugeRatio_bounds hne hu4).2.2.2 h).le
      set e₁ := mvfderiv (𝓡 3) g z (F.heightField z)
      have hb' : -(|D'| * |e₁| / m) ≤ D' * b := by
        rw [hb, mul_div_assoc', ← neg_div]
        gcongr
        nlinarith [(hF.deriv_mem (P.height z)).1, le_abs_self (D' * e₁), abs_mul D' e₁]
      have hHb := mul_le_mul_of_nonneg_right hb' hH.le
      rcases le_or_gt |g z| F.radius with hgle | hbig
      · rw [show e₁ = 0 from hZg hgle] at hHb
        simp only [abs_zero, mul_zero, zero_div, neg_zero, zero_mul] at hHb
        linarith
      have hC := F.one_le_speed
      have hs1 := hsmall hbig
      rw [le_div_iff₀ hτ] at hs1
      have hmain : |D'| * |e₁| / m * P.height z < cutGauge φ z := by
        refine lt_of_lt_of_le ?_ (sq_im_le_normSq_sub_one _)
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm0]
        have h1 : μ ≤ 4 * s ^ 2 * m := by
          rw [div_le_iff₀ (by positivity)] at hmle
          linarith
        refine lt_of_mul_lt_mul_right ?_ hτ.le
        calc |D'| * |e₁| * P.height z * F.radius ≤ 4 * |s| * F.speed * η * F.radius := by
              refine mul_le_mul_of_nonneg_right ?_ hτ.le
              exact mul_le_mul (mul_le_mul (abs_deriv_gaugeOfIm_le hu4) (F.abs_level_le z hz).2
                (abs_nonneg _) (by positivity)) hle hH.le (by positivity)
          _ = |s| * F.radius * (4 * F.speed * η) := by ring
          _ ≤ μ * (4 * F.speed * η) := mul_le_mul_of_nonneg_right hs1
              (mul_nonneg (by linarith) hF.height_pos.le)
          _ ≤ 4 * s ^ 2 * m * (4 * F.speed * η) := mul_le_mul_of_nonneg_right h1
              (mul_nonneg (by linarith) hF.height_pos.le)
          _ = s ^ 2 * m * (16 * F.speed * η) := by ring
          _ < s ^ 2 * m * F.radius :=
              mul_lt_mul_of_pos_left hF.height_speed (mul_pos hs2 hm0)
      linarith
  · have hfar : 0 < (φ z).re → F.reach / 2 ≤ |(φ z).im| := fun h =>
      (lt_of_not_ge fun h' => hnear ⟨h.le, h'⟩).le
    obtain ⟨hDlow, hgz, hgle⟩ := hF.gauge_and_level_of_far hφ hz hfar h0
    obtain ⟨hXg, -, hXH⟩ := F.level_deriv z hz (by linarith [F.reach_pos])
    specialize hXH (hle.trans hF.height_le_radius)
    specialize hZg (by linarith [F.reach_le, F.reach_pos])
    have hLX := hF.deriv_levelField hφ hg hz hfar h0
    have hLX0 : 0 < L (F.levelField z) := lt_of_lt_of_le (half_pos hD) hLX
    have hC := F.one_le_speed
    set a := (F.reach / 2) ^ 2
    have ha : 0 < a := by have := F.reach_pos; positivity
    set E := 2 * F.speed + B
    have hLZ : |L (F.heightField z)| ≤ E := by
      rw [show L (F.heightField z) = _ from mvfderiv_resolution hφ hg z _, hZg, hZH, mul_zero,
        add_zero, mul_one]
      have h1 : |mvfderiv (𝓡 3) (cutGauge φ) z (F.heightField z) * g z| ≤ F.speed * 1 := by
        rw [abs_mul]
        exact mul_le_mul (F.abs_gauge_le z hz).2
          (by linarith [F.reach_le, F.radius_le]) (abs_nonneg _) (by linarith)
      have h2 : |deriv (heightProfile ε) (P.height z) * (φ z).im| ≤ B * 1 := by
        rw [abs_mul, abs_of_nonneg (hF.deriv_mem _).1]
        exact mul_le_mul (hF.deriv_mem _).2
          ((Complex.abs_im_le_norm _).trans (hφ.norm_eq_one z hz).le) (abs_nonneg _)
          ((hF.deriv_mem 0).1.trans (hF.deriv_mem 0).2)
      have h3 : |heightProfile ε (P.height z) *
          mvfderiv (𝓡 3) (fun y => (φ y).im) z (F.heightField z)| ≤ 1 * F.speed := by
        rw [abs_mul, abs_of_pos (heightProfile_pos hε hH)]
        exact mul_le_mul (by linarith [heightProfile_le (t := P.height z) hε, hF.eps_le,
          F.reach_le, F.radius_le, F.radius_pos]) (F.abs_im_le z hz).2 (abs_nonneg _) zero_le_one
      have h4 := abs_le.1 h1
      have h5 := abs_le.1 h2
      have h6 := abs_le.1 h3
      exact abs_le.2 ⟨by linarith, by linarith⟩
    set b := -L (F.heightField z) / L (F.levelField z)
    have hb : |b| ≤ 2 * E / a := by
      rw [abs_div, abs_neg, abs_of_pos hLX0, div_le_div_iff₀ hLX0 ha]
      nlinarith [abs_nonneg (L (F.heightField z)),
        show cutGauge φ z / 2 ≤ L (F.levelField z) from hLX]
    refine ⟨F.heightField z + b • F.levelField z, ?_, ?_, ?_⟩
    · show L _ = 0
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLX0.ne']
      ring
    · show M _ = 1
      rw [map_add, map_smul, show M (F.heightField z) = 1 from hZH,
        show M (F.levelField z) = 0 from hXH, smul_zero, add_zero]
    · erw [mvfderiv_cutHeight hφ]
      rw [hlin, hlin, hZH, hXH, mul_zero, add_zero, mul_one]
      have h1 := (abs_le.1 (F.abs_gauge_le z hz).2).1
      have h2 : -(2 * E / a * F.speed) ≤
          b * mvfderiv (𝓡 3) (cutGauge φ) z (F.levelField z) :=
        neg_le_of_abs_le (by
          rw [abs_mul]
          exact mul_le_mul hb (F.abs_gauge_le z hz).1 (abs_nonneg _)
            ((abs_nonneg _).trans hb))
      have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hH.le
      have hK : 0 ≤ F.speed + 2 * E / a * F.speed :=
        add_nonneg (by linarith) (mul_nonneg ((abs_nonneg _).trans hb) (by linarith))
      have h4 : (F.speed + 2 * E / a * F.speed) * P.height z < a := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hK) (lt_of_eq_of_lt ?_ hF.height_gauge)
        ring
      linarith

end IsFine

end CrossingFrame

end Canon.Sutured.Piece

end
