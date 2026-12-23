import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Model
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A band of arcs round the centre of the orbit space

In polar coordinates `1 - ζ = R exp (-i y)` about the point `1` the function
`max |y| (π (R - 1))` has as its levels in `(0, π)` a band of nested arcs with both ends on the
circle `R = 1 / 2`, which they leave radially, each of them round the point `0`.
-/

noncomputable section

open Set Real Topology

namespace Canon.CableSurface

/-- The level of the band. -/
def bandLevel (ζ : ℂ) : ℝ := max (arccos ((1 - ζ).re / ‖1 - ζ‖)) (π * (‖1 - ζ‖ - 1))

/-- The level is continuous off the pattern. -/
theorem continuousOn_bandLevel : ContinuousOn bandLevel {1}ᶜ := by
  unfold bandLevel
  refine ContinuousOn.sup ?_ (by fun_prop)
  refine continuous_arccos.comp_continuousOn (ContinuousOn.div ?_ ?_ fun ζ hζ => ?_)
  · exact (Complex.continuous_re.comp (continuous_const.sub continuous_id)).continuousOn
  · exact (continuous_const.sub continuous_id).norm.continuousOn
  · rw [norm_ne_zero_iff, sub_ne_zero]
    exact fun h => hζ h.symm

/-- The slope of the band across the arcs. -/
def bandRadius (β r : ℝ) : ℝ := r + (β / π - 1 / 2) * rise (7 / 10) (3 / 2) r

/-- Near the rim the radius is kept. -/
theorem bandRadius_of_le (β : ℝ) {r : ℝ} (h : r ≤ 7 / 10) : bandRadius β r = r := by
  rw [bandRadius, rise_of_le (by norm_num) h, mul_zero, add_zero]

/-- The top of the arcs. -/
theorem bandRadius_top (β : ℝ) : bandRadius β (3 / 2) = 1 + β / π := by
  rw [bandRadius, rise_of_ge (by norm_num) le_rfl]; ring

/-- The radius is continuous in the level and the parameter. -/
theorem continuous_bandRadius : Continuous fun x : ℝ × ℝ => bandRadius x.1 x.2 := by
  unfold bandRadius rise; fun_prop

/-- The radius increases along the arc. -/
theorem strictMono_bandRadius {β : ℝ} (hβ : 0 < β) (hβ' : β < π) :
    StrictMono (bandRadius β) := by
  intro a b hab
  have h1 : 0 < β / π := div_pos hβ pi_pos
  have h2 : β / π < 1 := (div_lt_one pi_pos).2 hβ'
  have hmono : rise (7 / 10) (3 / 2) a ≤ rise (7 / 10) (3 / 2) b := by
    unfold rise
    gcongr
  have hlip : rise (7 / 10) (3 / 2) b - rise (7 / 10) (3 / 2) a ≤ (b - a) * (5 / 4) := by
    unfold rise
    have hd : ∀ r : ℝ, (r - 7 / 10) / (3 / 2 - 7 / 10) = (r - 7 / 10) * (5 / 4) := fun r => by
      norm_num
      ring
    rw [hd, hd]
    rcases max_choice 0 (min 1 ((b - 7 / 10) * (5 / 4))) with e | e <;> rw [e]
    · linarith [le_max_left 0 (min 1 ((a - 7 / 10) * (5 / 4)))]
    · rcases min_choice 1 ((a - 7 / 10) * (5 / 4)) with e' | e' <;>
      · have := le_max_right 0 (min 1 ((a - 7 / 10) * (5 / 4)))
        rw [e'] at this ⊢
        linarith [min_le_left 1 ((b - 7 / 10) * (5 / 4)),
          min_le_right 1 ((b - 7 / 10) * (5 / 4))]
  unfold bandRadius
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ β / π - 1 / 2 + 1 / 2 by linarith) (sub_nonneg.2 hmono)]

/-- The level of the arc at time `t`. -/
def bandTime (t : ℝ) : ℝ := (1 + t) * π / 2

/-- The levels of the band are between `0` and `π`. -/
theorem bandTime_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : bandTime t ∈ Ioo 0 π := by
  unfold bandTime
  constructor <;> nlinarith [ht.1, ht.2, pi_pos]

/-- The middle arc has level `π / 2`. -/
theorem bandTime_zero : bandTime 0 = π / 2 := by rw [bandTime]; ring

/-- Different times have different levels. -/
theorem bandTime_injective : Function.Injective bandTime := fun s t h => by
  unfold bandTime at h
  have := pi_pos
  nlinarith [mul_right_cancel₀ this.ne' (by linarith : (1 + s) * π = (1 + t) * π)]

/-- The distance from `1` along the middle arc. -/
def arcRadius (σ : ℝ) : ℝ := min (3 / 2) (1 / 2 + 2 * (1 - |σ|))

/-- The angle along the middle arc, as a multiple of the level. -/
def arcAngle (σ : ℝ) : ℝ := max (-1) (min 1 (2 * σ))

/-- The angle stays within the level. -/
theorem arcAngle_mem (σ : ℝ) : arcAngle σ ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- On the middle part the angle is linear. -/
theorem arcAngle_of_le {σ : ℝ} (h : |σ| ≤ 1 / 2) : arcAngle σ = 2 * σ := by
  rw [abs_le] at h
  rw [arcAngle, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- On the middle part the radius is greatest. -/
theorem arcRadius_of_le {σ : ℝ} (h : |σ| ≤ 1 / 2) : arcRadius σ = 3 / 2 := by
  rw [arcRadius, min_eq_left (by linarith)]

/-- The angle on the upper end part. -/
theorem arcAngle_of_ge {σ : ℝ} (h : 1 / 2 ≤ σ) : arcAngle σ = 1 := by
  rw [arcAngle, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The angle on the lower end part. -/
theorem arcAngle_of_le_neg {σ : ℝ} (h : σ ≤ -(1 / 2)) : arcAngle σ = -1 := by
  rw [arcAngle, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The radius on the end parts. -/
theorem arcRadius_of_ge {σ : ℝ} (h : 1 / 2 ≤ |σ|) :
    arcRadius σ = 1 / 2 + 2 * (1 - |σ|) := by
  rw [arcRadius, min_eq_right (by linarith)]

/-- The middle arc is embedded. -/
theorem arc_injOn {σ σ' : ℝ} (hr : arcRadius σ = arcRadius σ')
    (hy : arcAngle σ = arcAngle σ') : σ = σ' := by
  rcases le_or_gt |σ| (1 / 2) with h | h <;> rcases le_or_gt |σ'| (1 / 2) with h' | h'
  · rw [arcAngle_of_le h, arcAngle_of_le h'] at hy; linarith
  · rw [arcRadius_of_le h, arcRadius_of_ge h'.le] at hr; linarith
  · rw [arcRadius_of_le h', arcRadius_of_ge h.le] at hr; linarith
  · rw [arcRadius_of_ge h.le, arcRadius_of_ge h'.le] at hr
    rcases lt_abs.1 h with a | a <;> rcases lt_abs.1 h' with b | b
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hr; linarith
    · rw [arcAngle_of_ge a.le, arcAngle_of_le_neg (by linarith)] at hy; linarith
    · rw [arcAngle_of_ge b.le, arcAngle_of_le_neg (by linarith)] at hy; linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hr; linarith

/-- The radius on the band. -/
def bandR (σ t : ℝ) : ℝ := bandRadius (bandTime t) (arcRadius σ)

/-- The radius keeps within the band. -/
theorem bandR_mem {σ t : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    bandR σ t ∈ Icc (1 / 2) (1 + bandTime t / π) := by
  have hm := (strictMono_bandRadius (bandTime_mem ht).1 (bandTime_mem ht).2).monotone
  have hσ' : |σ| ≤ 1 := abs_le.2 hσ
  refine ⟨?_, ?_⟩
  · have := hm (show (1 / 2 : ℝ) ≤ arcRadius σ from le_min (by norm_num) (by linarith))
    rwa [bandRadius_of_le _ (by norm_num)] at this
  · rw [← bandRadius_top]
    exact hm (min_le_left _ _)

/-- The point of the band with the parameter `σ` on the arc at time `t`. -/
def bandPoint (σ t : ℝ) : ℂ :=
  1 - (bandR σ t : ℂ) * Circle.exp (-(arcAngle σ * bandTime t))

/-- The band depends continuously on its parameters. -/
theorem continuous_bandPoint : Continuous fun x : ℝ × ℝ => bandPoint x.1 x.2 := by
  have h : Continuous fun x : ℝ × ℝ => bandR x.1 x.2 :=
    continuous_bandRadius.comp (f := fun x : ℝ × ℝ => (bandTime x.2, arcRadius x.1))
      (by unfold bandTime arcRadius; fun_prop)
  unfold bandPoint
  refine continuous_const.sub ((Complex.continuous_ofReal.comp h).mul ?_)
  unfold bandTime arcAngle; fun_prop

/-- The distance of a point of the band from `1`. -/
theorem norm_one_sub_bandPoint {σ t : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ‖1 - bandPoint σ t‖ = bandR σ t := by
  rw [bandPoint, sub_sub_cancel, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(bandR_mem hσ ht).1])]

/-- The angle of a point of the band about `1`. -/
theorem arg_one_sub_bandPoint {σ t : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (1 - bandPoint σ t).arg = -(arcAngle σ * bandTime t) := by
  rw [bandPoint, sub_sub_cancel, Circle.coe_exp]
  have h := bandTime_mem ht
  have ha := arcAngle_mem σ
  exact Complex.arg_real_mul _ (by linarith [(bandR_mem hσ ht).1]) |>.trans
    (Complex.arg_exp_mul_I _ |>.trans ((toIocMod_eq_self _).2
      ⟨by nlinarith [ha.1, ha.2, h.1, h.2], by nlinarith [ha.1, ha.2, h.1, h.2]⟩))

/-- The level in polar coordinates about `1`. -/
theorem bandLevel_eq_max (ζ : ℂ) (h : ζ ≠ 1) :
    bandLevel ζ = max |(1 - ζ).arg| (π * (‖1 - ζ‖ - 1)) := by
  have h0 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rw [bandLevel, ← Complex.cos_arg h0, ← Real.cos_abs,
    arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]

/-- The band avoids the pattern. -/
theorem bandPoint_ne_one {σ t : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    bandPoint σ t ≠ 1 := fun h => by
  have := norm_one_sub_bandPoint hσ ht
  rw [h, sub_self, norm_zero] at this
  linarith [(bandR_mem hσ ht).1]

/-- The arc at a time lies at its level. -/
theorem bandLevel_bandPoint {σ t : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    bandLevel (bandPoint σ t) = bandTime t := by
  have hβ := bandTime_mem ht
  have hR := (bandR_mem hσ ht).2
  have h1 : π * (bandR σ t - 1) ≤ bandTime t := by
    calc π * (bandR σ t - 1) ≤ π * (bandTime t / π) := by
          gcongr; linarith
      _ = bandTime t := by field_simp
  rw [bandLevel_eq_max _ (bandPoint_ne_one hσ ht), norm_one_sub_bandPoint hσ ht,
    arg_one_sub_bandPoint hσ ht, abs_neg, abs_mul, abs_of_pos hβ.1]
  rcases le_or_gt |σ| (1 / 2) with h | h
  · rw [arcAngle_of_le h, max_eq_right]
    · rw [bandR, arcRadius_of_le h, bandRadius_top]; field_simp; ring
    · rw [bandR, arcRadius_of_le h, bandRadius_top, abs_mul, abs_two]
      calc 2 * |σ| * bandTime t ≤ 1 * bandTime t :=
            mul_le_mul_of_nonneg_right (by linarith) hβ.1.le
        _ = π * (1 + bandTime t / π - 1) := by field_simp; ring
  · have : |arcAngle σ| = 1 := by
      rcases lt_abs.1 h with a | a
      · rw [arcAngle_of_ge a.le, abs_one]
      · rw [arcAngle_of_le_neg (by linarith), abs_neg, abs_one]
    rw [this, one_mul, max_eq_left h1]

/-- The band is embedded. -/
theorem bandPoint_injective {σ σ' t t' : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (hσ' : σ' ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) (ht' : t' ∈ Ioo (-1 : ℝ) 1)
    (h : bandPoint σ t = bandPoint σ' t') : σ = σ' ∧ t = t' := by
  have e : t = t' := bandTime_injective (by
    rw [← bandLevel_bandPoint hσ ht, h, bandLevel_bandPoint hσ' ht'])
  subst e
  have hr := norm_one_sub_bandPoint hσ ht
  have ha := arg_one_sub_bandPoint hσ ht
  rw [h, norm_one_sub_bandPoint hσ' ht] at hr
  rw [h, arg_one_sub_bandPoint hσ' ht, neg_inj] at ha
  exact ⟨arc_injOn
    ((strictMono_bandRadius (bandTime_mem ht).1 (bandTime_mem ht).2).injective hr.symm)
    (mul_right_cancel₀ (bandTime_mem ht).1.ne' ha.symm), rfl⟩

/-- Every point of the band is on one of the arcs. -/
theorem exists_bandPoint_eq {ζ : ℂ} (hr : 1 / 2 ≤ ‖1 - ζ‖) (hβ : bandLevel ζ ∈ Ioo 0 π) :
    ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Ioo (-1 : ℝ) 1, bandPoint σ t = ζ := by
  have h1 : ζ ≠ 1 := fun h => by simp [h] at hr; norm_num at hr
  obtain ⟨β, hβdef⟩ : ∃ β, β = bandLevel ζ := ⟨_, rfl⟩
  rw [← hβdef] at hβ
  set t := 2 * β / π - 1 with ht_def
  have ht : t ∈ Ioo (-1 : ℝ) 1 := by
    have a : 0 < 2 * β / π := div_pos (by linarith [hβ.1]) pi_pos
    have b : 2 * β / π < 2 := (div_lt_iff₀ pi_pos).2 (by linarith [hβ.2])
    exact ⟨by linarith, by linarith⟩
  have hbt : bandTime t = β := by rw [bandTime, ht_def]; field_simp; ring
  have hmax := bandLevel_eq_max ζ h1
  rw [← hβdef] at hmax
  obtain ⟨R, hR⟩ : ∃ R, R = ‖1 - ζ‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(1 - ζ).arg := ⟨_, rfl⟩
  rw [← hR] at hr hmax
  rw [← abs_neg, ← hy] at hmax
  have hyβ : |y| ≤ β := hmax ▸ le_max_left _ _
  have hRβ : R ≤ 1 + β / π := by
    have : R - 1 ≤ β / π := (le_div_iff₀ pi_pos).2 (by
      linarith [le_max_right |y| (π * (R - 1))])
    linarith
  have hζ : ζ = 1 - (R : ℂ) * Circle.exp (-y) := by
    rw [hR, hy, neg_neg, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]; ring
  suffices ∃ σ ∈ Icc (-1 : ℝ) 1, bandRadius β (arcRadius σ) = R ∧ arcAngle σ * β = y by
    obtain ⟨σ, hσ, h2, h3⟩ := this
    exact ⟨σ, hσ, t, ht, by rw [bandPoint, bandR, hbt, h2, h3, hζ]⟩
  rcases eq_or_lt_of_le hRβ with hRtop | hRlt
  · have hab : |y / β / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_div, abs_of_pos hβ.1, abs_two]
      have : |y| / β ≤ 1 := (div_le_one hβ.1).2 hyβ
      linarith
    refine ⟨y / β / 2, abs_le.1 (hab.trans (by norm_num)), ?_, ?_⟩
    · rw [arcRadius_of_le hab, bandRadius_top, hRtop]
    · rw [arcAngle_of_le hab]; have := hβ.1.ne'; field_simp
  · have hyeq : |y| = β := by
      rcases max_choice |y| (π * (R - 1)) with e | e
      · rw [e] at hmax; exact hmax.symm
      · rw [e] at hmax
        have : R = 1 + β / π := by rw [hmax]; field_simp; ring
        linarith
    obtain ⟨r, hr', hgr⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num)
      (continuous_bandRadius.comp (Continuous.prodMk_right β)).continuousOn
      (show R ∈ Icc (bandRadius β (1 / 2)) (bandRadius β (3 / 2)) by
        rw [bandRadius_of_le _ (by norm_num), bandRadius_top]; exact ⟨hr, hRβ⟩)
    obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁, σ₁ = 1 - (r - 1 / 2) / 2 := ⟨_, rfl⟩
    have hm : 1 / 2 ≤ σ₁ ∧ σ₁ ≤ 1 := ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    rcases abs_choice y with e | e
    · refine ⟨σ₁, ⟨by linarith [hm.1], hm.2⟩, ?_, ?_⟩
      · rw [arcRadius_of_ge (by rw [abs_of_pos (by linarith [hm.1])]; exact hm.1),
          abs_of_pos (by linarith [hm.1]), hσ₁,
          show 1 / 2 + 2 * (1 - (1 - (r - 1 / 2) / 2)) = r by ring]
        exact hgr
      · rw [arcAngle_of_ge hm.1, one_mul, ← hyeq, e]
    · refine ⟨-σ₁, ⟨by linarith [hm.2], by linarith [hm.1]⟩, ?_, ?_⟩
      · rw [arcRadius_of_ge (by rw [abs_neg, abs_of_pos (by linarith [hm.1])]; exact hm.1),
          abs_neg, abs_of_pos (by linarith [hm.1]), hσ₁,
          show 1 / 2 + 2 * (1 - (1 - (r - 1 / 2) / 2)) = r by ring]
        exact hgr
      · rw [arcAngle_of_le_neg (by linarith [hm.1]), ← hyeq, e]; ring

/-- The band avoids the ray from the origin through `1`. -/
theorem neg_bandPoint_mem_slitPlane {σ t : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : -bandPoint σ t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  rw [Complex.neg_re, neg_nonpos] at hre
  rw [Complex.neg_im, neg_eq_zero] at him
  have hβ := bandTime_mem ht
  have hlev := bandLevel_bandPoint hσ ht
  set ζ := bandPoint σ t
  have hz : 1 - ζ = ((1 - ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [bandLevel_eq_max _ (bandPoint_ne_one hσ ht), hz] at hlev
  rcases le_or_gt ζ.re 1 with h1 | h1
  · rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero, max_eq_left] at hlev
    · linarith [hβ.1]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_nonpos_of_nonneg_of_nonpos pi_pos.le (by linarith)
  · rw [Complex.arg_ofReal_of_neg (by linarith), abs_of_pos pi_pos] at hlev
    linarith [le_max_left π (π * (‖((1 - ζ.re : ℝ) : ℂ)‖ - 1)), hβ.2]

/-- The band is far from the outer circle of the orbit space. -/
theorem norm_lt_of_bandLevel_lt {ζ : ℂ} (h : bandLevel ζ < π) : ‖ζ‖ < 3 := by
  have h1 : π * (‖1 - ζ‖ - 1) < π * 1 := by
    rw [mul_one]; exact (le_max_right _ _).trans_lt h
  have h2 := lt_of_mul_lt_mul_left h1 pi_pos.le
  have h3 := norm_sub_norm_le ζ 1
  rw [norm_one, norm_sub_rev] at h3
  linarith

end Canon.CableSurface
