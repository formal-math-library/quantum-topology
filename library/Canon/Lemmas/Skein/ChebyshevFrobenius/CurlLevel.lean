import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel

/-!
# The levels and the spreads of the cells of the curl

The level functions `Skein.KCF.cornerLevel` of the two cells of the curl of the corner model are
smooth and strictly increasing, with explicit values outside their two steps; the spreads
`Skein.KCF.cornerSpread` of the two cells are positive; and the plans `Skein.KCF.curlPlanOne`,
`Skein.KCF.curlPlanTwo` of the two cells are injective: the two coordinates of a point of the
plane give the place `u` along its level and the level, the level gives `Y` and then `u`
gives `X`.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The level functions -/

/-- The function `cornerLevel a b m a' b' m'` is smooth. -/
theorem contDiff_cornerLevel (a b m a' b' m' : ℝ) :
    ContDiff ℝ ∞ (cornerLevel a b m a' b' m') := by
  unfold cornerLevel
  exact ((contDiff_id.sub ((contDiff_const.mul (contDiff_step a b)).mul
    (contDiff_id.sub contDiff_const))).sub
    ((contDiff_const.mul ((contDiff_step a' b').comp contDiff_neg)).mul
      (contDiff_id.add contDiff_const)))

/-- For `a < b` and `a' < b'`, the function `cornerLevel a b m a' b' m'` is the identity on the
interval `[-a', a]`. -/
theorem cornerLevel_of_mem {a b m a' b' m' Y : ℝ} (hab : a < b) (hab' : a' < b')
    (h : Y ∈ Icc (-a') a) : cornerLevel a b m a' b' m' Y = Y := by
  rw [cornerLevel, step_of_le hab h.2, step_of_le hab' (by linarith [h.1])]
  ring

/-- For `0 ≤ a < b` and `0 ≤ a' < b'`, the function `cornerLevel a b m a' b' m'` is the affine
function `b + m * (Y - b)` for `b ≤ Y`. -/
theorem cornerLevel_of_ge {a b m a' b' m' Y : ℝ} (hab : a < b) (hab' : a' < b') (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (h : b ≤ Y) : cornerLevel a b m a' b' m' Y = b + m * (Y - b) := by
  rw [cornerLevel, step_of_ge hab h, step_of_le hab' (by linarith)]
  ring

/-- For `0 ≤ a < b` and `0 ≤ a' < b'`, the function `cornerLevel a b m a' b' m'` is the affine
function `-b' + m' * (Y + b')` for `Y ≤ -b'`. -/
theorem cornerLevel_of_le {a b m a' b' m' Y : ℝ} (hab : a < b) (hab' : a' < b') (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (h : Y ≤ -b') : cornerLevel a b m a' b' m' Y = -b' + m' * (Y + b') := by
  rw [cornerLevel, step_of_le hab (by linarith), step_of_ge hab' (by linarith)]
  ring

/-- The derivative of a level function. -/
theorem hasDerivAt_cornerLevel (a b m a' b' m' Y : ℝ) :
    HasDerivAt (cornerLevel a b m a' b' m')
      (1 - (1 - m) * (deriv (step a b) Y * (Y - b) + step a b Y) -
        (1 - m') * (-(deriv (step a' b') (-Y)) * (Y + b') + step a' b' (-Y))) Y := by
  have h1 : HasDerivAt (fun Y : ℝ => (1 - m) * step a b Y * (Y - b))
      ((1 - m) * deriv (step a b) Y * (Y - b) + (1 - m) * step a b Y * 1) Y :=
    ((hasDerivAt_step a b Y).const_mul (1 - m)).mul ((hasDerivAt_id Y).sub_const b)
  have h2 : HasDerivAt (fun Y : ℝ => step a' b' (-Y)) (deriv (step a' b') (-Y) * -1) Y :=
    (hasDerivAt_step a' b' (-Y)).comp Y (hasDerivAt_neg Y)
  have h3 : HasDerivAt (fun Y : ℝ => (1 - m') * step a' b' (-Y) * (Y + b'))
      ((1 - m') * (deriv (step a' b') (-Y) * -1) * (Y + b') +
        (1 - m') * step a' b' (-Y) * 1) Y :=
    (h2.const_mul (1 - m')).mul ((hasDerivAt_id Y).add_const b')
  have h4 := ((hasDerivAt_id Y).sub h1).sub h3
  refine h4.congr_deriv ?_
  ring

/-- The slope of a level function is at least its smallest slope. -/
theorem le_deriv_cornerLevel {a b m a' b' m' : ℝ} (hab : a < b) (hab' : a' < b') (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (_ : 0 < m) (hm1 : m ≤ 1) (_ : 0 < m') (hm1' : m' ≤ 1) (Y : ℝ) :
    min m m' ≤ deriv (cornerLevel a b m a' b' m') Y := by
  rw [(hasDerivAt_cornerLevel a b m a' b' m' Y).deriv]
  rcases le_total 0 Y with hY | hY
  · -- the lower step is off
    rw [deriv_step_of_le hab' (by linarith : -Y ≤ a'), step_of_le hab' (by linarith : -Y ≤ a')]
    refine (min_le_left m m').trans ?_
    rcases le_total Y b with hb | hb
    · have h1 : deriv (step a b) Y * (Y - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (deriv_step_nonneg hab Y) (by linarith)
      have h2 := step_le_one a b Y
      nlinarith
    · rw [deriv_step_of_ge hab hb, step_of_ge hab hb]
      linarith
  · -- the upper step is off
    rw [deriv_step_of_le hab (by linarith : Y ≤ a), step_of_le hab (by linarith : Y ≤ a)]
    refine (min_le_right m m').trans ?_
    rcases le_total (-Y) b' with hb | hb
    · have h1 : -(deriv (step a' b') (-Y)) * (Y + b') ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (deriv_step_nonneg hab' (-Y)))
          (by linarith)
      have h2 := step_le_one a' b' (-Y)
      nlinarith
    · rw [deriv_step_of_ge hab' hb, step_of_ge hab' hb]
      linarith

/-- A level function is strictly increasing. -/
theorem strictMono_cornerLevel {a b m a' b' m' : ℝ} (hab : a < b) (hab' : a' < b') (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (hm : 0 < m) (hm1 : m ≤ 1) (hm' : 0 < m') (hm1' : m' ≤ 1) :
    StrictMono (cornerLevel a b m a' b' m') :=
  strictMono_of_deriv_pos fun Y =>
    (lt_min hm hm').trans_le (le_deriv_cornerLevel hab hab' ha ha' hm hm1 hm' hm1' Y)

/-! ### The spread -/

/-- The spread `cornerSpread p₀ m' Ω` of a smooth function `Ω` is smooth. -/
theorem contDiff_cornerSpread {Ω : ℝ → ℝ} (hΩ : ContDiff ℝ ∞ Ω) (p₀ m' : ℝ) :
    ContDiff ℝ ∞ (cornerSpread p₀ m' Ω) := by
  unfold cornerSpread
  exact (contDiff_const.add hΩ).add
    ((contDiff_const.mul ((contDiff_step 3 (301 / 100)).comp contDiff_neg)).mul
      (contDiff_neg.sub contDiff_const))

/-- For `-3 ≤ Y` the spread `cornerSpread p₀ m' Ω` takes the value `p₀ + Ω Y`. -/
theorem cornerSpread_of_ge {p₀ m' : ℝ} {Ω : ℝ → ℝ} {Y : ℝ} (hY : -3 ≤ Y) :
    cornerSpread p₀ m' Ω Y = p₀ + Ω Y := by
  rw [cornerSpread, step_of_le (by norm_num) (by linarith)]
  ring

/-- For `-3 ≤ Y` and `Ω` smooth, the derivative of the spread `cornerSpread p₀ m' Ω` at `Y` is the
derivative of `Ω` at `Y`. -/
theorem deriv_cornerSpread_of_ge {p₀ m' : ℝ} {Ω : ℝ → ℝ} (hΩ : ContDiff ℝ ∞ Ω) {Y : ℝ}
    (hY : -3 ≤ Y) : deriv (cornerSpread p₀ m' Ω) Y = deriv Ω Y := by
  have h3 : (3 : ℝ) < 301 / 100 := by norm_num
  have h1 : HasDerivAt Ω (deriv Ω Y) Y :=
    ((hΩ.differentiable (by simp)) Y).hasDerivAt
  have h2 : HasDerivAt (fun Y : ℝ => step 3 (301 / 100) (-Y))
      (deriv (step 3 (301 / 100)) (-Y) * -1) Y :=
    (hasDerivAt_step 3 (301 / 100) (-Y)).comp Y (hasDerivAt_neg Y)
  have h4 : HasDerivAt (fun Y : ℝ => m' * step 3 (301 / 100) (-Y) * (-Y - 3))
      (m' * (deriv (step 3 (301 / 100)) (-Y) * -1) * (-Y - 3) +
        m' * step 3 (301 / 100) (-Y) * -1) Y :=
    (h2.const_mul m').mul ((hasDerivAt_neg Y).sub_const 3)
  have h5 : HasDerivAt (cornerSpread p₀ m' Ω) (deriv Ω Y +
      (m' * (deriv (step 3 (301 / 100)) (-Y) * -1) * (-Y - 3) +
        m' * step 3 (301 / 100) (-Y) * -1)) Y := by
    have := (h1.const_add p₀).add h4
    exact this
  rw [h5.deriv, deriv_step_of_le h3 (by linarith : -Y ≤ 3), step_of_le h3 (by linarith : -Y ≤ 3)]
  ring

/-! ### The levels and the spreads of the two cells -/

/-- The value of `curlLevelOne` at `3` is `27273/100000`. -/
theorem curlLevelOne_three : curlLevelOne 3 = 27273 / 100000 := by
  rw [curlLevelOne, cornerLevel_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- The value of `curlLevelOne` at `-3` is `-4527/1600`. -/
theorem curlLevelOne_neg_three : curlLevelOne (-3) = -(4527 / 1600) := by
  rw [curlLevelOne, cornerLevel_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- The value of `curlLevelTwo` at `3` is `449/160`. -/
theorem curlLevelTwo_three : curlLevelTwo 3 = 449 / 160 := by
  rw [curlLevelTwo, cornerLevel_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- The value of `curlLevelTwo` at `-3` is `-4/5`. -/
theorem curlLevelTwo_neg_three : curlLevelTwo (-3) = -(4 / 5) := by
  rw [curlLevelTwo, cornerLevel_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- The function `curlLevelOne` is the identity at the points with `|Y| ≤ 13/50`. -/
theorem curlLevelOne_of_abs_le {Y : ℝ} (h : |Y| ≤ 13 / 50) : curlLevelOne Y = Y :=
  cornerLevel_of_mem (by norm_num) (by norm_num) (abs_le.1 h)

/-- The function `curlLevelTwo` is the identity at the points with `|Y| ≤ 13/50`. -/
theorem curlLevelTwo_of_abs_le {Y : ℝ} (h : |Y| ≤ 13 / 50) : curlLevelTwo Y = Y :=
  cornerLevel_of_mem (by norm_num) (by norm_num) (abs_le.1 h)

/-- The function `curlLevelOne` is smooth. -/
theorem contDiff_curlLevelOne : ContDiff ℝ ∞ curlLevelOne := contDiff_cornerLevel _ _ _ _ _ _

/-- The function `curlLevelTwo` is smooth. -/
theorem contDiff_curlLevelTwo : ContDiff ℝ ∞ curlLevelTwo := contDiff_cornerLevel _ _ _ _ _ _

/-- The function `curlLevelOne` is strictly increasing. -/
theorem strictMono_curlLevelOne : StrictMono curlLevelOne :=
  strictMono_cornerLevel (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The function `curlLevelTwo` is strictly increasing. -/
theorem strictMono_curlLevelTwo : StrictMono curlLevelTwo :=
  strictMono_cornerLevel (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The spread of the first cell is positive. -/
theorem curlSpreadOne_pos (Y : ℝ) : 0 < cornerSpread (57 / 20) (15 / 16) curlLevelOne Y := by
  have h3 : (3 : ℝ) < 301 / 100 := by norm_num
  rcases le_total Y (-(301 / 100)) with hY | hY
  · rw [cornerSpread, step_of_ge h3 (by linarith), curlLevelOne,
      cornerLevel_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)]
    linarith
  · have h1 : curlLevelOne (-(301 / 100)) ≤ curlLevelOne Y := strictMono_curlLevelOne.monotone hY
    have h2 : curlLevelOne (-(301 / 100)) = -(27 / 100) + 15 / 16 * (-(301 / 100) + 27 / 100) := by
      rw [curlLevelOne, cornerLevel_of_le (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    have h4 : 0 ≤ 15 / 16 * step 3 (301 / 100) (-Y) * (-Y - 3) := by
      rcases le_total (-Y) 3 with h | h
      · rw [step_of_le h3 h]
        simp
      · exact mul_nonneg (mul_nonneg (by norm_num) (step_nonneg _ _ _)) (by linarith)
    rw [cornerSpread]
    linarith

/-- The spread of the second cell is positive. -/
theorem curlSpreadTwo_pos (Y : ℝ) : 0 < cornerSpread (57 / 20) (1 / 6) curlLevelTwo Y := by
  have h3 : (3 : ℝ) < 301 / 100 := by norm_num
  rcases le_total Y (-(301 / 100)) with hY | hY
  · rw [cornerSpread, step_of_ge h3 (by linarith), curlLevelTwo,
      cornerLevel_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)]
    linarith
  · have h1 : curlLevelTwo (-(301 / 100)) ≤ curlLevelTwo Y := strictMono_curlLevelTwo.monotone hY
    have h2 : curlLevelTwo (-(301 / 100)) = -(9 / 25) + 1 / 6 * (-(301 / 100) + 9 / 25) := by
      rw [curlLevelTwo, cornerLevel_of_le (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    have h4 : 0 ≤ 1 / 6 * step 3 (301 / 100) (-Y) * (-Y - 3) := by
      rcases le_total (-Y) 3 with h | h
      · rw [step_of_le h3 h]
        simp
      · exact mul_nonneg (mul_nonneg (by norm_num) (step_nonneg _ _ _)) (by linarith)
    rw [cornerSpread]
    linarith

/-! ### The plans are injective -/

/-- The turning function is monotone. -/
theorem monotone_turnStep : Monotone turnStep := fun a b hab => by
  unfold turnStep
  have := Real.smoothTransition.monotone (show (a + 1) / 2 ≤ (b + 1) / 2 by linarith)
  linarith

/-- The place along a level and the level determine the parameters of a plan around a corner. -/
theorem eq_of_cornerPlan_place_eq {lam : ℝ} {Ω P : ℝ → ℝ} (hlam : 0 < lam) (hΩ : StrictMono Ω)
    (hP : ∀ Y, 0 < P Y) {q q' : ℝ × ℝ}
    (hu : lam * q.1 + turnStep (q.1 / 2) * P q.2 = lam * q'.1 + turnStep (q'.1 / 2) * P q'.2)
    (hl : Ω q.2 = Ω q'.2) : q = q' := by
  have hY : q.2 = q'.2 := hΩ.injective hl
  rw [← hY] at hu
  have hmono : StrictMono fun X : ℝ => lam * X + turnStep (X / 2) * P q.2 := fun X X' h => by
    have h1 : turnStep (X / 2) ≤ turnStep (X' / 2) := monotone_turnStep (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (hP q.2).le
    show lam * X + turnStep (X / 2) * P q.2 < lam * X' + turnStep (X' / 2) * P q.2
    nlinarith
  exact Prod.ext (hmono.injective hu) hY

/-- The plan `curlPlanOne` of the first cell is injective. -/
theorem injective_curlPlanOne : Function.Injective curlPlanOne := by
  intro q q' h
  have ha2 : axis 2 = ((-1 : ℝ), (0 : ℝ)) := rfl
  have ha3 : axis 3 = ((0 : ℝ), (-1 : ℝ)) := rfl
  simp only [curlPlanOne, cornerPlan, ha2, ha3, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hu : (1 : ℝ) / 20 * q.1 + turnStep (q.1 / 2) *
      cornerSpread (57 / 20) (15 / 16) curlLevelOne q.2 = 1 / 20 * q'.1 + turnStep (q'.1 / 2) *
      cornerSpread (57 / 20) (15 / 16) curlLevelOne q'.2 := by linarith
  refine eq_of_cornerPlan_place_eq (by norm_num) strictMono_curlLevelOne curlSpreadOne_pos hu ?_
  rw [hu] at h1
  linarith

/-- The plan `curlPlanTwo` of the second cell is injective. -/
theorem injective_curlPlanTwo : Function.Injective curlPlanTwo := by
  intro q q' h
  have ha0 : axis 0 = ((1 : ℝ), (0 : ℝ)) := rfl
  have ha1 : axis 1 = ((0 : ℝ), (1 : ℝ)) := rfl
  simp only [curlPlanTwo, cornerPlan, ha0, ha1, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hu : (1 : ℝ) / 20 * q.1 + turnStep (q.1 / 2) *
      cornerSpread (57 / 20) (1 / 6) curlLevelTwo q.2 = 1 / 20 * q'.1 + turnStep (q'.1 / 2) *
      cornerSpread (57 / 20) (1 / 6) curlLevelTwo q'.2 := by linarith
  refine eq_of_cornerPlan_place_eq (by norm_num) strictMono_curlLevelTwo curlSpreadTwo_pos hu ?_
  rw [hu] at h1
  linarith

end Skein.KCF
