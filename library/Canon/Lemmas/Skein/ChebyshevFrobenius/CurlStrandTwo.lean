/-
The second strand of the `0`-smoothing of the corner model is a curl strand of its cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellCurl
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlCrossTwo
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlImmersionTwo
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlMemTwo
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlVelTwo

/-!
# The second strand of the `0`-smoothing of the corner model is a curl strand

In the corner model of the finger move the second strand of the `0`-smoothing of the new crossing,
with the clock of the second cell, is `Skein.KCF.curlStrandTwo`.  It runs from the eastern to the
northern face of the cube and makes one full turn on its way.  The levels of the plan
`Skein.KCF.curlPlanTwo` of the second cell are rounded corners which head west and then north.
So in the coordinates of the cell the strand turns once to the left:
`Skein.KCF.exists_isCurlStrand_curlStrandTwo` says that it is a curl strand
(`Skein.KCF.IsCurlStrand`) of the cell.  The two moments of the definition are taken on the
bottom of the sag, where the strand heads backwards along the levels, and on the northern arm,
where it heads forwards again.

## Main statements

* `Skein.KCF.deriv_curlStrandTwo_core`: the velocity of the core of the strand with the clock of
  the cell.
* `Skein.KCF.curlStrandTwo_flat`, `Skein.KCF.curlStrandTwo_inj`,
  `Skein.KCF.injective_fderiv_curlStrandTwo`: the ends of the strand are the collars of the cell,
  and the strand is an injective immersion.
* `Skein.KCF.exists_isCurlStrand_curlStrandTwo`: the strand is a curl strand of the second cell.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The strand with the clock of the cell -/

/-- The constants of the clock `cornerClock 4 (1695 / 4)` satisfy `3 * 4 ≤ 1695 / 4`. -/
private theorem clock_bound : (3 : ℝ) * 4 ≤ 1695 / 4 := by norm_num

/-- The clock of the cell runs forward. -/
private theorem deriv_clock_pos (t : ℝ) : 0 < deriv (cornerClock 4 (1695 / 4)) t :=
  lt_of_lt_of_le (by norm_num) (le_deriv_cornerClock clock_bound t)

/-- The velocity of the core of the strand with the clock of the cell. -/
theorem deriv_curlStrandTwo_core (t : ℝ) (k : Fin 3) :
    deriv (fun τ => curlStrandTwo (τ, 0) k) t =
      deriv (cornerClock 4 (1695 / 4)) t *
        deriv (fun m => cornerZeroTwo (m, 0) k) (cornerClock 4 (1695 / 4) t) :=
  deriv_core_comp_clock (contDiff_cornerZeroTwo.differentiable (by simp) _)
    ((contDiff_cornerClock _ _).differentiable (by simp) _) k

/-- The strand `curlStrandTwo` is smooth. -/
theorem contDiff_curlStrandTwo : ContDiff ℝ ∞ curlStrandTwo :=
  contDiff_cornerZeroTwo.comp
    (((contDiff_cornerClock _ _).comp contDiff_fst).prodMk contDiff_snd)

/-- The two ends of the strand are the collars of the second cell. -/
theorem curlStrandTwo_flat {t s : ℝ} (h2 : 2 ≤ |t|) (hs : |s| ≤ 1 + 1 / 25) :
    curlStrandTwo (t, s) = triangularChart curlPlanTwo curlHeight !₂[t, s / 4, 0] := by
  have hs1 : |s| ≤ 26 / 25 := by linarith
  have hs2 : |s| < 2 := by linarith
  rcases le_abs.1 h2 with h | h
  · rw [curlStrandTwo_of_ge h hs2, curlCellTwo_of_ge h hs1]
  · rw [curlStrandTwo_of_le (by linarith) hs2, curlCellTwo_of_le (by linarith) hs1]

/-- The strand is injective on the rectangle. -/
theorem curlStrandTwo_inj {t t' s s' : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (ht' : t' ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (h : curlStrandTwo (t, s) = curlStrandTwo (t', s')) : t = t' ∧ s = s' := by
  have hc : ∀ {τ : ℝ}, τ ∈ Icc (-3 : ℝ) 3 →
      cornerClock 4 (1695 / 4) τ ∈ Icc (-(1695 / 4) : ℝ) (1695 / 4) := by
    intro τ hτ
    rw [← cornerClock_image (by norm_num) clock_bound]
    exact mem_image_of_mem _ hτ
  have e := injOn_cornerZeroTwo (x₁ := (cornerClock 4 (1695 / 4) t, s))
    (x₂ := (cornerClock 4 (1695 / 4) t', s')) ⟨hc ht, hs⟩ ⟨hc ht', hs'⟩ h
  exact ⟨(strictMono_cornerClock (by norm_num) clock_bound).injective (congrArg Prod.fst e),
    congrArg Prod.snd e⟩

/-- The strand is an immersion on the closed strip `|s| ≤ 1`. -/
theorem injective_fderiv_curlStrandTwo (t : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    Function.Injective (fderiv ℝ curlStrandTwo (t, s)) :=
  injective_fderiv_clock (contDiff_cornerZeroTwo.differentiable (by simp) _)
    ((contDiff_cornerClock _ _).differentiable (by simp) _) (deriv_clock_pos t).ne'
    (injective_fderiv_cornerZeroTwo _ hs)

/-- The plan determinant of the strip of a smoothing is positive along its core. -/
private theorem planDet_smoothingStrip_core_pos {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3)
    (T : ℝ) : 0 < planDet (smoothingStrip (axis d) (axis d')) (T, 0) := by
  rw [planDet_eq_deriv ((contDiff_smoothingStrip _ _).differentiable (by simp) _)]
  exact smoothingStrip_plan_det_pos h T

/-- **The strand is seen from above**: along the core of the second strand of the `0`-smoothing
of the corner model the plan determinant is positive. -/
private theorem planDet_cornerZeroTwo_core_pos (m : ℝ) : 0 < planDet cornerZeroTwo (m, 0) := by
  have hs2 : |((m, 0) : ℝ × ℝ).2| < 2 := by norm_num
  rcases lt_or_ge m (-20) with h | h
  · rw [planDet_congr (cornerZeroTwo_eventuallyEq_east hs2
      (show ((m, 0) : ℝ × ℝ).1 < -(31 / 4) by linarith)),
      planDet_comp_clock (Q := smoothingStrip (axis 0) (axis 3))
        (α := fun x : ℝ => (x + 815 / 4) / 80)
        ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
        (((hasDerivAt_id' m).add_const (815 / 4 : ℝ)).div_const 80).differentiableAt,
      (((hasDerivAt_id' m).add_const (815 / 4 : ℝ)).div_const 80).deriv]
    exact mul_pos (by norm_num) (planDet_smoothingStrip_core_pos (Or.inr (by decide)) _)
  rcases lt_or_ge m (-2) with h' | h'
  · rw [planDet_congr (cornerZeroTwo_eventuallyEq_sag hs2
      (show -(255 / 4) < ((m, 0) : ℝ × ℝ).1 by linarith)
      (show ((m, 0) : ℝ × ℝ).1 < -(7 / 4) by linarith)),
      planDet_comp_clock_neg (Q := cornerSag) (α := fun x : ℝ => (1 / 4 - x) / 4)
        (contDiff_cornerSag.differentiable (by simp) _)
        (((hasDerivAt_id' m).const_sub (1 / 4 : ℝ)).div_const 4).differentiableAt,
      (((hasDerivAt_id' m).const_sub (1 / 4 : ℝ)).div_const 4).deriv]
    exact mul_pos (by norm_num) (planDet_cornerSag_pos _)
  rcases lt_or_ge m 2 with h'' | h''
  · rw [planDet_congr (cornerZeroTwo_eventuallyEq_cross hs2
      (show -(23 / 4) < ((m, 0) : ℝ × ℝ).1 by linarith)
      (show ((m, 0) : ℝ × ℝ).1 < 23 / 4 by linarith)), planDet_cornerArc]
    exact div_pos (planDet_smoothingStrip_core_pos (Or.inr (by decide)) _) (by norm_num)
  rcases lt_or_ge m 20 with h3 | h3
  · rw [planDet_congr (cornerZeroTwo_eventuallyEq_finger hs2
      (show 7 / 4 < ((m, 0) : ℝ × ℝ).1 by linarith)
      (show ((m, 0) : ℝ × ℝ).1 < 255 / 4 by linarith)),
      planDet_comp_clock (Q := cornerFinger) (α := fun x : ℝ => (x + 1 / 4) / 4)
        (contDiff_cornerFinger.differentiable (by simp) _)
        (((hasDerivAt_id' m).add_const (1 / 4 : ℝ)).div_const 4).differentiableAt,
      (((hasDerivAt_id' m).add_const (1 / 4 : ℝ)).div_const 4).deriv]
    exact mul_pos (by norm_num) (planDet_cornerFinger_pos _)
  · rw [planDet_congr (cornerZeroTwo_eventuallyEq_north hs2
      (show 31 / 4 < ((m, 0) : ℝ × ℝ).1 by linarith)),
      planDet_comp_clock (Q := smoothingStrip (axis 2) (axis 1))
        (α := fun x : ℝ => (x - 815 / 4) / 80)
        ((contDiff_smoothingStrip _ _).differentiable (by simp) _)
        (((hasDerivAt_id' m).sub_const (815 / 4 : ℝ)).div_const 80).differentiableAt,
      (((hasDerivAt_id' m).sub_const (815 / 4 : ℝ)).div_const 80).deriv]
    exact mul_pos (by norm_num) (planDet_smoothingStrip_core_pos (Or.inr (by decide)) _)

/-- The strand with the clock of the cell is seen from above. -/
private theorem planDet_curlStrandTwo_core_pos (t : ℝ) :
    0 < deriv (fun τ => curlStrandTwo (τ, 0) 0) t * fderiv ℝ curlStrandTwo (t, 0) (0, 1) 1 -
      deriv (fun τ => curlStrandTwo (τ, 0) 1) t * fderiv ℝ curlStrandTwo (t, 0) (0, 1) 0 := by
  rw [← planDet_eq_deriv (contDiff_curlStrandTwo.differentiable (by simp) _)]
  have e : planDet curlStrandTwo (t, 0) =
      deriv (cornerClock 4 (1695 / 4)) t * planDet cornerZeroTwo (cornerClock 4 (1695 / 4) t, 0) :=
    planDet_comp_clock (contDiff_cornerZeroTwo.differentiable (by simp) _)
      ((contDiff_cornerClock _ _).differentiable (by simp) _)
  rw [e]
  exact mul_pos (deriv_clock_pos t) (planDet_cornerZeroTwo_core_pos _)

/-- The derivative of the plan of the second cell, in normal form, at the point of the plane
under a point of the core of the strand. -/
private theorem curlStrandTwo_normal {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) {q : ℝ × ℝ}
    (hq : curlPlanTwo q = (curlStrandTwo (t, 0) 0, curlStrandTwo (t, 0) 1)) :
    ∃ μ ν σ τ : ℝ, 0 < μ ∧ 0 < ν ∧ |σ| ≤ 1 ∧
      (cornerZeroTwo (cornerClock 4 (1695 / 4) t, 0) 0 < 59 / 20 → -1 < τ) ∧
      (cornerZeroTwo (cornerClock 4 (1695 / 4) t, 0) 1 < 59 / 20 → τ < 1) ∧
      (1 / 40 < cornerZeroTwo (cornerClock 4 (1695 / 4) t, 0) 1 -
        cornerZeroTwo (cornerClock 4 (1695 / 4) t, 0) 0 → σ = 1) ∧
      fderiv ℝ curlPlanTwo q (1, 0) = (μ * (σ - 1), μ * (σ + 1)) ∧
      fderiv ℝ curlPlanTwo q (0, 1) =
        (-(ν * (2 + (1 - σ) * τ)), -(ν * (2 - (1 + σ) * τ))) := by
  have hmem := curlStrandTwo_mem_curlCellTwo (t := t) (s := 0)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hq2⟩ := abs_snd_le_of_curlPlanTwo_eq hmem hq
  obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, -, c1, c2, c3, -, e10, e01⟩ := curlPlanTwo_fderiv hq2
  rw [hq] at c1 c2 c3
  exact ⟨μ, ν, σ, τ, hμ, hν, hσ, c1, c2, c3, e10, e01⟩

/-- **The second strand of the `0`-smoothing of the corner model is a curl strand of the second
cell**: in the coordinates of the cell it turns once to the left. -/
theorem exists_isCurlStrand_curlStrandTwo :
    ∃ τ₁ τ₂ : ℝ, IsCurlStrand curlPlanTwo curlHeight curlStrandTwo (1 / 25) τ₁ τ₂ := by
  have hmono := strictMono_cornerClock (lam := 4) (ρ := 1695 / 4) (by norm_num) clock_bound
  have himg := cornerClock_image (lam := 4) (ρ := 1695 / 4) (by norm_num) clock_bound
  obtain ⟨τ₁, hτ₁, e₁⟩ : (-4 : ℝ) ∈ cornerClock 4 (1695 / 4) '' Icc (-3 : ℝ) 3 := by
    rw [himg]
    constructor <;> norm_num
  obtain ⟨τ₂, hτ₂, e₂⟩ : (320 : ℝ) ∈ cornerClock 4 (1695 / 4) '' Icc (-3 : ℝ) 3 := by
    rw [himg]
    constructor <;> norm_num
  have c2 : cornerClock 4 (1695 / 4) 2 = 1679 / 4 := by
    rw [cornerClock_of_ge le_rfl]
    norm_num
  have cm2 : cornerClock 4 (1695 / 4) (-2) = -(1679 / 4) := by
    rw [cornerClock_of_le le_rfl]
    norm_num
  have l1 : -2 < τ₁ := hmono.lt_iff_lt.1 (by rw [cm2, e₁]; norm_num)
  have l12 : τ₁ < τ₂ := hmono.lt_iff_lt.1 (by rw [e₁, e₂]; norm_num)
  have l2 : τ₂ < 2 := hmono.lt_iff_lt.1 (by rw [c2, e₂]; norm_num)
  have hc := deriv_clock_pos
  refine ⟨τ₁, τ₂,
    { pos := by norm_num
      contDiff := contDiff_curlStrandTwo
      flat := fun t s h2 _ hs => curlStrandTwo_flat h2 hs
      mem := fun t ht s hs => curlStrandTwo_mem_curlCellTwo ht hs
      inj := fun t ht t' ht' s hs s' hs' h => curlStrandTwo_inj ht ht' hs hs' h
      injective_fderiv := fun t _ s hs => injective_fderiv_curlStrandTwo t (abs_le.2 hs)
      left := fun t _ => planDet_curlStrandTwo_core_pos t
      lt₁ := l1
      lt := l12
      lt₂ := l2
      sector₁ := ?_
      mid₁ := ?_
      sector₂ := ?_
      mid₂ := ?_
      sector₃ := ?_
      cross := fun t₁ h₁ t₂ h₂ h e0 e1 => curlStrandTwo_cross h₁ h₂ h e0 e1 }⟩
  · intro t ht q hq
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, -, -, -, e10, e01⟩ :=
      curlStrandTwo_normal ⟨ht.1, by linarith [ht.2]⟩ hq
    have hm : cornerClock 4 (1695 / 4) t ≤ -4 := by
      rw [← e₁]
      exact hmono.monotone ht.2
    rw [deriv_curlStrandTwo_core t 0, deriv_curlStrandTwo_core t 1]
    rcases lt_or_ge (cornerClock 4 (1695 / 4) t) (-20) with h | h
    · obtain ⟨hX, hY, hne⟩ := cornerZeroTwo_vel_east (lt_trans h (by norm_num))
      exact cornerHeading_of_nonpos hμ hν hσ e10 e01
        (mul_nonpos_of_nonneg_of_nonpos (hc t).le hX)
        (mul_nonpos_of_nonneg_of_nonpos (hc t).le hY)
        (hne.imp (mul_ne_zero (hc t).ne') (mul_ne_zero (hc t).ne'))
    · obtain ⟨hX, hY⟩ := cornerZeroTwo_vel_sag (lt_of_lt_of_le (by norm_num) h)
        (lt_of_le_of_lt hm (by norm_num))
      exact cornerHeading_of_nonpos hμ hν hσ e10 e01
        (mul_nonpos_of_nonneg_of_nonpos (hc t).le hX)
        (mul_nonpos_of_nonneg_of_nonpos (hc t).le hY.le)
        (Or.inr (mul_ne_zero (hc t).ne' hY.ne))
  · intro q hq
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, -, -, c3, e10, e01⟩ :=
      curlStrandTwo_normal ⟨l1.le, by linarith⟩ hq
    obtain ⟨hX, hY, p0, p1⟩ := cornerZeroTwo_vel_bottom (m := cornerClock 4 (1695 / 4) τ₁)
      (by rw [e₁]; norm_num) (by rw [e₁]; norm_num)
    have hσ1 : σ = 1 := c3 (by rw [p0, p1, e₁]; norm_num)
    rw [deriv_curlStrandTwo_core τ₁ 0, deriv_curlStrandTwo_core τ₁ 1,
      cornerHeading_of_eq_zero (by rw [hX, mul_zero]) hσ1 e01]
    have := mul_neg_of_pos_of_neg (hc τ₁) hY
    nlinarith
  · intro t ht q hq
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, c1, c2, c3, e10, e01⟩ :=
      curlStrandTwo_normal ⟨by linarith [ht.1], by linarith [ht.2]⟩ hq
    have hm1 : -4 ≤ cornerClock 4 (1695 / 4) t := by
      rw [← e₁]
      exact hmono.monotone ht.1
    rw [deriv_curlStrandTwo_core t 0, deriv_curlStrandTwo_core t 1]
    rcases lt_or_ge (cornerClock 4 (1695 / 4) t) (-2) with h | h
    · obtain ⟨hX, hY, p0, p1⟩ := cornerZeroTwo_vel_bottom (lt_of_lt_of_le (by norm_num) hm1)
        (lt_trans h (by norm_num))
      have hσ1 : σ = 1 := c3 (by rw [p0, p1]; linarith)
      rw [cornerHeading_of_eq_zero (by rw [hX, mul_zero]) hσ1 e01]
      have := mul_neg_of_pos_of_neg (hc t) hY
      exact Or.inl (by nlinarith)
    rcases lt_or_ge (cornerClock 4 (1695 / 4) t) 2 with h' | h'
    · obtain ⟨hX, hY, hne⟩ := cornerZeroTwo_vel_cross (lt_of_lt_of_le (by norm_num) h)
        (lt_trans h' (by norm_num))
      obtain ⟨b0, b1⟩ := cornerZeroTwo_cross_lt (m := cornerClock 4 (1695 / 4) t)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      exact Or.inl (cornerHeading_of_nonneg_of_nonpos hν hσ (c1 b0) (c2 b1) e01
        (mul_nonneg (hc t).le hX) (mul_nonpos_of_nonneg_of_nonpos (hc t).le hY)
        (hne.imp (mul_ne_zero (hc t).ne') (mul_ne_zero (hc t).ne'))).ne
    rcases lt_or_ge (cornerClock 4 (1695 / 4) t) 20 with h'' | h''
    · obtain ⟨hX, hY⟩ := cornerZeroTwo_vel_finger (lt_of_lt_of_le (by norm_num) h')
        (lt_trans h'' (by norm_num))
      exact cornerHeading_of_nonneg hμ hν hσ e10 e01 (mul_nonneg (hc t).le hX.le)
        (mul_nonneg (hc t).le hY) (Or.inl (mul_ne_zero (hc t).ne' hX.ne'))
    · obtain ⟨hX, hY, hne⟩ := cornerZeroTwo_vel_north (lt_of_lt_of_le (by norm_num) h'')
      exact cornerHeading_of_nonneg hμ hν hσ e10 e01 (mul_nonneg (hc t).le hX)
        (mul_nonneg (hc t).le hY) (hne.imp (mul_ne_zero (hc t).ne') (mul_ne_zero (hc t).ne'))
  · intro q hq
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, -, -, c3, e10, e01⟩ :=
      curlStrandTwo_normal ⟨by linarith, l2.le⟩ hq
    obtain ⟨hX, hY, p0, p1⟩ := cornerZeroTwo_vel_arm (m := cornerClock 4 (1695 / 4) τ₂)
      (by rw [e₂]; norm_num)
    have hσ1 : σ = 1 := c3 (by rw [p0, p1, e₂]; norm_num)
    rw [deriv_curlStrandTwo_core τ₂ 0, deriv_curlStrandTwo_core τ₂ 1,
      cornerHeading_of_eq_zero (by rw [hX, mul_zero]) hσ1 e01]
    have := mul_pos (hc τ₂) hY
    nlinarith
  · intro t ht q hq
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ, -, -, c3, e10, e01⟩ :=
      curlStrandTwo_normal ⟨by linarith [ht.1], ht.2⟩ hq
    have hm : 320 ≤ cornerClock 4 (1695 / 4) t := by
      rw [← e₂]
      exact hmono.monotone ht.1
    obtain ⟨hX, hY, p0, p1⟩ := cornerZeroTwo_vel_arm (lt_of_lt_of_le (by norm_num) hm)
    have hσ1 : σ = 1 := c3 (by rw [p0, p1]; linarith)
    rw [deriv_curlStrandTwo_core t 0, deriv_curlStrandTwo_core t 1,
      cornerHeading_of_eq_zero (by rw [hX, mul_zero]) hσ1 e01]
    have := mul_pos (hc t) hY
    exact Or.inl (by nlinarith)

end Skein.KCF
