import Canon.Lemmas.CobordismSingularities.ConeStrata
import Canon.Lemmas.Supplements.CobordismAction.GapDatum
import Canon.Lemmas.Supplements.CobordismAction.StraightStrand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flat discs with a strand and flat balls with a bead

The strand or bead of a standard cell lies in the middle of a flat disc or ball of dimension three,
whose time grows with the distance from the middle like that of the cone on its link.  Over the gaps
the picture is a translation, except that a strand without a bead has a constant height.

## Main definitions

* `Supplements.radialTime k`, `Supplements.radialPlace k`: the times and the positions.
* `Supplements.gapHeight`: the height of a strand that crosses a gap and then rests.
* `Supplements.flatDisc v`, `Supplements.flatBall e`: the disc and the ball with their
  pictures.
-/

open CobordismSingularities HigherBord HigherFusion
open scoped ContDiff

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {k d : Fin 3}

/-! ### The times -/

/-- The times that are constant before the direction `k`, grow in this direction with the distance
from the middle in the coordinates up to `k`, and are the later coordinates. -/
def radialTime (k : Fin 3) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) : Fin 3 → ℝ := fun d =>
  if d < k then 1 / 2 else if d = k then 1 / 2 + (∑ i ∈ Finset.Iic k, q.1 i ^ 2) / 32 else q.1 d

theorem radialTime_of_lt (h : d < k) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    radialTime k q d = 1 / 2 :=
  if_pos h

theorem radialTime_self (k : Fin 3) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    radialTime k q k = 1 / 2 + (∑ i ∈ Finset.Iic k, q.1 i ^ 2) / 32 :=
  (if_neg (lt_irrefl k)).trans (if_pos rfl)

theorem radialTime_of_gt (h : k < d) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    radialTime k q d = q.1 d :=
  (if_neg h.not_gt).trans (if_neg h.ne')

/-- The times of the disc. -/
theorem radialTime_one (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    radialTime 1 q = ![1 / 2, 1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2) / 32, q.1 2] := by
  funext d
  fin_cases d
  · rfl
  · exact (radialTime_self 1 q).trans (by
      rw [show Finset.Iic (1 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
      rfl)
  · rfl

/-- The times of the ball. -/
theorem radialTime_two (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    radialTime 2 q = ![1 / 2, 1 / 2, 1 / 2 + (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) / 32] := by
  funext d
  fin_cases d
  · rfl
  · rfl
  · exact (radialTime_self 2 q).trans (by
      rw [show Finset.Iic (2 : Fin 3) = Finset.univ by decide, Fin.sum_univ_three]
      rfl)

/-- The coordinates are smooth functions. -/
theorem hasFDerivAt_coordinate (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (i : Fin 3) :
    HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) => q.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 1 → ℝ))) q :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 1 → ℝ))).hasFDerivAt

/-- The times are smooth. -/
theorem contDiff_radialTime (k : Fin 3) : ContDiff ℝ ∞ (radialTime k) := by
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  refine contDiff_pi.2 fun d => ?_
  rcases lt_trichotomy d k with h | rfl | h
  · simp only [radialTime_of_lt h]
    exact contDiff_const
  · simp only [radialTime_self]
    exact contDiff_const.add ((ContDiff.sum fun i _ => (hi i).pow 2).div_const 32)
  · simp only [radialTime_of_gt h]
    exact hi d

/-- The derivative of the times in the direction `k`. -/
theorem fderiv_radialTime_self (k : Fin 3) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ (radialTime k) q (v, 0) k = (∑ i ∈ Finset.Iic k, q.1 i * v i) / 16 := by
  have h₁ := hasFDerivAt_pi'.1 ((contDiff_radialTime k).differentiable (by simp) q).hasFDerivAt k
  simp only [radialTime_self] at h₁
  have h₂ := ((HasFDerivAt.fun_sum (u := Finset.Iic k) fun i _ =>
    (hasFDerivAt_coordinate q i).pow 2).mul_const (32 : ℝ)⁻¹).const_add (1 / 2 : ℝ)
  refine (DFunLike.congr_fun (h₁.unique h₂) (v, 0)).trans ?_
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- The derivatives of the later times. -/
theorem fderiv_radialTime_of_gt (h : k < d) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (v : Fin 3 → ℝ) :
    fderiv ℝ (radialTime k) q (v, 0) d = v d := by
  have h₁ := hasFDerivAt_pi'.1 ((contDiff_radialTime k).differentiable (by simp) q).hasFDerivAt d
  simp only [radialTime_of_gt h] at h₁
  exact DFunLike.congr_fun (h₁.unique (hasFDerivAt_coordinate q d)) (v, 0)

/-- The points over the box of a cone are near the middle. -/
theorem sum_sq_lt_of_mem_box {q : (Fin 3 → ℝ) × ExtSimplex 0}
    (hq : flatTime (radialTime k) q ∈ boxFamily (coneIntervals 3 k)) :
    ∑ i ∈ Finset.Iic k, q.1 i ^ 2 < 16 ∧ ∀ i, k < i → 0 < q.1 i ∧ q.1 i < 1 := by
  have h : ∀ d, 0 < radialTime k (q.1, q.2.1) d ∧ radialTime k (q.1, q.2.1) d < 1 := fun d => by
    have h₁ := hq d
    rwa [(SingularityDatum.coneIntervals_span (n := 3) (k := k) d _).1,
      (SingularityDatum.coneIntervals_span (n := 3) (k := k) d _).2] at h₁
  refine ⟨?_, fun i hi => ?_⟩
  · have h₁ := (h k).2
    rw [radialTime_self] at h₁
    linarith
  · have h₁ := h i
    rwa [radialTime_of_gt hi] at h₁

/-- Points with a time up to the direction `k` in an interval are far from the middle. -/
theorem le_sum_sq_of_mem_interval {q : (Fin 3 → ℝ) × ExtSimplex 0} {i : Fin 3} (hi : i ≤ k) {j}
    (ha : (coneIntervals 3 k i).a j q.2 ≤ radialTime k (q.1, q.2.1) i)
    (hb : radialTime k (q.1, q.2.1) i ≤ (coneIntervals 3 k i).b j q.2) :
    i = k ∧ 8 ≤ ∑ i ∈ Finset.Iic k, q.1 i ^ 2 := by
  have h₀ : 0 ≤ ∑ i ∈ Finset.Iic k, q.1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hi.lt_or_eq with h | rfl
  · rw [radialTime_of_lt h] at ha hb
    rcases SingularityDatum.coneIntervals_outer (n := 3) hi j q.2 with h₁ | h₁ <;> linarith
  · rw [radialTime_self] at ha hb
    refine ⟨rfl, ?_⟩
    rcases SingularityDatum.coneIntervals_outer (n := 3) hi j q.2 with h₁ | h₁ <;> linarith

/-- The times of the flat disc or ball. -/
theorem isTimeMap_radialTime (k : Fin 3) :
    IsTimeMap (coneIntervals 3 k) (radialTime k) (Set.univ : Set (SpacePoint 0)) where
  smooth := contDiff_radialTime k
  isOpen := isOpen_univ
  isClosed _ _ _ := Set.mem_univ _
  bounded := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 4)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := sum_sq_lt_of_mem_box hq.2
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_four]
    intro i
    rw [Real.norm_eq_abs]
    rcases le_or_gt i k with h | h
    · have h₃ : q.1 i ^ 2 ≤ ∑ i ∈ Finset.Iic k, q.1 i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (q.1 i)) (Finset.mem_Iic.2 h)
      exact abs_le_of_sq_le_sq (by linarith) zero_le_four
    · rw [abs_of_pos (h₂ i h).1]
      linarith [(h₂ i h).2]
  cut i j q hq ha hb w := by
    rcases lt_or_ge k i with hi | hi
    · exact ⟨w, fun j' hj => fderiv_radialTime_of_gt (hi.trans_le hj) _ _⟩
    obtain ⟨rfl, h₁⟩ := le_sum_sq_of_mem_interval hi ha hb
    have h₂ : ∑ d ∈ Finset.Iic i, q.1 d ^ 2 ≠ 0 := by linarith
    refine ⟨fun d => if d ≤ i then q.1 d * (16 * w i / ∑ d ∈ Finset.Iic i, q.1 d ^ 2) else w d,
      fun d hd => ?_⟩
    rcases hd.lt_or_eq with h | rfl
    · rw [fderiv_radialTime_of_gt h, if_neg h.not_ge]
    · rw [fderiv_radialTime_self]
      have h₃ : ∀ d ∈ Finset.Iic i, (q.1 d * if d ≤ i then
          q.1 d * (16 * w i / ∑ d ∈ Finset.Iic i, q.1 d ^ 2) else w d) =
          q.1 d ^ 2 * (16 * w i / ∑ d ∈ Finset.Iic i, q.1 d ^ 2) := fun d hd => by
        rw [if_pos (Finset.mem_Iic.1 hd)]
        ring
      rw [Finset.sum_congr rfl h₃, ← Finset.sum_mul]
      field_simp

/-- The positions of the points: the coordinates up to the direction `k`, the others being times. -/
def radialPlace (k : Fin 3) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) : Fin 3 → ℝ := fun i =>
  if i ≤ k then q.1 i else 0

/-- The points read from their positions and times. -/
def radialRead (k : Fin 3) (e : Ambient 3 3 0) : Fin 3 → ℝ := fun i =>
  if i ≤ k then e.1 i else e.2.1 i

/-- The positions of the flat disc or ball. -/
theorem isPositionMap_radialPlace (k : Fin 3) : IsPositionMap (coneIntervals 3 k) (radialTime k)
    (Set.univ : Set (SpacePoint 0)) (radialPlace k) (radialRead k) where
  le := le_rfl
  smooth := contDiff_pi.2 fun i => by
    by_cases h : i ≤ k
    · simp only [radialPlace, if_pos h]
      exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
    · simp only [radialPlace, if_neg h]
      exact contDiff_const
  bounded := by
    obtain ⟨r, hr⟩ := (isTimeMap_radialTime k).bounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := 0) (r := r)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have h := mem_closedBall_zero_iff.1 (hr ⟨q, hq, rfl⟩)
    have h₀ := (norm_nonneg _).trans h
    rw [pi_norm_le_iff_of_nonneg h₀] at h
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h₀]
    intro i
    change ‖if i ≤ k then q.1 i else 0‖ ≤ r
    split_ifs
    · exact h i
    · exact norm_zero.trans_le h₀
  smooth_read := contDiff_pi.2 fun i => by
    by_cases h : i ≤ k
    · simp only [radialRead, if_pos h]
      exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
    · simp only [radialRead, if_neg h]
      exact (contDiff_apply ℝ ℝ i).comp contDiff_snd.fst
  read q _ := funext fun i => by
    by_cases h : i ≤ k
    · simp only [radialRead, radialPlace, if_pos h]
    · simp only [radialRead, if_neg h]
      exact radialTime_of_gt (not_le.1 h) _

/-! ### The height of a strand across a gap -/

/-- The slope of the height of a strand that crosses a gap and then rests. -/
def gapSlope (t : ℝ) : ℝ := Real.smoothTransition (4 - t ^ 2)

/-- The height of a strand that crosses a gap and then rests. -/
def gapHeight (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, gapSlope s

theorem contDiff_gapSlope : ContDiff ℝ ∞ gapSlope :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem hasDerivAt_gapHeight (t : ℝ) : HasDerivAt gapHeight (gapSlope t) t :=
  (contDiff_gapSlope.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem contDiff_gapHeight : ContDiff ℝ ∞ gapHeight :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_gapHeight t).differentiableAt,
    (funext fun t => (hasDerivAt_gapHeight t).deriv : deriv gapHeight = gapSlope) ▸
      contDiff_gapSlope⟩

/-- The slope is one over the gap. -/
theorem gapSlope_of_abs_le {t : ℝ} (h : |t| ≤ 1) : gapSlope t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(sq_le_one_iff_abs_le_one t).2 h])

/-- The strand rests away from the gap. -/
theorem gapSlope_of_four_le {t : ℝ} (h : 4 ≤ t ^ 2) : gapSlope t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_gapHeight (t : ℝ) : deriv gapHeight t = gapSlope t :=
  (hasDerivAt_gapHeight t).deriv

/-- Over the gap the height is the coordinate. -/
theorem gapHeight_of_abs_le {t : ℝ} (h : |t| ≤ 1) : gapHeight t = t := by
  rw [gapHeight, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
  · simp
  · have h₁ := Set.abs_sub_left_of_mem_uIcc hs
    rw [sub_zero, sub_zero] at h₁
    exact gapSlope_of_abs_le (h₁.trans h)

/-- The slope lies between zero and one. -/
theorem gapSlope_mem (t : ℝ) : 0 ≤ gapSlope t ∧ gapSlope t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The height does not decrease. -/
theorem monotone_gapHeight : Monotone gapHeight :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_gapHeight t).differentiableAt) fun t =>
    (deriv_gapHeight t).symm ▸ (gapSlope_mem t).1

/-- The strand keeps between two intervals. -/
theorem abs_gapHeight_le (t : ℝ) : |gapHeight t| ≤ 2 := by
  have hd : Differentiable ℝ gapHeight := fun t => (hasDerivAt_gapHeight t).differentiableAt
  have h₁ := (convex_Icc (0 : ℝ) 2).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (C := 1) fun t _ => (deriv_gapHeight t).symm ▸ (gapSlope_mem t).2
  have h₂ := (convex_Icc (-2 : ℝ) 0).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (C := 1) fun t _ => (deriv_gapHeight t).symm ▸ (gapSlope_mem t).2
  have h₃ := (convex_Ici (2 : ℝ)).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (C := 0) fun t ht => by
      rw [interior_Ici] at ht
      exact (deriv_gapHeight t).trans_le (gapSlope_of_four_le (by nlinarith [Set.mem_Ioi.1 ht])).le
  have h₄ := (convex_Iic (-2 : ℝ)).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (C := 0) fun t ht => by
      rw [interior_Iic] at ht
      exact (deriv_gapHeight t).trans_le (gapSlope_of_four_le (by nlinarith [Set.mem_Iio.1 ht])).le
  have h₀ : gapHeight 0 = 0 := gapHeight_of_abs_le (by norm_num)
  have h₅ := h₁ 0 (by simp) 2 (by simp) zero_le_two
  have h₆ := h₂ (-2) (by simp) 0 (by simp) (by norm_num)
  refine abs_le.2 ⟨?_, ?_⟩
  · rcases le_total t (-2) with h | h
    · have := h₄ t h (-2) (Set.mem_Iic.2 le_rfl) h
      linarith
    · have := monotone_gapHeight h
      linarith
  · rcases le_total t 2 with h | h
    · have := monotone_gapHeight h
      linarith
    · have := h₃ 2 (Set.mem_Ici.2 le_rfl) t h h
      linarith

/-- Away from the gap the height is in one of the intervals next to it. -/
theorem one_le_abs_gapHeight {t : ℝ} (h : 1 ≤ |t|) : 1 ≤ |gapHeight t| := by
  rcases le_abs.1 h with h | h
  · have h₁ := monotone_gapHeight h
    rw [gapHeight_of_abs_le (by norm_num)] at h₁
    exact h₁.trans (le_abs_self _)
  · have h₁ := monotone_gapHeight (show t ≤ -1 by linarith)
    rw [gapHeight_of_abs_le (t := -1) (by norm_num)] at h₁
    exact (show (1 : ℝ) ≤ -gapHeight t by linarith).trans (neg_le_abs _)

/-! ### The disc and the ball -/

/-- The functions that move a flat disc or ball to the gap `(a, b)`, with the height `χ`. -/
def gapCoord (a b : ℕ) (χ : ℝ → ℝ) : Fin 3 → ℝ × (Fin 1 → ℝ) → ℝ :=
  ![fun p => 4 * a + p.1, fun p => 4 * b + p.1, fun p => χ p.1]

section Coordinates

variable {a b : ℕ} {χ : ℝ → ℝ}

/-- The functions are smooth. -/
theorem contDiff_gapCoord (h : ContDiff ℝ ∞ χ) (i : Fin 3) : ContDiff ℝ ∞ (gapCoord a b χ i) := by
  fin_cases i
  exacts [contDiff_const.add contDiff_fst, contDiff_const.add contDiff_fst, h.comp contDiff_fst]

/-- The slopes of the functions. -/
theorem coordinateSlope_gapCoord (h : ContDiff ℝ ∞ χ) (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    coordinateSlope (gapCoord a b χ) q = ![1, 1, deriv χ (q.1 2)] := by
  have h₁ : ∀ (t : ℝ) (p : ℝ × (Fin 1 → ℝ)),
      fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) => t + p.1) p (1, 0) = 1 := fun t p => by
    rw [(hasFDerivAt_fst.const_add t).fderiv]
    rfl
  funext i
  fin_cases i
  · exact h₁ _ _
  · exact h₁ _ _
  · have h₂ : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) => χ p.1) _ (q.1 2, q.2) :=
      ((h.differentiable (by simp)) (q.1 2)).hasFDerivAt.comp (q.1 2, q.2) hasFDerivAt_fst
    exact (DFunLike.congr_fun h₂.fderiv (1, 0)).trans (fderiv_apply_one_eq_deriv)

/-- The functions give a flat disc or ball a picture when the height does not decrease and rests
over intervals, as it does where the last time meets an interval. -/
theorem isStraightPicture_cone {a b : ℕ} {χ : ℝ → ℝ} (hk : k ≠ 0) (ha : a < len 0) (hb : b < len 1)
    (hχ : ContDiff ℝ ∞ χ)
    (hmem : ∀ t, (k = 1 → 0 < t ∧ t < 1) → -3 < χ t ∧ χ t < 4 * (len 2 : ℝ) - 1)
    (hnonneg : ∀ t, 0 ≤ deriv χ t) (hrest : ∀ t, deriv χ t = 0 → InStandard (len 2) (χ t))
    (hcut : ∀ t, (k = 1 → 0 < t ∧ t < 1) → (k = 2 → 4 ≤ t ^ 2) →
      InStandard (len 2) (χ t) ∧ (k = 2 → deriv χ t = 0)) :
    IsStraightPicture (Cell.standard len) ⟨fun _ => 0, monotone_const⟩ (coneIntervals 3 k)
      (radialTime k) Set.univ (gapCoord a b χ) (gapTube a b (gapCoord a b χ)) := by
  have hslope := coordinateSlope_gapCoord (a := a) (b := b) hχ
  have hheight : ∀ q ∈ timeDomain (coneIntervals 3 k) (radialTime k) Set.univ,
      k = 1 → 0 < q.1 2 ∧ q.1 2 < 1 := fun q hq h =>
    (sum_sq_lt_of_mem_box hq.2).2 2 (h ▸ by decide)
  have hsum : ∀ q : (Fin 3 → ℝ) × ExtSimplex 0, q ∈ gapTube a b (gapCoord a b χ) →
      q.1 0 ^ 2 < 1 ∧ q.1 1 ^ 2 < 1 := fun q hq => by
    obtain ⟨h₀, h₁⟩ := hq
    have e₀ : gapCoord a b χ 0 (q.1 0, q.2.1) - 4 * a = q.1 0 := add_sub_cancel_left _ _
    have e₁ : gapCoord a b χ 1 (q.1 1, q.2.1) - 4 * b = q.1 1 := add_sub_cancel_left _ _
    rw [e₀] at h₀
    rw [e₁] at h₁
    exact ⟨(sq_lt_one_iff_abs_lt_one _).2 h₀, (sq_lt_one_iff_abs_lt_one _).2 h₁⟩
  refine isStraightPicture_gap _ ha hb (contDiff_gapCoord hχ) (fun q _ i hi => ?_)
    (fun q hq => hmem _ (hheight q hq))
    (fun q _ => (hnonneg _).trans_eq (congrFun (hslope (q.1, q.2.1)) 2).symm)
    (fun q _ h => hrest _ ((congrFun (hslope (q.1, q.2.1)) 2).symm.trans h))
    (fun q hq i hi j h => ?_) fun q hq j h₁ h₂ => ?_
  · rw [hslope]
    fin_cases i
    exacts [one_pos, one_pos, absurd rfl hi]
  · obtain ⟨h₀, h₁⟩ := hsum q hq.2
    have hik : i ≤ k := by omega
    obtain ⟨rfl, h₂⟩ := le_sum_sq_of_mem_interval hik h.1 h.2
    obtain rfl : i = 1 := by omega
    rw [show Finset.Iic (1 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)] at h₂
    linarith
  · obtain ⟨h₃, h₄⟩ := hsum q hq.2
    have hd : ∀ t : ℝ, fderiv ℝ (gapCoord a b χ 2) (t, q.2.1) (1, 0) = deriv χ t := fun t =>
      congrFun (hslope (fun _ => t, q.2.1)) 2
    rw [hd]
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · have h₅ := fun v => fderiv_radialTime_of_gt (by decide : (1 : Fin 3) < 2) (q.1, q.2.1) v
      refine ⟨(hcut _ (hheight q hq.1) (absurd · (by decide))).1, fun v hv => ?_, ?_⟩
      · rw [(h₅ v).symm.trans hv, mul_zero]
      · rw [h₅, Pi.single_eq_same]
        exact one_ne_zero
    · have h₅ := (le_sum_sq_of_mem_interval le_rfl h₁ h₂).2
      have e : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
      rw [e, Fin.sum_univ_three] at h₅
      obtain ⟨h₆, h₇⟩ := hcut (q.1 2) (absurd · (by decide)) fun _ => by linarith
      refine ⟨h₆, fun v _ => by rw [h₇ rfl, zero_mul], ?_⟩
      rw [fderiv_radialTime_self, e, Fin.sum_univ_three]
      simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
      intro h
      have : q.1 2 = 0 := by linarith
      rw [this] at h₅
      linarith

end Coordinates

/-- A flat disc or ball with a picture that moves it to a gap. -/
def flatCone (k : Fin 3) {φ : Fin 3 → ℝ × (Fin 1 → ℝ) → ℝ} {U : Set (SpacePoint 0)}
    (h : IsStraightPicture (Cell.standard len) ⟨fun _ => 0, monotone_const⟩ (coneIntervals 3 k)
      (radialTime k) Set.univ φ U) :
    FlatTuple (Cell.standard len) 1 (fun d => (morphismIndex 3 (k + 1) d).len) 0 3 where
  op := ⟨fun _ => 0, monotone_const⟩
  I := coneIntervals 3 k
  time := radialTime k
  place := radialPlace k
  read := radialRead k
  coord := φ
  tube := U
  part _ := Set.univ
  isOpen_part _ := isOpen_univ
  disjoint := Subsingleton.pairwise
  isTimeMap := by
    rw [Set.iUnion_const]
    exact isTimeMap_radialTime k
  isPositionMap := by
    rw [Set.iUnion_const]
    exact isPositionMap_radialPlace k
  isStraightPicture := by
    rw [Set.iUnion_const]
    exact h

/-- A strand that rests next to a gap is over an interval. -/
theorem inStandard_gapHeight {n : ℕ} (j : Fin n) {t : ℝ} (h : gapSlope t = 0) :
    InStandard n (4 * j + gapHeight t) := by
  have h₁ : 1 ≤ |t| := not_lt.1 fun h₂ => one_ne_zero ((gapSlope_of_abs_le h₂.le).symm.trans h)
  obtain ⟨h₂, h₃⟩ := abs_le.1 (abs_gapHeight_le t)
  rcases le_abs.1 (one_le_abs_gapHeight h₁) with h₄ | h₄
  · refine ⟨j.succ, ?_, ?_⟩ <;> rw [Fin.val_succ] <;> push_cast <;> linarith
  · refine ⟨j.castSucc, ?_, ?_⟩ <;> rw [Fin.val_castSucc] <;> linarith

/-- The flat disc with the strand `v` in its middle. -/
def flatDisc (v : GapStrand len) :
    FlatTuple (Cell.standard len) 1 (fun d => (morphismIndex 3 2 d).len) 0 3 :=
  have h : InStandard (len 2) (4 * v.2 - 2) := ⟨v.2, by linarith, by linarith⟩
  flatCone 1 (isStraightPicture_cone (χ := fun _ => 4 * v.2 - 2) (by decide) v.1.1.2 v.1.2.2
    contDiff_const
    (fun _ _ => by
      have h₁ : ((v.2 : ℕ) : ℝ) ≤ len 2 := by exact_mod_cast Nat.lt_succ_iff.1 v.2.2
      have h₂ : (0 : ℝ) ≤ ((v.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith)
    (fun t => (deriv_const t _).ge) (fun _ _ => h) fun _ _ _ => ⟨h, (absurd · (by decide))⟩)

/-- The flat ball with the bead `e` in its middle. -/
def flatBall (e : GapBead len) :
    FlatTuple (Cell.standard len) 1 (fun d => (morphismIndex 3 3 d).len) 0 3 :=
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => 4 * (e.2 : ℝ) + gapHeight t) t = gapSlope t := fun t =>
    ((hasDerivAt_gapHeight t).const_add _).deriv
  flatCone 2 (isStraightPicture_cone (χ := fun t => 4 * e.2 + gapHeight t) (by decide) e.1.1.2
    e.1.2.2 (contDiff_const.add contDiff_gapHeight)
    (fun t _ => by
      have h₁ : ((e.2 : ℕ) : ℝ) + 1 ≤ len 2 := by exact_mod_cast e.2.2
      have h₂ : (0 : ℝ) ≤ ((e.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      obtain ⟨h₃, h₄⟩ := abs_le.1 (abs_gapHeight_le t)
      constructor <;> linarith)
    (fun t => (hd t).symm ▸ (gapSlope_mem t).1)
    (fun t ht => inStandard_gapHeight e.2 ((hd t).symm.trans ht))
    fun t _ ht => ⟨inStandard_gapHeight e.2 (gapSlope_of_four_le (ht rfl)), fun _ =>
      (hd t).trans (gapSlope_of_four_le (ht rfl))⟩)

end Supplements
