/-
The value bent by a swept row.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftLoop

/-!
# Sliding the loop and the lines to a swept row

The first parts of the loop and of the lines are slid sideways to the places of a row swept over
the top of its coupon.  The pictures on the way are good, so the swept picture gives the value of
the resolved drawing.

## Main definitions

* `Skein.SLnCounit.sweptTrack`: the slid loop seen from the vertex.

## Main results

* `Skein.SLnCounit.eq_of_sweptTrack_eq`: the slid loop does not meet itself.
* `Skein.SLnCounit.IsSweptRow.isGood_sweptPicture`: the swept pictures are good.
* `Skein.SLnCounit.bentVal_sweptPicture`: the value bent by a swept picture.
-/

open CategoryTheory Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The loop slid by `t` to the swept row, at the time `u` from its start. -/
def sweptTrack (t u : ℝ) : ℝ × ℝ :=
  ((1 - t) * (loopPoint u).1 + t * loopTrack u, (loopPoint u).2)

/-- Closed ends of a smooth step are flat. -/
theorem deriv_smoothStep_of_notMem {a b u : ℝ} (hab : a < b) (h : u ∉ Ioo a b) :
    deriv (smoothStep a b) u = 0 := by
  rcases le_or_gt u a with hu | hu
  · have hmin : IsLocalMin (smoothStep a b) u := Filter.Eventually.of_forall fun v => by
      rw [smoothStep_of_le hab hu]
      exact smoothStep_nonneg _ _ _
    exact hmin.deriv_eq_zero
  · have hb : b ≤ u := not_lt.1 fun hb => h ⟨hu, hb⟩
    have hmax : IsLocalMax (smoothStep a b) u := Filter.Eventually.of_forall fun v => by
      rw [smoothStep_of_ge hab hb]
      exact smoothStep_le_one _ _ _
    exact hmax.deriv_eq_zero

/-- A smooth step increases strictly between its ends. -/
theorem strictMonoOn_smoothStep {a b : ℝ} (hab : a < b) :
    StrictMonoOn (smoothStep a b) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) (contDiff_smoothStep a b).continuous.continuousOn
    fun u hu => deriv_smoothStep_pos hab (by simpa using hu)

/-- The track of the swept leg is smooth. -/
theorem contDiff_loopTrack : ContDiff ℝ ∞ loopTrack := by
  have h1 : ContDiff ℝ ∞ cupStep := contDiff_smoothStep _ _
  have h2 : ContDiff ℝ ∞ capStep := contDiff_smoothStep _ _
  have := contDiff_smoothStep
  simp only [show loopTrack = fun u => 1 / 32 + 1 / 32 * smoothStep (1 / 144) (2 / 144) u -
    1 / 16 * smoothStep (2 / 48) (3 / 48) u + 1 / 4 * cupStep u -
    1 / 8 * smoothStep (3 / 4) (19 / 24) u - 1 / 2 * capStep u -
    1 / 8 * smoothStep (62 / 48) (63 / 48) u from rfl]
  fun_prop

/-- The slid loop is smooth. -/
theorem contDiff_sweptTrack (t : ℝ) : ContDiff ℝ ∞ (sweptTrack t) :=
  ((contDiff_const.mul contDiff_loopPoint.fst).add
    (contDiff_const.mul contDiff_loopTrack)).prodMk contDiff_loopPoint.snd

/-- The slide of the loop is smooth. -/
theorem contDiff_loopShift : ContDiff ℝ ∞ loopShift :=
  (contDiff_loopTrack.comp (contDiff_id.add contDiff_const)).sub
    (contDiff_loopPoint.fst.comp (contDiff_id.add contDiff_const))

/-- The slide of a line is smooth. -/
theorem contDiff_sweepSlide (b g : ℝ) : ContDiff ℝ ∞ (sweepSlide b g) :=
  (contDiff_const.mul ((contDiff_smoothStep _ _).comp (contDiff_const.sub contDiff_id))).add
    (contDiff_const.mul ((contDiff_smoothStep _ _).comp (contDiff_const.sub contDiff_id)))

/-- The track before the loop turns up. -/
theorem loopTrack_of_le {u : ℝ} (h : u ≤ 3 / 4) :
    loopTrack u = 1 / 32 + 1 / 32 * smoothStep (1 / 144) (2 / 144) u -
      1 / 16 * smoothStep (2 / 48) (3 / 48) u + 1 / 4 * cupStep u := by
  simp [loopTrack, capStep, smoothStep_of_le (show (3 / 4 : ℝ) < 19 / 24 by norm_num) h,
    smoothStep_of_le (show (11 / 12 : ℝ) < 1 by norm_num) (show u ≤ 11 / 12 by linarith),
    smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (show u ≤ 62 / 48 by linarith)]

/-- The track from the middle of the way up to the end. -/
theorem loopTrack_of_ge {u : ℝ} (h : 5 / 12 ≤ u) :
    loopTrack u = 1 / 4 - 1 / 8 * smoothStep (3 / 4) (19 / 24) u - 1 / 2 * capStep u -
      1 / 8 * smoothStep (62 / 48) (63 / 48) u := by
  rw [loopTrack, show cupStep u = 1 from smoothStep_of_ge (by norm_num) h,
    smoothStep_of_ge (show (1 / 144 : ℝ) < 2 / 144 by norm_num) (show 2 / 144 ≤ u by linarith),
    smoothStep_of_ge (show (2 / 48 : ℝ) < 3 / 48 by norm_num) (show 3 / 48 ≤ u by linarith)]
  ring

variable {t : ℝ}

/-- **The five parts of the slid loop.** -/
theorem sweptTrack_cases (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    (u ≤ 1 / 4 ∧ (sweptTrack t u).2 = -(7 / 60) - u ∧
        (sweptTrack t u).1 ∈ Icc (0 : ℝ) (1 / 16)) ∨
      (u ∈ Ioo (1 / 4 : ℝ) (5 / 12) ∧ (sweptTrack t u).2 < -(11 / 30) ∧
        (sweptTrack t u).1 = (1 / 2 - t / 4) * cupStep u ∧
        (sweptTrack t u).1 ∈ Icc (0 : ℝ) (1 / 2)) ∨
      (u ∈ Icc (5 / 12 : ℝ) (11 / 12) ∧ (sweptTrack t u).2 = u - 47 / 60 ∧
        (sweptTrack t u).1 ∈ Icc (1 / 8 : ℝ) (1 / 2)) ∨
      (u ∈ Ioo (11 / 12 : ℝ) 1 ∧ 2 / 15 < (sweptTrack t u).2 ∧
        (sweptTrack t u).1 = 1 / 2 - 3 * t / 8 - (1 - t / 2) * capStep u ∧
        (sweptTrack t u).1 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) ∨
      (1 ≤ u ∧ (sweptTrack t u).2 = 17 / 15 - u ∧
        (sweptTrack t u).1 ∈ Icc (-1 / 2 : ℝ) (-3 / 8) ∧
        (sweptTrack t u).1 ≤ -1 / 2 + t / 8) := by
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  rcases le_or_gt u (1 / 4) with h | h
  · left
    have hX : loopTrack u ∈ Icc (0 : ℝ) (1 / 16) := by
      rw [loopTrack_of_le (by linarith), show cupStep u = 0 from smoothStep_of_le (by norm_num) h]
      have a0 := smoothStep_nonneg (1 / 144) (2 / 144) u
      have a1 := smoothStep_le_one (1 / 144) (2 / 144) u
      have b0 := smoothStep_nonneg (2 / 48) (3 / 48) u
      have b1 := smoothStep_le_one (2 / 48) (3 / 48) u
      rcases le_or_gt u (2 / 144) with h' | h'
      · rw [smoothStep_of_le (show (2 / 48 : ℝ) < 3 / 48 by norm_num) (by linarith)]
        constructor <;> linarith
      · rw [smoothStep_of_ge (show (1 / 144 : ℝ) < 2 / 144 by norm_num) h'.le]
        constructor <;> linarith
    refine ⟨h, ?_, ?_⟩ <;> simp only [sweptTrack, loopPoint_of_le h]
    constructor <;> nlinarith [hX.1, hX.2, mul_nonneg t0 hX.1, ht.2]
  rcases lt_or_ge u (5 / 12) with h2 | h2
  · right; left
    have e : loopTrack u = 1 / 4 * cupStep u := by
      rw [loopTrack_of_le (by linarith),
        smoothStep_of_ge (show (1 / 144 : ℝ) < 2 / 144 by norm_num) (by linarith),
        smoothStep_of_ge (show (2 / 48 : ℝ) < 3 / 48 by norm_num) (by linarith)]
      ring
    have hX : (sweptTrack t u).1 = (1 / 2 - t / 4) * cupStep u := by
      simp only [sweptTrack, e, loopPoint,
        show capStep u = 0 from smoothStep_of_le (by norm_num) (by linarith)]
      ring
    refine ⟨⟨h, h2⟩, loopPoint_snd_lt ⟨h, h2⟩, hX, ?_⟩
    have c0 : 0 ≤ cupStep u := smoothStep_nonneg _ _ _
    have c1 : cupStep u ≤ 1 := smoothStep_le_one _ _ _
    rw [hX]
    constructor
    · exact mul_nonneg (by linarith [ht.2]) c0
    · nlinarith
  rcases le_or_gt u (11 / 12) with h3 | h3
  · right; right; left
    have hX : loopTrack u ∈ Icc (1 / 8 : ℝ) (1 / 4) := by
      rw [loopTrack_of_ge h2,
        show capStep u = 0 from smoothStep_of_le (by norm_num) h3,
        smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (show u ≤ 62 / 48 by linarith)]
      constructor <;>
        linarith [smoothStep_nonneg (3 / 4) (19 / 24) u, smoothStep_le_one (3 / 4) (19 / 24) u]
    refine ⟨⟨h2, h3⟩, ?_, ?_⟩ <;> simp only [sweptTrack, loopPoint_of_mem h2 h3]
    constructor <;> nlinarith [hX.1, hX.2]
  rcases lt_or_ge u 1 with h4 | h4
  · right; right; right; left
    have hX : (sweptTrack t u).1 = 1 / 2 - 3 * t / 8 - (1 - t / 2) * capStep u := by
      simp only [sweptTrack, loopPoint, loopTrack_of_ge h2,
        show cupStep u = 1 from smoothStep_of_ge (by norm_num) h2,
        smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (show 19 / 24 ≤ u by linarith),
        smoothStep_of_le (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (show u ≤ 62 / 48 by linarith)]
      ring
    refine ⟨⟨h3, h4⟩, lt_loopPoint_snd ⟨h3, h4⟩, hX, ?_⟩
    have c0 : 0 ≤ capStep u := smoothStep_nonneg _ _ _
    have c1 : capStep u ≤ 1 := smoothStep_le_one _ _ _
    rw [hX]
    constructor <;> nlinarith
  · right; right; right; right
    have hX : loopTrack u ∈ Icc (-1 / 2 : ℝ) (-3 / 8) := by
      rw [loopTrack_of_ge h2, show capStep u = 1 from smoothStep_of_ge (by norm_num) h4,
        smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (show 19 / 24 ≤ u by linarith)]
      constructor <;>
        linarith [smoothStep_nonneg (62 / 48) (63 / 48) u, smoothStep_le_one (62 / 48) (63 / 48) u]
    refine ⟨h4, ?_, ?_, ?_⟩ <;> simp only [sweptTrack, loopPoint_of_ge h4]
    · constructor <;> nlinarith [hX.1, hX.2]
    · nlinarith [hX.2]

/-- **The slid loop does not meet itself.** -/
theorem eq_of_sweptTrack_eq (ht : t ∈ Icc (0 : ℝ) 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : sweptTrack t u = sweptTrack t v) : u = v := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  rcases sweptTrack_cases ht u with h | h | h | h | h <;>
    rcases sweptTrack_cases ht v with h' | h' | h' | h' | h'
  case inr.inl.inr.inl =>
    rw [h.2.2.1, h'.2.2.1] at e1
    exact (strictMonoOn_smoothStep (show (1 / 4 : ℝ) < 5 / 12 by norm_num)).injOn
      (Ioo_subset_Icc_self h.1) (Ioo_subset_Icc_self h'.1)
      (mul_left_cancel₀ (by linarith [ht.2]) e1)
  case inr.inr.inr.inl.inr.inr.inr.inl =>
    rw [h.2.2.1, h'.2.2.1, sub_right_inj] at e1
    exact (strictMonoOn_smoothStep (show (11 / 12 : ℝ) < 1 by norm_num)).injOn
      (Ioo_subset_Icc_self h.1) (Ioo_subset_Icc_self h'.1)
      (mul_left_cancel₀ (by linarith [ht.2]) e1)
  all_goals simp only [mem_Icc, mem_Ioo] at h h'; linarith

/-- The velocity of the slid loop does not vanish. -/
theorem deriv_sweptTrack_ne_zero (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    deriv (sweptTrack t) u ≠ 0 := by
  set d := deriv (fun u => (1 - t) * (loopPoint u).1 + t * loopTrack u) u
  have hd : HasDerivAt (fun u => (1 - t) * (loopPoint u).1 + t * loopTrack u) d u :=
    (((contDiff_const.mul contDiff_loopPoint.fst).add
      (contDiff_const.mul contDiff_loopTrack)).differentiable (by simp) u).hasDerivAt
  have hY : HasDerivAt (fun u => (loopPoint u).2) _ u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_loopPoint u)
  simp only [ContinuousLinearMap.coe_snd'] at hY
  rw [show deriv (sweptTrack t) u = _ from (hd.prodMk hY).deriv]
  intro h0
  obtain ⟨h1, h2⟩ := Prod.mk.inj h0
  by_cases hcup : u ∈ Ioo (1 / 4 : ℝ) (5 / 12)
  · have hev : (fun u => (1 - t) * (loopPoint u).1 + t * loopTrack u) =ᶠ[𝓝 u]
        fun u => (1 / 2 - t / 4) * cupStep u := by
      filter_upwards [Ioo_mem_nhds hcup.1 hcup.2] with v hv
      rcases sweptTrack_cases ht v with h | h | h | h | h
      case inr.inl => exact h.2.2.1
      all_goals exfalso; simp only [mem_Icc, mem_Ioo] at h hv; linarith
    have hc : HasDerivAt (fun u => (1 / 2 - t / 4) * cupStep u)
        ((1 / 2 - t / 4) * deriv cupStep u) u :=
      (((contDiff_smoothStep (1 / 4) (5 / 12)).differentiable (by simp) u).hasDerivAt).const_mul _
    have : d = (1 / 2 - t / 4) * deriv cupStep u := hev.deriv_eq.trans hc.deriv
    rw [this] at h1
    have := deriv_smoothStep_pos (show (1 / 4 : ℝ) < 5 / 12 by norm_num) hcup
    exact absurd h1 (mul_ne_zero (by linarith [ht.2]) this.ne')
  by_cases hcap : u ∈ Ioo (11 / 12 : ℝ) 1
  · have hev : (fun u => (1 - t) * (loopPoint u).1 + t * loopTrack u) =ᶠ[𝓝 u]
        fun u => 1 / 2 - 3 * t / 8 - (1 - t / 2) * capStep u := by
      filter_upwards [Ioo_mem_nhds hcap.1 hcap.2] with v hv
      rcases sweptTrack_cases ht v with h | h | h | h | h
      case inr.inr.inr.inl => exact h.2.2.1
      all_goals exfalso; simp only [mem_Icc, mem_Ioo] at h hv; linarith
    have hc : HasDerivAt (fun u => 1 / 2 - 3 * t / 8 - (1 - t / 2) * capStep u)
        (-((1 - t / 2) * deriv capStep u)) u :=
      ((((contDiff_smoothStep (11 / 12) 1).differentiable (by simp) u).hasDerivAt).const_mul
        _).const_sub _
    have : d = -((1 - t / 2) * deriv capStep u) := hev.deriv_eq.trans hc.deriv
    rw [this] at h1
    have := deriv_smoothStep_pos (show (11 / 12 : ℝ) < 1 by norm_num) hcap
    exact absurd (neg_eq_zero.1 h1) (mul_ne_zero (by linarith [ht.2]) this.ne')
  · rw [show deriv cupStep u = 0 from deriv_smoothStep_of_notMem (by norm_num) hcup,
      show deriv capStep u = 0 from deriv_smoothStep_of_notMem (by norm_num) hcap] at h2
    rcases le_or_gt u (1 / 4) with a | a
    · rw [show cupStep u = 0 from smoothStep_of_le (by norm_num) a,
        show capStep u = 0 from smoothStep_of_le (by norm_num) (by linarith)] at h2
      norm_num at h2
    rw [show cupStep u = 1 from
      smoothStep_of_ge (by norm_num) (not_lt.1 fun b => hcup ⟨a, b⟩)] at h2
    rcases le_or_gt u (11 / 12) with b | b
    · rw [show capStep u = 0 from smoothStep_of_le (by norm_num) b] at h2
      norm_num at h2
    · rw [show capStep u = 1 from
        smoothStep_of_ge (by norm_num) (not_lt.1 fun c => hcap ⟨b, c⟩)] at h2
      norm_num at h2

/-- The slide of a line is over from the time `6/5` on. -/
theorem sweepSlide_of_ge (b g : ℝ) {s : ℝ} (h : 6 / 5 ≤ s) : sweepSlide b g s = 0 := by
  simp [sweepSlide, smoothStep_of_le (show (25 / 48 : ℝ) < 26 / 48 by norm_num)
    (show 17 / 10 - s ≤ 25 / 48 by linarith), smoothStep_of_le
    (show (82 / 144 : ℝ) < 83 / 144 by norm_num) (show 17 / 10 - s ≤ 82 / 144 by linarith)]

/-- The slide of the loop is over from the time `6/5` on. -/
theorem loopShift_of_ge {s : ℝ} (h : 6 / 5 ≤ s) : loopShift s = 0 := by
  rw [loopShift, loopTrack_of_ge (by linarith),
    show capStep (s + 2 / 15) = 1 from smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_ge (show (3 / 4 : ℝ) < 19 / 24 by norm_num) (by linarith),
    smoothStep_of_ge (show (62 / 48 : ℝ) < 63 / 48 by norm_num) (by linarith),
    loopPoint_of_ge (by linarith)]
  norm_num

variable {m : ℕ}

namespace IsSweptRow

variable {y g : Fin m → ℝ} (hy : IsSweptRow y g)
include hy

/-- Between the times `21/20` and `2` the lines run straight down. -/
theorem loopPicture_curve_castSucc (θ : Fin (m + 1) → ℝ) (k : Fin m) {s : ℝ} (h1 : 21 / 20 ≤ s)
    (h2 : s ≤ 2) : (loopPicture θ y 1 1).curve k.castSucc s = (rowCoord (y k), 1 - s) := by
  have hX1 : |rowCoord (y k)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hy.rowCoord_mem k).1], by linarith [(hy.rowCoord_mem k).2]⟩
  have hR : lineRadius (rowCoord (y k)) s ≤ 4 := by
    rw [lineRadius_of_le h2]
    linarith [sqrt_le_of_one_le hX1 (show (1 : ℝ) ≤ s by linarith)]
  simp [loopPicture, lineMix, turnTo_of_le _ _ hR, polarPoint_line h1 h2]

omit hy in
/-- Up to the time `2` the last leg runs along the loop. -/
theorem loopPicture_curve_last (θ : Fin (m + 1) → ℝ) (y : Fin m → ℝ) {s : ℝ}
    (hs : s ∈ Icc (-2 / 15 : ℝ) 2) :
    (loopPicture θ y 1 1).curve (Fin.last m) s = loopPoint (s + 2 / 15) := by
  have hR : sweptRadius 1 s ≤ 4 := by
    linarith [sweptRadius_le (μ := 1) ⟨zero_le_one, le_rfl⟩ hs]
  simp [loopPicture, loopMix, turnTo_of_le _ _ hR]
  rw [sweptRadius_of_le 1 hs.2]
  simp [polarPoint_loop (show 0 ≤ s + 2 / 15 by linarith [hs.1])]

/-- **The swept pictures are good.** -/
theorem isGood_sweptPicture {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ k l, θ l < θ k + 2 * π) (ht : t ∈ Icc (0 : ℝ) 1) :
    (sweptPicture θ y g t).IsGood θ := by
  have hL := hy.isGood_loopPicture hθ hθ' (t := 1) (μ := 1) ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, le_rfl⟩ (.inr rfl)
  set X : Fin m → ℝ → ℝ := fun k s => rowCoord (y k) + t * sweepSlide (y k) (g k) s
  have hline : ∀ k s, 21 / 20 ≤ s → s ≤ 2 →
      (sweptPicture θ y g t).curve k.castSucc s = (X k s, 1 - s) := fun k s h1 h2 => by
    simp [sweptPicture, hy.loopPicture_curve_castSucc θ k h1 h2, X]
  have hloop : ∀ s, -2 / 15 ≤ s → s ≤ 2 →
      (sweptPicture θ y g t).curve (Fin.last m) s = sweptTrack t (s + 2 / 15) := fun s h1 h2 => by
    simp only [sweptPicture, Fin.snoc_last, loopPicture_curve_last θ y ⟨h1, h2⟩, sweptTrack,
      loopShift]
    exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp)
  have hXmem : ∀ k s, X k s ∈ Ico (-5 / 16 : ℝ) 0 := fun k s => by
    have h1 := hy.row_mem k
    have h2 := hy.layer_mem k
    have a0 := smoothStep_nonneg (25 / 48) (26 / 48) (17 / 10 - s)
    have a1 := smoothStep_le_one (25 / 48) (26 / 48) (17 / 10 - s)
    have b0 := smoothStep_nonneg (82 / 144) (83 / 144) (17 / 10 - s)
    have b1 := smoothStep_le_one (82 / 144) (83 / 144) (17 / 10 - s)
    have p1 : 0 ≤ sweepSlide (y k) (g k) s := by
      simp only [sweepSlide, couponPlace]
      exact add_nonneg (mul_nonneg (by linarith [h1.2, h2.1]) a0)
        (mul_nonneg (by linarith [h2.2]) b0)
    have p2 : sweepSlide (y k) (g k) s ≤ couponPlace (g k) - y k := by
      simp only [sweepSlide, couponPlace]
      nlinarith [mul_le_mul_of_nonneg_left a1 (show 0 ≤ g k - y k by linarith [h1.2, h2.1]),
        mul_le_mul_of_nonneg_left b1 (show 0 ≤ g k / 2 + 5 / 16 - g k by linarith [h2.2])]
    simp only [X, rowCoord, couponPlace] at *
    constructor <;> nlinarith [mul_nonneg ht.1 p1, mul_le_mul_of_nonneg_right ht.2 p1, h1.1, h2.2]
  have hs0 : ∀ k : Fin m, (sweptPicture θ y g t).start k.castSucc = 67 / 60 := fun k => by
    simp [sweptPicture]
  have hs1 : (sweptPicture θ y g t).start (Fin.last m) = -2 / 15 := by simp [sweptPicture]
  have hdline : ∀ k s, 21 / 20 < s → s < 2 →
      HasDerivAt ((sweptPicture θ y g t).curve k.castSucc)
        (t * deriv (sweepSlide (y k) (g k)) s, -1) s := by
    intro k s h1 h2
    refine (((((contDiff_sweepSlide (y k) (g k)).differentiable (by simp) s).hasDerivAt.const_mul
      t).const_add (rowCoord (y k))).prodMk
        ((hasDerivAt_id s).const_sub 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with u hu using hline k u hu.1.le hu.2.le
  have hdloop : ∀ s ∈ Ico (-2 / 15 : ℝ) 2,
      deriv ((sweptPicture θ y g t).curve (Fin.last m)) s =
        deriv (sweptTrack t) (s + 2 / 15) := by
    intro s hs
    have hc : ContDiff ℝ ∞ ((sweptPicture θ y g t).curve (Fin.last m)) := by
      simp only [sweptPicture, Fin.snoc_last]
      exact (hL.curve_contDiff _).add
        ((contDiff_const.mul contDiff_loopShift).prodMk contDiff_const)
    have hT : HasDerivAt (fun u => sweptTrack t (u + 2 / 15))
        (deriv (sweptTrack t) (s + 2 / 15)) s :=
      (((contDiff_sweptTrack t).differentiable (by simp) _).hasDerivAt).comp_add_const s (2 / 15)
    exact (uniqueDiffOn_Icc (by norm_num) s (Ico_subset_Icc_self hs)).eq_deriv _
      (hc.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
      (hT.hasDerivWithinAt.congr (fun v hv => hloop v hv.1 hv.2) (hloop s hs.1 hs.2.le))
  have hbox : ∀ q ∈ unitSquare, ((sweptPicture θ y g t).box q).1 ∈
      Icc (-7 / 16 + t * (3 / 8)) (1 / 16) ∧
      ((sweptPicture θ y g t).box q).2 ∈ Icc (-7 / 60 : ℝ) (-23 / 240) := by
    rintro q ⟨hq1, hq2⟩
    simp only [sweptPicture, LegPicture.box, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2, hq1.1, hq1.2, hq2.1, hq2.2]
  refine isGood_of_late hL (by simp only [sweptPicture]; linarith [ht.2]) (by simp [sweptPicture])
    (fun k => ?_) (fun k l hkl => ?_) rfl (fun k => ?_) (fun k => ?_) (fun k => ?_)
    (a := 6 / 5) (by norm_num) (fun k s hs => ?_) (fun k s hs => ?_) (fun k s h1 h2 => ?_)
    (fun k s h1 h2 => ?_) (fun k l s u hs hs2 hu hu2 e => ?_) (fun k s q hs hs2 hq e => ?_)
    (fun q hq => ?_)
  · simp only [sweptPicture, mem_Ioo]
    rw [lt_div_iff₀ (by linarith [ht.2]), div_lt_iff₀ (by linarith [ht.2]), zero_mul, one_mul]
    induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; constructor <;> linarith [ht.1, ht.2]
    | cast k =>
      simp only [Fin.snoc_castSucc, rowCoord, couponPlace]
      have h1 := hy.row_mem k
      have h2 := hy.layer_mem k
      constructor <;> nlinarith [ht.1, ht.2, h1.1, h1.2, h2.1, h2.2]
  · simp only [sweptPicture]
    refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) (by linarith [ht.2])
    induction k using Fin.lastCases with
    | last => exact absurd hkl (not_lt.2 (Fin.le_last _))
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last, rowCoord, couponPlace]
        have h1 := hy.row_mem k
        have h2 := hy.layer_mem k
        nlinarith [ht.1, ht.2, h1.2, h2.2]
      | cast l =>
        simp only [Fin.snoc_castSucc, rowCoord, couponPlace]
        have h1 := hy.row_strictMono (show k < l from hkl)
        have h2 := hy.layer_strictMono (show k < l from hkl)
        nlinarith [combination_pos (sub_pos.2 h1) (half_pos (sub_pos.2 h2)) ht]
  · induction k using Fin.lastCases with
    | last =>
      simp only [sweptPicture, Fin.snoc_last]
      exact (hL.curve_contDiff _).add
        ((contDiff_const.mul contDiff_loopShift).prodMk contDiff_const)
    | cast k =>
      simp only [sweptPicture, Fin.snoc_castSucc]
      exact (hL.curve_contDiff _).add
        ((contDiff_const.mul (contDiff_sweepSlide (y k) (g k))).prodMk contDiff_const)
  · induction k using Fin.lastCases with
    | last =>
      rw [hs1, hloop _ le_rfl (by norm_num), show (-2 / 15 : ℝ) + 2 / 15 = 0 by norm_num]
      simp only [sweptTrack, loopTrack_of_le (show (0 : ℝ) ≤ 3 / 4 by norm_num),
        loopPoint_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num), cupStep,
        smoothStep_of_le (show (1 / 144 : ℝ) < 2 / 144 by norm_num)
          (show (0 : ℝ) ≤ 1 / 144 by norm_num),
        smoothStep_of_le (show (2 / 48 : ℝ) < 3 / 48 by norm_num)
          (show (0 : ℝ) ≤ 2 / 48 by norm_num),
        smoothStep_of_le (show (1 / 4 : ℝ) < 5 / 12 by norm_num)
          (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
      simp only [sweptPicture, LegPicture.box, Fin.snoc_last]
      refine Prod.ext ?_ (by ring)
      rw [mul_div_cancel₀ _ (show 1 / 2 - t * (3 / 8) ≠ 0 by linarith [ht.2])]
      ring
    | cast k =>
      rw [hs0, hline k _ (by norm_num) (by norm_num)]
      simp only [X, sweepSlide,
        smoothStep_of_ge (show (25 / 48 : ℝ) < 26 / 48 by norm_num)
          (show (26 / 48 : ℝ) ≤ 17 / 10 - 67 / 60 by norm_num),
        smoothStep_of_ge (show (82 / 144 : ℝ) < 83 / 144 by norm_num)
          (show (83 / 144 : ℝ) ≤ 17 / 10 - 67 / 60 by norm_num)]
      simp only [sweptPicture, LegPicture.box, Fin.snoc_castSucc]
      refine Prod.ext ?_ (by ring)
      rw [mul_div_cancel₀ _ (show 1 / 2 - t * (3 / 8) ≠ 0 by linarith [ht.2])]
      ring
  · induction k using Fin.lastCases with
    | last =>
      have hY : HasDerivAt (fun u => (loopPoint u).2) _ 0 :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_loopPoint 0)
      have hX : HasDerivAt (fun u => (1 - t) * (loopPoint u).1 + t * loopTrack u) _ 0 :=
        (((contDiff_const.mul contDiff_loopPoint.fst).add
          (contDiff_const.mul contDiff_loopTrack)).differentiable (by simp) 0).hasDerivAt
      rw [hs1, hdloop _ ⟨le_rfl, by norm_num⟩, show (-2 / 15 : ℝ) + 2 / 15 = 0 by norm_num,
        show deriv (sweptTrack t) 0 = _ from (hX.prodMk hY).deriv]
      simp only [ContinuousLinearMap.coe_snd', cupStep, capStep,
        show deriv cupStep 0 = 0 from deriv_smoothStep_of_notMem (by norm_num) (by norm_num),
        show deriv capStep 0 = 0 from deriv_smoothStep_of_notMem (by norm_num) (by norm_num),
        smoothStep_of_le (show (1 / 4 : ℝ) < 5 / 12 by norm_num)
          (show (0 : ℝ) ≤ 1 / 4 by norm_num),
        smoothStep_of_le (show (11 / 12 : ℝ) < 1 by norm_num)
          (show (0 : ℝ) ≤ 11 / 12 by norm_num)]
      norm_num
    | cast k =>
      rw [hs0, (hdline k _ (by norm_num) (by norm_num)).deriv]
      norm_num
  · induction k using Fin.lastCases with
    | last => simp [sweptPicture, loopShift_of_ge hs, ← Prod.zero_eq_mk]
    | cast k => simp [sweptPicture, sweepSlide_of_ge _ _ hs, ← Prod.zero_eq_mk]
  · induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last, sq_add_sq_polarPoint]
      have h := one_le_lineRadius (X := -1 / 2) (by norm_num) (by norm_num) hs
      rw [sweptRadius_of_ge _ (by linarith)]
      nlinarith
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc, sq_add_sq_polarPoint]
      have hX := hy.rowCoord_mem k
      nlinarith [one_le_lineRadius (X := rowCoord (y k)) (by linarith [hX.2])
        (abs_le.2 ⟨by linarith [hX.1], by linarith [hX.2]⟩) hs]
  · induction k using Fin.lastCases with
    | last =>
      rw [hs1] at h1
      rw [hloop s h1 (by linarith)]
      have hu : s + 2 / 15 ∈ Icc (0 : ℝ) (4 / 3) := ⟨by linarith, by linarith⟩
      have hY := abs_lt.1 (abs_loopPoint_snd_lt hu)
      have hX : |(sweptTrack t (s + 2 / 15)).1| ≤ 1 / 2 := by
        rcases sweptTrack_cases ht (s + 2 / 15) with h | h | h | h | h <;>
          simp only [mem_Icc] at h <;> rw [abs_le] <;> constructor <;> linarith
      show (sweptTrack t (s + 2 / 15)).1 ^ 2 + (loopPoint (s + 2 / 15)).2 ^ 2 < 1
      nlinarith [abs_le.1 hX]
    | cast k =>
      rw [hs0] at h1
      rw [hline k s (by linarith) (by linarith)]
      nlinarith [(hXmem k s).1, (hXmem k s).2]
  · induction k using Fin.lastCases with
    | last =>
      rw [hs1] at h1
      rw [hdloop s ⟨h1, h2⟩]
      exact deriv_sweptTrack_ne_zero ht _
    | cast k =>
      rw [hs0] at h1
      rw [(hdline k s (by linarith) h2).deriv]
      exact fun h => by simpa using congrArg Prod.snd h
  · induction k using Fin.lastCases with
    | last =>
      rw [hs1] at hs
      rw [hloop s hs hs2] at e
      induction l using Fin.lastCases with
      | last =>
        rw [hs1] at hu
        rw [hloop u hu hu2] at e
        have := eq_of_sweptTrack_eq ht (show 0 ≤ s + 2 / 15 by linarith)
          (show 0 ≤ u + 2 / 15 by linarith) e
        exact ⟨rfl, by linarith⟩
      | cast l =>
        rw [hs0] at hu
        rw [hline l u (by linarith) hu2] at e
        exfalso
        rcases sweptTrack_cases ht (s + 2 / 15) with h | h | h | h | h <;>
          simp only [mem_Icc, e] at h <;> linarith [(hXmem l u).1, (hXmem l u).2]
    | cast k =>
      rw [hs0] at hs
      rw [hline k s (by linarith) hs2] at e
      induction l using Fin.lastCases with
      | last =>
        rw [hs1] at hu
        rw [hloop u hu hu2] at e
        exfalso
        rcases sweptTrack_cases ht (u + 2 / 15) with h | h | h | h | h <;>
          simp only [mem_Icc, ← e] at h <;> linarith [(hXmem k s).1, (hXmem k s).2]
      | cast l =>
        rw [hs0] at hu
        rw [hline l u (by linarith) hu2] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        obtain rfl : s = u := by linarith
        refine ⟨congrArg Fin.castSucc (?_ : k = l), rfl⟩
        by_contra hne
        set Sa := smoothStep (25 / 48) (26 / 48) (17 / 10 - s) with hSa
        set Sb := smoothStep (82 / 144) (83 / 144) (17 / 10 - s) with hSb
        have hab : 0 ≤ Sa - Sb / 2 ∧ 0 < 1 - t * Sb / 2 := by
          have a0 : 0 ≤ Sa := smoothStep_nonneg _ _ _
          have b0 : 0 ≤ Sb := smoothStep_nonneg _ _ _
          have b1 : Sb ≤ 1 := smoothStep_le_one _ _ _
          refine ⟨?_, by nlinarith [ht.1, ht.2]⟩
          rcases le_or_gt (17 / 10 - s) (82 / 144) with h | h
          · rw [hSb, smoothStep_of_le (by norm_num) h]
            linarith
          · rw [hSa, smoothStep_of_ge (by norm_num) (by linarith)]
            linarith
        have ha : Sa ≤ 1 := smoothStep_le_one _ _ _
        have e' : (y k - y l) * (1 - t * Sa) + (g k - g l) * (t * (Sa - Sb / 2)) = 0 := by
          simp only [X, rowCoord, sweepSlide, couponPlace] at e1
          linear_combination e1
        have c1 : 0 ≤ 1 - t * Sa := by nlinarith [ht.1, ht.2]
        have c2 : 0 ≤ t * (Sa - Sb / 2) := mul_nonneg ht.1 hab.1
        rcases lt_or_gt_of_ne hne with h | h
        · have p1 := hy.row_strictMono h
          have p2 := hy.layer_strictMono h
          rcases eq_or_lt_of_le c1 with c | c
          · nlinarith [hab.2]
          · nlinarith [mul_pos (sub_pos.2 p1) c]
        · have p1 := hy.row_strictMono h
          have p2 := hy.layer_strictMono h
          rcases eq_or_lt_of_le c1 with c | c
          · nlinarith [hab.2]
          · nlinarith [mul_pos (sub_pos.2 p1) c]
  · obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hbox q hq
    rw [← e] at b1 b2 b3 b4
    induction k using Fin.lastCases with
    | last =>
      rw [hs1] at hs ⊢
      rw [hloop s hs hs2] at b1 b2 b3 b4
      rcases sweptTrack_cases ht (s + 2 / 15) with h | h | h | h | h <;>
        simp only [mem_Icc, mem_Ioo] at h <;> linarith [ht.1]
    | cast k =>
      rw [hs0] at hs ⊢
      rw [hline k s (by linarith) hs2] at b3
      linarith
  · obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hbox q hq
    nlinarith [ht.1]

end IsSweptRow

variable {R : Type u} [CommRing R] (v : Rˣ) {N : Net (m + 1)} {D : Drawing N} {C : Choice N}
  {η δ : ℝ} {c : Fin N.vertices} {r : Fin N.vertices → ℝ}

/-- **The swept picture of a row gives the value of the resolved drawing.** -/
theorem bentVal_sweptPicture (hB : BentFits D C η c δ r) {y g : Fin m → ℝ}
    (hy : IsSweptRow y g) :
    bentVal v D C η c (sweptPicture (C.legDirection c) y g 1) 1 = shapeVal v D C η := by
  set θ := C.legDirection c
  have hθ := strictMono_legDirection hB.fits.adapted c
  have hθ' := legDirection_lt_add hB.fits.adapted c
  have hL := hy.isGood_loopPicture hθ hθ' (t := 1) (μ := 1) ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, le_rfl⟩ (.inr rfl)
  have hfam : IsSmoothPictureFamily (sweptPicture θ y g) := by
    refine ⟨(by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      ((-7 / 16 + t * (3 / 8) : ℝ), (-7 / 60 : ℝ))).contDiffOn,
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (1 / 2 - t * (3 / 8) : ℝ)).contDiffOn,
      contDiffOn_const, fun k => contDiffOn_const, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last =>
      simp only [sweptPicture, Fin.snoc_last]
      exact (((hL.curve_contDiff _).comp contDiff_snd).add ((contDiff_fst.mul
        (contDiff_loopShift.comp contDiff_snd)).prodMk contDiff_const)).contDiffOn
    | cast k =>
      simp only [sweptPicture, Fin.snoc_castSucc]
      exact (((hL.curve_contDiff _).comp contDiff_snd).add ((contDiff_fst.mul
        ((contDiff_sweepSlide (y k) (g k)).comp contDiff_snd)).prodMk contDiff_const)).contDiffOn
  have h2 := hB.bentVal_eq_of_family v hfam (μ := fun _ => 1) contDiff_const fun t ht =>
    ⟨hy.isGood_sweptPicture hθ hθ' ht, zero_le_one, le_rfl⟩
  have e : sweptPicture θ y g 0 = loopPicture θ y 1 1 := by
    simp only [sweptPicture, loopPicture, LegPicture.mk.injEq]
    refine ⟨by norm_num, by norm_num, trivial, ?_, trivial, ?_⟩
    · funext k
      induction k using Fin.lastCases <;> simp <;> ring
    · funext k
      induction k using Fin.lastCases <;> simp [← Prod.zero_eq_mk]
  rw [e] at h2
  rw [← h2, bentVal_loopPicture v hB hy]

end Skein.SLnCounit

end
