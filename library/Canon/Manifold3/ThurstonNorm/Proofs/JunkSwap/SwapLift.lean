/-
The swap map differs from the second map by the exponential of a real function.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.SwapMap

/-!
# The swap of a null part does not change the class

Let a part of the double sum bound: an integer function is locally constant off it and one larger
just beyond it than on it.  Then the swap map is the second map times the exponential of a
continuous real function, so it induces the same class.

## Main results

* `Manifold3.JunkSwap.IsPart.exists_swapMap_eq_mul_exp`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

variable {N : Type} [TopologicalSpace N] {f g : C(N, Circle)} {r w δ : ℝ}

/-- One if the first condition holds together with the second, else zero. -/
private def mark (l : Bool) (p : Prop) : ℤ :=
  open scoped Classical in if l = true ∧ p then 1 else 0

/-- The correction near the crossing. -/
private def boxShift (f g : C(N, Circle)) (w δ : ℝ) (i j : Bool) (x : N) : ℝ :=
  smoothTransition (riseWindow w (phase g x)) - 1 / 2 -
    swapExponent w i j (phase f x - δ, phase g x) -
    mark i (1 / 2 < riseWindow w (phase f x) + riseWindow w (phase g x)) -
    mark j (3 / 2 < riseWindow w (phase f x) + riseWindow w (phase g x))

/-- The correction along the second sheet. -/
private def fstShift (g : C(N, Circle)) (w : ℝ) (l : Bool) (x : N) : ℝ :=
  if l then smoothTransition (riseWindow w (phase g x)) -
    mark true (1 / 2 < riseWindow w (phase g x)) else 0

/-- The correction along the first sheet. -/
private def sndShift (f : C(N, Circle)) (w δ : ℝ) (l : Bool) (x : N) : ℝ :=
  if l then smoothTransition (riseWindow w (phase f x - δ)) -
    mark true (1 / 2 < riseWindow w (phase f x)) else 0

/-- The function which is the phase of the second map less the profile across its level. -/
private def profileGap (g : C(N, Circle)) (w : ℝ) (x : N) : ℝ :=
  smoothTransition (riseWindow w (phase g x)) - 1 / 2 - phase g x

/-- Off its window the rise is the step function. -/
private theorem riseWindow_of_off (hw : 0 < w) {t : ℝ} (ht : w ≤ |t|) :
    riseWindow w t = if t < 0 then 0 else 1 := by
  rcases le_abs.1 ht with h | h
  · rw [if_neg (by linarith), riseWindow_of_ge hw h]
  · rw [if_pos (by linarith), riseWindow_of_le hw (by linarith)]

variable [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The correction. -/
private def swapShift (D : CrossingFlows f g r) (T : Set N) (w δ : ℝ) : N → ℝ :=
  pick D T w δ (boxShift f g w δ) (fstShift g w) (sndShift f w δ) 0

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- The rise of a shifted phase is continuous where the phase is below one half in absolute value.
-/
private theorem continuousAt_riseWindow_phase {h : C(N, Circle)} {x : N} (c : ℝ)
    (hx : |phase h x| < 1 / 2) : ContinuousAt (fun y => riseWindow w (phase h y - c)) x :=
  contDiff_riseWindow.continuous.continuousAt.comp
    ((Circle.continuousAt_phase h.continuous hx).sub continuousAt_const)

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- The gap between the profile and the phase is continuous. -/
private theorem continuous_profileGap (hw : 0 < w) (hw' : w < 1 / 4) :
    Continuous (profileGap g w) := continuous_iff_continuousAt.2 fun x => by
  rcases lt_or_ge |phase g x| (1 / 2) with h | h
  · exact (((smoothTransition.continuous.continuousAt.comp
      (contDiff_riseWindow.continuous.continuousAt.comp
        (Circle.continuousAt_phase g.continuous h))).sub continuousAt_const).sub
      (Circle.continuousAt_phase g.continuous h))
  · have hbound : ∀ y, w ≤ |phase g y| → |profileGap g w y| ≤ 1 / 2 - |phase g y| := fun y hy => by
      have hle := Circle.abs_phase_le g y
      rw [profileGap, riseWindow_of_off hw hy]
      split_ifs with hs
      · rw [smoothTransition.zero, abs_of_neg hs, abs_le]
        constructor <;> linarith [abs_of_neg hs ▸ hle]
      · rw [smoothTransition.one, abs_of_nonneg (not_lt.1 hs), abs_le]
        constructor <;> linarith [abs_of_nonneg (not_lt.1 hs) ▸ hle]
    have hx0 : profileGap g w x = 0 :=
      abs_eq_zero.1 (le_antisymm ((hbound x (by linarith)).trans (by linarith)) (abs_nonneg _))
    rw [ContinuousAt, hx0]
    refine squeeze_zero_norm' ?_ (show Tendsto (fun y => 1 / 2 - |phase g y|) (𝓝 x) (𝓝 0) by
      have hv : |phase g x| = 1 / 2 := le_antisymm (Circle.abs_phase_le g x) h
      have hc : Continuous fun y => 1 / 2 - |phase g y| :=
        continuous_const.sub (Circle.continuous_abs_phase g.continuous)
      simpa [hv] using hc.tendsto x)
    filter_upwards [(Circle.continuous_abs_phase g.continuous).continuousAt.eventually
      (eventually_gt_nhds (show w < |phase g x| by linarith))] with y hy
    exact hbound y hy.le

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- Off the first window the sum map is the rise of the second phase. -/
private theorem sumMap_of_fst_off (hw : 0 < w) (hw' : w < 1 / 2) {y : N}
    (hu : w ≤ |phase f y|) (hv : |phase g y| < 1 / 2) :
    sumMap w f g y = Circle.exp (2 * π * riseWindow w (phase g y)) := by
  rw [sumMap, mul_add, Circle.exp_add, exp_step_of_off hw hw' hu (Circle.abs_phase_le _ _),
    step_eq_riseWindow hw hv, ← Circle.exp_add]
  congr 1
  ring

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- Across a level a jump of the integer function fills the mark of the level. -/
private theorem eventually_jump {s : N → ℤ} {T : Set N} {H : N → ℝ} {x : N} {j : Bool} {l : Bool}
    (hs : (∀ x ∉ T, ∀ᶠ y in 𝓝 x, s y = s x) ∧ ∀ x ∈ T, ∀ᶠ y in 𝓝 x,
      s y = s x + if (sumMap w f g y : ℂ).im < 0 then 1 else 0)
    (hH : ContinuousAt H x) (hsum : ∀ᶠ y in 𝓝 x, sumMap w f g y = Circle.exp (2 * π * H y))
    (hx : H x = if j then 3 / 2 else 1 / 2) (hT : x ∈ T ↔ l = true) :
    ∀ᶠ y in 𝓝 x, s y - mark l ((if j then (3 / 2 : ℝ) else 1 / 2) < H y) = s x := by
  cases l
  · filter_upwards [hs.1 x (by simp [hT])] with y hy
    simp [mark, hy]
  · filter_upwards [hs.2 x (hT.2 rfl), hsum, hH.eventually (eventually_lt_nhds
      (show H x < (if j then (3 / 2 : ℝ) else 1 / 2) + 1 / 2 by rw [hx]; linarith)),
      hH.eventually (eventually_gt_nhds
        (show (if j then (3 / 2 : ℝ) else 1 / 2) - 1 / 2 < H x by rw [hx]; linarith))]
      with y hy hy' h1 h2
    rw [hy, hy', mark]
    simp only [im_exp_two_pi_neg_iff (H := H y) (j := j) (abs_lt.2 ⟨by linarith, by linarith⟩),
      true_and]
    split_ifs <;> simp

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- Away from a level its mark is constant. -/
private theorem eventually_mark {H : N → ℝ} {x : N} {c : ℝ} (l : Bool) (hH : ContinuousAt H x)
    (hx : H x ≠ c) : ∀ᶠ y in 𝓝 x, mark l (c < H y) = mark l (c < H x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [hH.eventually (eventually_lt_nhds h)] with y hy
    simp [mark, hy.not_gt, h.not_gt]
  · filter_upwards [hH.eventually (eventually_gt_nhds h)] with y hy
    simp [mark, hy, h]

namespace IsPart

variable {D : CrossingFlows f g r} {T : Set N} (h : IsPart D T w δ)

include h

/-- The shifts on boxes and strips glue. -/
private theorem isGlued_shift :
    IsGlued f g r w δ (boxShift f g w δ) (fstShift g w) (sndShift f w δ) 0 where
  box_fst i j x _ hu := by
    obtain ⟨h1, h2⟩ := h.shift_side hu
    obtain ⟨b0, b1⟩ := riseWindow_mem_Icc (w := w) (phase g x)
    have ha' := riseWindow_of_off h.pos h1
    have ha := riseWindow_of_off h.pos (show w ≤ |phase f x| by linarith [h.pos])
    simp only [h2] at ha'
    have hn : smoothTransition (-riseWindow w (phase g x)) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    have hm : smoothTransition (riseWindow w (phase g x) - 1) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    cases i <;> cases j <;> by_cases hs : phase f x < 0 <;>
      simp only [hs, if_true, if_false] at ha ha' <;>
      simp only [boxShift, fstShift, swapExponent, mark, ha, ha', hs, if_true, if_false,
        Bool.false_eq_true, zero_sub, sub_zero, zero_add, hn, hm, Real.smoothTransition_one_sub,
        smoothTransition.zero, smoothTransition.one, true_and, false_and] <;>
      (try split_ifs) <;> push_cast <;> linarith
  box_snd i j x _ hv := by
    obtain ⟨a0, a1⟩ := riseWindow_mem_Icc (w := w) (phase f x - δ)
    obtain ⟨c0, c1⟩ := riseWindow_mem_Icc (w := w) (phase f x)
    have hb := riseWindow_of_off h.pos (show w ≤ |phase g x| by linarith [h.pos])
    have hn : smoothTransition (-riseWindow w (phase f x - δ)) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    have hm : smoothTransition (riseWindow w (phase f x - δ) - 1) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    cases i <;> cases j <;> by_cases hs : phase g x < 0 <;>
      simp only [hs, if_true, if_false] at hb <;>
      simp only [boxShift, sndShift, swapExponent, mark, hb, hs, if_true, if_false,
        Bool.false_eq_true, zero_sub, sub_zero, add_zero, hn, hm, Real.smoothTransition_one_sub,
        smoothTransition.zero, smoothTransition.one, true_and, false_and] <;>
      (try split_ifs) <;> push_cast <;> linarith
  off_fst l x _ hv := by
    have hb := riseWindow_of_off h.pos (show w ≤ |phase g x| by linarith [h.pos])
    cases l
    · simp [fstShift]
    · by_cases hs : phase g x < 0 <;> simp only [hs, if_true, if_false] at hb <;>
        simp [fstShift, mark, hb]; norm_num
  off_snd l x hu _ := by
    obtain ⟨h1, h2⟩ := h.shift_side hu
    have ha' := riseWindow_of_off h.pos h1
    have ha := riseWindow_of_off h.pos (show w ≤ |phase f x| by linarith [h.pos])
    simp only [h2] at ha'
    cases l
    · simp [sndShift]
    · by_cases hs : phase f x < 0 <;> simp only [hs, if_true, if_false] at ha ha' <;>
        simp [sndShift, mark, ha, ha']; norm_num

/-- With the integer function of a null part the swap shift becomes continuous. -/
private theorem continuous_add_swapShift {s : N → ℤ}
    (hs : (∀ x ∉ T, ∀ᶠ y in 𝓝 x, s y = s x) ∧ ∀ x ∈ T, ∀ᶠ y in 𝓝 x,
      s y = s x + if (sumMap w f g y : ℂ).im < 0 then 1 else 0) :
    Continuous fun y => (s y : ℝ) + swapShift D T w δ y := continuous_iff_continuousAt.2 fun x => by
  have hG := h.isGlued_shift
  have hw := h.pos
  rcases IsGlued.cases (f := f) (g := g) h.pos h.lt h.abs_shift x with
    hb | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hb' := h.shiftBox_subset hb
    have hf2 := D.abs_lt_half hb'.1
    have hg2 := D.abs_lt_half hb'.2
    set i := arcLabel D T false (D.foot x) with hi
    set j := arcLabel D T true (D.foot x) with hj
    set H : N → ℝ := fun y => riseWindow w (phase f y) + riseWindow w (phase g y) with hHdef
    have hH : ContinuousAt H x :=
      (contDiff_riseWindow.continuous.continuousAt.comp
        (Circle.continuousAt_phase f.continuous hf2)).add
        (contDiff_riseWindow.continuous.continuousAt.comp
        (Circle.continuousAt_phase g.continuous hg2))
    have hsum : ∀ᶠ y in 𝓝 x, sumMap w f g y = Circle.exp (2 * π * H y) := by
      filter_upwards [(Circle.continuous_abs_phase f.continuous).continuousAt.eventually
          (eventually_lt_nhds hf2),
        (Circle.continuous_abs_phase g.continuous).continuousAt.eventually
          (eventually_lt_nhds hg2)] with y h1 h2
      exact sumMap_of_small hw h1 h2
    have hmemT : ∀ k : Bool, H x = (if k then 3 / 2 else 1 / 2) →
        (x ∈ T ↔ arcLabel D T k (D.foot x) = true) := fun k hk =>
      mem_iff_arcLabel h.isClopen hw h.lt_quarter hb' hk
    have hconst : ∃ K : ℤ, ∀ᶠ y in 𝓝 x,
        s y - mark i (1 / 2 < H y) - mark j (3 / 2 < H y) = K := by
      by_cases h1 : H x = 1 / 2
      · refine ⟨s x - mark j (3 / 2 < H x), ?_⟩
        filter_upwards [eventually_jump (j := false) hs hH hsum (by simpa using h1)
            (hmemT false (by simpa using h1)),
          eventually_mark (c := 3 / 2) j hH (by rw [h1]; norm_num)] with y hy hy'
        simp only [Bool.false_eq_true, if_false, ← hi] at hy
        rw [hy', hy]
      · by_cases h3 : H x = 3 / 2
        · refine ⟨s x - mark i (1 / 2 < H x), ?_⟩
          filter_upwards [eventually_jump (j := true) hs hH hsum (by simpa using h3)
              (hmemT true (by simpa using h3)),
            eventually_mark (c := 1 / 2) i hH h1] with y hy hy'
          simp only [if_true, ← hj] at hy
          rw [hy', ← hy]
          ring
        · have hxT : x ∉ T := fun hT => by
            obtain ⟨k, hk⟩ := (mem_doubleSum_iff hw hf2 hg2).1 (h.subset hT)
            cases k
            · exact h1 (by simpa [sumCurve, hHdef] using hk)
            · exact h3 (by simpa [sumCurve, hHdef] using hk)
          refine ⟨s x - mark i (1 / 2 < H x) - mark j (3 / 2 < H x), ?_⟩
          filter_upwards [hs.1 x hxT, eventually_mark (c := 1 / 2) i hH h1,
            eventually_mark (c := 3 / 2) j hH h3] with y e1 e2 e3
          rw [e1, e2, e3]
    obtain ⟨K, hK⟩ := hconst
    refine ((continuousAt_const (y := (K : ℝ))).add
      (((smoothTransition.continuous.continuousAt.comp
        ((contDiff_riseWindow (w := w)).continuous.continuousAt.comp
          (Circle.continuousAt_phase g.continuous hg2))).sub
        (continuousAt_const (y := (1 / 2 : ℝ)))).sub
        ((contDiff_swapExponent (w := w) i j).continuous.continuousAt.comp
          (((Circle.continuousAt_phase f.continuous hf2).sub
            (continuousAt_const (y := δ))).prodMk
          (Circle.continuousAt_phase g.continuous hg2))))).congr ?_
    filter_upwards [hK, IsGlued.eventually_pick_box (A := boxShift f g w δ) (B := fstShift g w)
      (B' := sndShift f w δ) (o := (0 : ℝ)) h hb] with y hy hy'
    rw [swapShift, hy'.2.2.2, boxShift, ← hy]
    simp only [Int.cast_sub, hHdef]
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    ring
  · have hvr := h.abs_phase_lt_of_le hv
    have hv2 := D.abs_lt_half hvr
    have hpick := hG.eventually_pick_fst h hu hvr
    cases hl : sideLabel D T x
    · have hxT : x ∉ T := fun hT => by
        have hgx := (mem_doubleSum_iff_of_fst_off hw h.lt_half (by linarith)).1 (h.subset hT)
        rw [mem_iff_sideLabel h.isClopen hw h.lt_quarter hgx (by linarith), hl] at hT
        exact Bool.false_ne_true hT
      refine (continuousAt_const (y := (s x : ℝ))).congr ?_
      filter_upwards [hpick, hs.1 x hxT] with y hy hy'
      rw [swapShift, hy.2, hl, fstShift, hy']
      simp
    · have hH : ContinuousAt (fun y => riseWindow w (phase g y)) x := by
        simpa using continuousAt_riseWindow_phase (h := g) 0 hv2
      obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ᶠ y in 𝓝 x,
          s y - mark true (1 / 2 < riseWindow w (phase g y)) = K := by
        by_cases hgx : g x = 1
        · refine ⟨s x, ?_⟩
          refine (eventually_jump (j := false) (l := true) hs hH ?_ ?_ ?_).mono fun y hy => by
            simpa using hy
          · filter_upwards [hpick, (Circle.continuous_abs_phase
              g.continuous).continuousAt.eventually (eventually_lt_nhds hv2)] with y hy hy'
            exact sumMap_of_fst_off hw h.lt_half (by linarith [hy.1.1]) hy'
          · simp [Circle.phase_eq_zero_iff.2 hgx, riseWindow_zero]
          · exact iff_of_true ((mem_iff_sideLabel h.isClopen hw h.lt_quarter hgx (by linarith)).2
              hl) rfl
        · have hne : riseWindow w (phase g x) ≠ 1 / 2 := fun e => hgx
            (Circle.phase_eq_zero_iff.1 ((riseWindow_eq_half_iff hw).1 e))
          refine ⟨s x - mark true (1 / 2 < riseWindow w (phase g x)), ?_⟩
          filter_upwards [hs.1 x (fun hT => hgx
              ((mem_doubleSum_iff_of_fst_off hw h.lt_half (by linarith)).1 (h.subset hT))),
            eventually_mark true hH hne] with y e1 e2
          rw [e1, e2]
      refine ((continuousAt_const (y := (K : ℝ))).add
        (smoothTransition.continuous.continuousAt.comp hH)).congr ?_
      filter_upwards [hpick, hK] with y hy hy'
      rw [swapShift, hy.2, hl, fstShift, ← hy']
      simp only [if_true, Int.cast_sub, Pi.add_apply, Function.comp_apply]
      ring
  · have hur := h.abs_phase_lt_of_le hu
    have hu2 := D.abs_lt_half hur
    have hpick := hG.eventually_pick_snd h hur hv
    have hTsym : T ⊆ doubleSum w g f := fun z hz => by
      rw [show doubleSum w g f = doubleSum w f g by simp only [doubleSum, sumMap_comm]]
      exact h.subset hz
    cases hl : sideLabel D.symm T x
    · have hxT : x ∉ T := fun hT => by
        have hfx := (mem_doubleSum_iff_of_fst_off hw h.lt_half (by linarith)).1 (hTsym hT)
        rw [mem_iff_sideLabel (D := D.symm) h.isClopen_symm hw h.lt_quarter hfx (by linarith),
          hl] at hT
        exact Bool.false_ne_true hT
      refine (continuousAt_const (y := (s x : ℝ))).congr ?_
      filter_upwards [hpick, hs.1 x hxT] with y hy hy'
      rw [swapShift, hy.2, hl, sndShift, hy']
      simp
    · have hH : ContinuousAt (fun y => riseWindow w (phase f y)) x := by
        simpa using continuousAt_riseWindow_phase (h := f) 0 hu2
      obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ᶠ y in 𝓝 x,
          s y - mark true (1 / 2 < riseWindow w (phase f y)) = K := by
        by_cases hfx : f x = 1
        · refine ⟨s x, ?_⟩
          refine (eventually_jump (j := false) (l := true) hs hH ?_ ?_ ?_).mono fun y hy => by
            simpa using hy
          · filter_upwards [hpick, (Circle.continuous_abs_phase
              f.continuous).continuousAt.eventually (eventually_lt_nhds hu2)] with y hy hy'
            rw [sumMap_comm]
            exact sumMap_of_fst_off hw h.lt_half (by linarith [hy.1.2]) hy'
          · simp [Circle.phase_eq_zero_iff.2 hfx, riseWindow_zero]
          · exact iff_of_true ((mem_iff_sideLabel (D := D.symm) h.isClopen_symm hw h.lt_quarter hfx
              (by linarith)).2 hl) rfl
        · have hne : riseWindow w (phase f x) ≠ 1 / 2 := fun e => hfx
            (Circle.phase_eq_zero_iff.1 ((riseWindow_eq_half_iff hw).1 e))
          refine ⟨s x - mark true (1 / 2 < riseWindow w (phase f x)), ?_⟩
          filter_upwards [hs.1 x (fun hT => hfx
              ((mem_doubleSum_iff_of_fst_off hw h.lt_half (by linarith)).1 (hTsym hT))),
            eventually_mark true hH hne] with y e1 e2
          rw [e1, e2]
      refine ((continuousAt_const (y := (K : ℝ))).add
        (smoothTransition.continuous.continuousAt.comp
          (continuousAt_riseWindow_phase (h := f) (w := w) δ hu2))).congr ?_
      filter_upwards [hpick, hK] with y hy hy'
      rw [swapShift, hy.2, hl, sndShift, ← hy']
      simp only [if_true, Int.cast_sub, Pi.add_apply, Function.comp_apply]
      ring
  · have hxT : x ∉ T := fun hT => by
      have hgx := (mem_doubleSum_iff_of_fst_off hw h.lt_half (by linarith)).1 (h.subset hT)
      rw [Circle.phase_eq_zero_iff.2 hgx, abs_zero] at hv
      linarith
    refine (continuousAt_const (y := (s x : ℝ))).congr ?_
    filter_upwards [hG.eventually_pick_off h hu hv, hs.1 x hxT] with y hy hy'
    rw [swapShift, hy.2, hy', add_zero]

/-- The swap map is the second map times the exponential of profile gap less shift. -/
private theorem swapMap_eq_mul_exp_shift (x : N) :
    swapMap D T w δ x =
      g x * Circle.exp (2 * π * (profileGap g w x - swapShift D T w δ x)) := by
  have key : ∀ {z : Circle} {e t : ℝ}, z = Circle.exp (2 * π * e) →
      (∃ n : ℤ, phase g x + t = e + n) → z = g x * Circle.exp (2 * π * t) := fun {z e t} hz hn => by
    rw [hz, ← Circle.exp_phase g x, ← Circle.exp_add, ← mul_add, eq_comm, exp_two_pi_eq_exp_iff]
    exact hn
  have hpi : Circle.exp π = Circle.exp (2 * π * (1 / 2)) := by congr 1; ring
  have hmark : ∀ (l : Bool) (p : Prop), ∃ n : ℤ, (mark l p : ℝ) = n := fun l p => ⟨_, rfl⟩
  have hw := h.pos
  have hST : w ≤ |phase g x| → ∃ n : ℤ, smoothTransition (riseWindow w (phase g x)) = n :=
    fun hv => by
      rw [riseWindow_of_off hw hv]
      split_ifs
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  rcases IsGlued.cases (f := f) (g := g) h.pos h.lt h.abs_shift x with
    hb | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · refine key (e := swapExponent w (arcLabel D T false (D.foot x))
      (arcLabel D T true (D.foot x)) (phase f x - δ, phase g x))
      (by rw [swapMap, pick, if_pos hb]; rfl) ?_
    rw [swapShift, pick, if_pos hb, boxShift, profileGap]
    obtain ⟨n, hn⟩ := hmark (arcLabel D T false (D.foot x))
      (1 / 2 < riseWindow w (phase f x) + riseWindow w (phase g x))
    obtain ⟨m, hm⟩ := hmark (arcLabel D T true (D.foot x))
      (3 / 2 < riseWindow w (phase f x) + riseWindow w (phase g x))
    exact ⟨n + m, by rw [hn, hm]; push_cast; ring⟩
  · rw [swapMap, h.isGlued_swap.pick_fst h hu, swapShift, h.isGlued_shift.pick_fst h hu,
      fstValue, fstShift, profileGap]
    cases sideLabel D T x
    · refine key (e := swapExponent w false false (0, phase g x)) (by simp) ⟨0, ?_⟩
      simp [swapExponent]
    · refine key (e := 1 / 2) (by simp [hpi]) ?_
      obtain ⟨n, hn⟩ := hmark true (1 / 2 < riseWindow w (phase g x))
      exact ⟨n - 1, by rw [if_pos rfl, hn]; push_cast; ring⟩
  · rw [swapMap, h.isGlued_swap.pick_snd h hv, swapShift, h.isGlued_shift.pick_snd h hv,
      sndValue, sndShift, profileGap]
    obtain ⟨k, hk⟩ := hST (by linarith)
    cases sideLabel D.symm T x
    · refine key (e := 1 / 2) (by simp [hpi]) ⟨k - 1, ?_⟩
      simp [hk]
      ring
    · refine key (e := swapExponent w true true (phase f x - δ, 0)) (by simp) ?_
      obtain ⟨n, hn⟩ := hmark true (1 / 2 < riseWindow w (phase f x))
      refine ⟨k + n, ?_⟩
      rw [if_pos rfl, hn, hk]
      simp only [swapExponent]
      push_cast
      ring
  · rw [swapMap, h.isGlued_swap.pick_off h hu hv, swapShift, h.isGlued_shift.pick_off h hu hv,
      profileGap]
    obtain ⟨k, hk⟩ := hST (by linarith)
    refine key (e := 1 / 2) hpi ⟨k - 1, ?_⟩
    rw [hk]
    push_cast
    ring

/-- **The swap of a null part is the second map times an exponential.** -/
theorem exists_swapMap_eq_mul_exp {s : N → ℤ}
    (hs : (∀ x ∉ T, ∀ᶠ y in 𝓝 x, s y = s x) ∧ ∀ x ∈ T, ∀ᶠ y in 𝓝 x,
      s y = s x + if (sumMap w f g y : ℂ).im < 0 then 1 else 0) :
    ∃ θ : C(N, ℝ), ∀ x, swapMap D T w δ x = g x * Circle.exp (θ x) := by
  refine ⟨⟨fun x => 2 * π * (profileGap g w x - ((s x : ℝ) + swapShift D T w δ x)),
    continuous_const.mul ((continuous_profileGap h.pos
      (by linarith [h.lt, D.le])).sub (h.continuous_add_swapShift hs))⟩, fun x => ?_⟩
  rw [h.swapMap_eq_mul_exp_shift x]
  congr 1
  refine exp_two_pi_eq_exp_iff.2 ⟨s x, ?_⟩
  ring

end IsPart

end Manifold3.JunkSwap

end
