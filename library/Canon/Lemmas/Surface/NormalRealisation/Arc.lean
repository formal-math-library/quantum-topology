/-
The arc of the triangle made of two half arcs: from a whisker along a chord to a whisker.
-/
import Canon.Lemmas.Surface.NormalRealisation.HalfArc
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Arcs of the triangle between two whiskers

Let `P` be a point of the side `k` of the triangle and `Q` a point of another side `l`, and let
`y` and `z` be smooth paths of the triangle which start at `P` and at `Q` and leave the sides
with positive speed.  The *full arc* follows `y` at first, then the chord from `P` to `Q`, and
at the end the path `z` backwards: it is the half arc from `P` towards `Q` up to the parameter
`1 / 2` and the half arc from `Q` towards `P`, run backwards, from there on.  The two half arcs
agree on the middle part of the chord.

## Main definitions

* `Surface.HalfArc.fullArc k l P Q y z ε`: the full arc.

## Main statements

* `Surface.HalfArc.contDiffAt_fullArc`, `Surface.HalfArc.deriv_fullArc_ne_zero`,
  `Surface.HalfArc.fullArc_pos`: the full arc is smooth and regular and runs in the open
  triangle between its ends.
* `Surface.HalfArc.injOn_fullArc`: the full arc does not cross itself.
* `Surface.HalfArc.fullArc_mem_thickening`: the full arc stays near the chord.
* `Surface.HalfArc.exists_pos_forall_isData`: a path which leaves a side with positive speed is
  the data of a half arc for all small sizes, and stays near its starting point.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace HalfArc

/-- The arc from the point `P` of the side `k` to the point `Q` of the side `l`: the half arc
from `P` towards `Q` along `y` up to the parameter `1 / 2`, and then the half arc from `Q`
towards `P` along `z`, run backwards. -/
def fullArc (k l : Fin 3) (P Q : Fin 3 → ℝ) (y z : ℝ → Fin 3 → ℝ) (ε s : ℝ) : Fin 3 → ℝ :=
  if s ≤ 1 / 2 then arc k P Q y ε s else arc l Q P z ε (1 - s)

variable {k l : Fin 3} {P Q : Fin 3 → ℝ} {y z : ℝ → Fin 3 → ℝ} {ε s : ℝ}

/-- Up to the parameter `1 - ε` the full arc is the half arc from `P`. -/
theorem fullArc_of_le (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hs : s ≤ 1 - ε) :
    fullArc k l P Q y z ε s = arc k P Q y ε s := by
  unfold fullArc
  split_ifs with h
  · rfl
  · have h1 : ε ≤ 1 - s := by linarith
    have h2 : ε ≤ s := by linarith
    rw [arc_of_ge' hε h1, arc_of_ge' hε h2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- From the parameter `ε` on the full arc is the half arc from `Q`, run backwards. -/
theorem fullArc_of_ge (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hs : ε ≤ s) :
    fullArc k l P Q y z ε s = arc l Q P z ε (1 - s) := by
  unfold fullArc
  split_ifs with h
  · have h1 : ε ≤ 1 - s := by linarith
    rw [arc_of_ge' hε h1, arc_of_ge' hε hs]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · rfl

section Data

variable (hk : IsData k P Q y ε) (hl : IsData l Q P z ε)
include hk hl

omit hl in
/-- The full arc starts at `P`. -/
theorem fullArc_zero : fullArc k l P Q y z ε 0 = P := by
  rw [fullArc_of_le hk.eps_pos hk.eps_le (by linarith [hk.eps_le]), hk.arc_zero]

/-- The full arc ends at `Q`. -/
theorem fullArc_one : fullArc k l P Q y z ε 1 = Q := by
  rw [fullArc_of_ge hk.eps_pos hk.eps_le (by linarith [hk.eps_le]), sub_self, hl.arc_zero]

omit hl in
/-- Up to the parameter `ε / 4` the full arc is the path `y`. -/
theorem fullArc_of_le_quarter (hs : s ≤ ε / 4) : fullArc k l P Q y z ε s = y s := by
  rw [fullArc_of_le hk.eps_pos hk.eps_le (by linarith [hk.eps_le, hk.eps_pos]),
    arc_of_le hk.eps_pos hs]

omit hl in
/-- From the parameter `1 - ε / 4` on the full arc is the path `z`, run backwards. -/
theorem fullArc_of_ge_quarter (hs : 1 - ε / 4 ≤ s) : fullArc k l P Q y z ε s = z (1 - s) := by
  rw [fullArc_of_ge hk.eps_pos hk.eps_le (by linarith [hk.eps_le, hk.eps_pos]),
    arc_of_le hk.eps_pos (by linarith)]

/-- The full arc is smooth between its ends. -/
theorem contDiffAt_fullArc (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fullArc k l P Q y z ε) s := by
  rcases lt_or_ge s (1 - ε) with h | h
  · refine (hk.contDiffAt_arc hs).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact fullArc_of_le hk.eps_pos hk.eps_le (le_of_lt hx)
  · have hε := hk.eps_pos
    have hε' := hk.eps_le
    have h1 : ContDiffAt ℝ ∞ (arc l Q P z ε) (1 - s) :=
      hl.contDiffAt_arc ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : ContDiffAt ℝ ∞ (fun x : ℝ => arc l Q P z ε (1 - x)) s :=
      h1.comp s (contDiffAt_const.sub contDiffAt_id)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show ε < s by linarith)] with x hx
    exact fullArc_of_ge hε hε' (le_of_lt hx)

/-- The full arc is regular between its ends. -/
theorem deriv_fullArc_ne_zero (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (fullArc k l P Q y z ε) s ≠ 0 := by
  rcases lt_or_ge s (1 - ε) with h | h
  · have h1 : fullArc k l P Q y z ε =ᶠ[𝓝 s] arc k P Q y ε := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact fullArc_of_le hk.eps_pos hk.eps_le (le_of_lt hx)
    rw [h1.deriv_eq]
    exact hk.deriv_arc_ne_zero hs
  · have hε := hk.eps_pos
    have hε' := hk.eps_le
    have h1 : fullArc k l P Q y z ε =ᶠ[𝓝 s] fun x : ℝ => arc l Q P z ε (1 - x) := by
      filter_upwards [Ioi_mem_nhds (show ε < s by linarith)] with x hx
      exact fullArc_of_ge hε hε' (le_of_lt hx)
    rw [h1.deriv_eq, deriv_comp_const_sub, neg_ne_zero]
    exact hl.deriv_arc_ne_zero ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Between its ends the full arc runs in the open triangle. -/
theorem fullArc_pos (hs : s ∈ Ioo (0 : ℝ) 1) (i : Fin 3) : 0 < fullArc k l P Q y z ε s i := by
  rcases le_or_gt s (1 - ε) with h | h
  · rw [fullArc_of_le hk.eps_pos hk.eps_le h]
    exact hk.arc_pos hs i
  · rw [fullArc_of_ge hk.eps_pos hk.eps_le (by linarith [hk.eps_le])]
    exact hl.arc_pos ⟨by linarith [hs.2], by linarith [hs.1]⟩ i

/-- The full arc runs in the ideal triangle. -/
theorem fullArc_mem (hs : s ∈ Icc (0 : ℝ) 1) : fullArc k l P Q y z ε s ∈ idealTriangle := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0, fullArc_zero hk]
    exact hk.left_mem
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · rw [h1, fullArc_one hk hl]
    exact hk.right_mem
  rcases le_or_gt s (1 - ε) with h | h
  · rw [fullArc_of_le hk.eps_pos hk.eps_le h]
    exact hk.arc_mem ⟨h0, h1⟩
  · rw [fullArc_of_ge hk.eps_pos hk.eps_le (by linarith [hk.eps_le])]
    exact hl.arc_mem ⟨by linarith, by linarith⟩

/-- The full arc is continuous up to its ends. -/
theorem continuousOn_fullArc : ContinuousOn (fullArc k l P Q y z ε) (Icc 0 1) := by
  have hε := hk.eps_pos
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · subst h0
    have hy : ContinuousWithinAt y (Icc 0 1) 0 := hk.contDiffOn.continuousOn 0 hs
    refine hy.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))]
        with x hx
      exact fullArc_of_le_quarter hk (le_of_lt hx)
    · exact fullArc_of_le_quarter hk (by linarith)
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · subst h1
    have hz : ContinuousWithinAt z (Icc 0 1) (1 - 1) := by
      rw [sub_self]
      exact hl.contDiffOn.continuousOn 0 (left_mem_Icc.2 zero_le_one)
    have hsub : ContinuousWithinAt (fun x : ℝ => 1 - x) (Icc 0 1) 1 :=
      (continuous_const.sub continuous_id).continuousWithinAt
    have hmaps : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hcomp : ContinuousWithinAt (fun x : ℝ => z (1 - x)) (Icc 0 1) 1 :=
      ContinuousWithinAt.comp (g := z) (f := fun x : ℝ => 1 - x) hz hsub hmaps
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show 1 - ε / 4 < (1 : ℝ) by linarith))] with x hx
      exact fullArc_of_ge_quarter hk (le_of_lt hx)
    · exact fullArc_of_ge_quarter hk (by linarith)
  · exact ((contDiffAt_fullArc hk hl ⟨h0, h1⟩).continuousAt).continuousWithinAt

/-- **The full arc does not cross itself**, if the path `z` stays above half of the height of
`Q` over the side `k` on `[0, ε]`. -/
theorem injOn_fullArc (hz : ∀ u ∈ Icc (0 : ℝ) ε, Q (k + 2) / 2 < z u (k + 2)) :
    InjOn (fullArc k l P Q y z ε) (Icc 0 1) := by
  have hε := hk.eps_pos
  have hε' := hk.eps_le
  have hQ := hk.right_pos
  -- the two ends of the arc are at different heights above the side `k`
  have key : ∀ s s' : ℝ, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → s < ε → 1 - ε < s' →
      fullArc k l P Q y z ε s ≠ fullArc k l P Q y z ε s' := by
    intro s s' hs hs' h1 h2 heq
    have e1 : fullArc k l P Q y z ε s (k + 2) ≤ Q (k + 2) * (3 / 8) := by
      rw [fullArc_of_le hε hε' (by linarith), arc_apply_add_two hε hk.left_side hQ.ne']
      exact mul_le_mul_of_nonneg_left (hk.param_le_of_le hs.1 h1.le) hQ.le
    have e2 : Q (k + 2) * (3 / 8) < fullArc k l P Q y z ε s' (k + 2) := by
      rw [fullArc_of_ge hε hε' (by linarith)]
      have hu : 1 - s' ∈ Icc (0 : ℝ) ε := ⟨by linarith [hs'.2], by linarith⟩
      have hp := hl.param_le_of_le hu.1 hu.2
      have hzu := hz _ hu
      have hc0 := cutIn_nonneg ε (1 - s')
      have hc1 := cutIn_le_one ε (1 - s')
      simp only [arc, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hk.left_side]
      have h3 : Q (k + 2) * (5 / 8) ≤ Q (k + 2) + param l P z ε (1 - s') * (0 - Q (k + 2)) := by
        nlinarith
      have h4 : cutIn ε (1 - s') * (Q (k + 2) * (5 / 8)) ≤
          cutIn ε (1 - s') * (Q (k + 2) + param l P z ε (1 - s') * (0 - Q (k + 2))) :=
        mul_le_mul_of_nonneg_left h3 hc0
      have h5 : (1 - cutIn ε (1 - s')) * (Q (k + 2) / 2) ≤
          (1 - cutIn ε (1 - s')) * z (1 - s') (k + 2) :=
        mul_le_mul_of_nonneg_left hzu.le (by linarith)
      nlinarith
    rw [heq] at e1
    linarith
  intro s hs s' hs' heq
  by_cases h1 : s ≤ 1 - ε ∧ s' ≤ 1 - ε
  · rw [fullArc_of_le hε hε' h1.1, fullArc_of_le hε hε' h1.2] at heq
    have h2 := congrFun heq (k + 2)
    rw [arc_apply_add_two hε hk.left_side hQ.ne', arc_apply_add_two hε hk.left_side hQ.ne'] at h2
    exact hk.strictMonoOn_param.injOn hs hs' (mul_left_cancel₀ hQ.ne' h2)
  by_cases h2 : ε ≤ s ∧ ε ≤ s'
  · rw [fullArc_of_ge hε hε' h2.1, fullArc_of_ge hε hε' h2.2] at heq
    have h3 := congrFun heq (l + 2)
    have hP := hl.right_pos
    rw [arc_apply_add_two hε hl.left_side hP.ne', arc_apply_add_two hε hl.left_side hP.ne'] at h3
    have m1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have m2 : 1 - s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    have h4 := hl.strictMonoOn_param.injOn m1 m2 (mul_left_cancel₀ hP.ne' h3)
    linarith
  exfalso
  rw [not_and_or, not_le, not_le] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · linarith
    · exact key s' s hs' hs h2 h1 heq.symm
  · rcases h2 with h2 | h2
    · exact key s s' hs hs' h2 h1 heq
    · linarith

/-- **The full arc stays near the chord**: if on `[0, ε / 2]` the paths `y` and `z` and the
points of the chord at their heights stay in the balls of radius `r` around `P` and `Q`, then
the full arc stays in the `r`-neighbourhood of the chord. -/
theorem fullArc_mem_thickening {r : ℝ} (hr : 0 < r)
    (hy : ∀ u ∈ Icc (0 : ℝ) (ε / 2), dist (y u) P < r ∧
      dist (P + (y u (k + 2) / Q (k + 2)) • (Q - P)) P < r)
    (hz : ∀ u ∈ Icc (0 : ℝ) (ε / 2), dist (z u) Q < r ∧
      dist (Q + (z u (l + 2) / P (l + 2)) • (P - Q)) Q < r)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    fullArc k l P Q y z ε s ∈ Metric.thickening r (segment ℝ P Q) := by
  have hε := hk.eps_pos
  have hε' := hk.eps_le
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt s (ε / 2) with h1 | h1
  · refine ⟨P, left_mem_segment ℝ P Q, ?_⟩
    rw [fullArc_of_le hε hε' (by linarith)]
    exact hk.dist_arc_lt h1 (hy s ⟨hs.1, h1⟩).1 (hy s ⟨hs.1, h1⟩).2
  rcases le_or_gt (1 - ε / 2) s with h2 | h2
  · refine ⟨Q, right_mem_segment ℝ P Q, ?_⟩
    rw [fullArc_of_ge hε hε' (by linarith)]
    have hu : 1 - s ∈ Icc (0 : ℝ) (ε / 2) := ⟨by linarith [hs.2], by linarith⟩
    exact hl.dist_arc_lt hu.2 (hz _ hu).1 (hz _ hu).2
  · refine ⟨fullArc k l P Q y z ε s, ?_, by rw [dist_self]; exact hr⟩
    rcases le_or_gt s (1 - ε) with h3 | h3
    · rw [fullArc_of_le hε hε' h3, arc_of_ge hε h1.le, segment_eq_image']
      exact ⟨param k Q y ε s, ⟨(hk.param_pos ⟨by linarith, hs.2⟩).le,
        by linarith [hk.param_le hs]⟩, rfl⟩
    · have hu : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [fullArc_of_ge hε hε' (by linarith), arc_of_ge hε (by linarith), segment_symm,
        segment_eq_image']
      exact ⟨param l P z ε (1 - s), ⟨(hl.param_pos ⟨by linarith, hu.2⟩).le,
        by linarith [hl.param_le hu]⟩, rfl⟩

end Data

/-- A property which holds near `0` in `[0, 1]` holds on a whole interval `[0, δ]`. -/
theorem exists_pos_forall_mem_Icc {p : ℝ → Prop} (h : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, p u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) δ, p u := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun u hu => hsub ⟨?_, hu.1, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2, min_le_left (δ / 2) 1]
  · exact hu.2.trans (min_le_right _ _)

/-- **A whisker is the data of a half arc, for all small sizes.**  Let `y` be a smooth path of
the triangle which starts at the point `P` of the side `k`, runs in the open triangle afterwards
and leaves the side with positive speed, and let `Q` be a point of the triangle off the side
`k`.  Then for every radius `r > 0` there is a `δ > 0` such that for every size `ε ≤ δ`, the
path is the data of a half arc of size `ε` towards `Q`, and on `[0, ε]` the path and the points
of the chord at its heights stay in the ball of radius `r` around `P`. -/
theorem exists_pos_forall_isData (hP : P ∈ idealTriangle) (hQ : Q ∈ idealTriangle)
    (hPk : P (k + 2) = 0) (hQk : 0 < Q (k + 2)) (hy : ContDiffOn ℝ ∞ y (Icc 0 1)) (h0 : y 0 = P)
    (hmem : ∀ x ∈ Icc (0 : ℝ) 1, y x ∈ idealTriangle)
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y x i)
    (hd : 0 < derivWithin (fun x => y x (k + 2)) (Icc 0 1) 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → IsData k P Q y ε ∧
      ∀ u ∈ Icc (0 : ℝ) ε, dist (y u) P < r ∧
        dist (P + (y u (k + 2) / Q (k + 2)) • (Q - P)) P < r := by
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hyc : ContinuousWithinAt y (Icc 0 1) 0 := hy.continuousOn 0 hmem0
  have hyk : ContinuousWithinAt (fun x => y x (k + 2)) (Icc 0 1) 0 :=
    (continuous_apply (k + 2)).continuousAt.comp_continuousWithinAt hyc
  have hyk0 : y 0 (k + 2) = 0 := by rw [h0, hPk]
  -- the derivative of the height stays positive
  have hdc : ContinuousOn (derivWithin (fun x => y x (k + 2)) (Icc 0 1)) (Icc 0 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun x => y x (k + 2)) (Icc 0 1) := contDiffOn_pi.1 hy (k + 2)
    exact h1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have e1 : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, 0 < derivWithin (fun x => y x (k + 2)) (Icc 0 1) u :=
    (hdc 0 hmem0).eventually (lt_mem_nhds hd)
  -- the height stays small
  have e2 : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, y u (k + 2) < Q (k + 2) / 4 :=
    hyk.eventually (gt_mem_nhds (by show y 0 (k + 2) < _; rw [hyk0]; linarith))
  -- the path stays near its start
  have e3 : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, dist (y u) P < r := by
    have h1 : ContinuousWithinAt (fun u => dist (y u) P) (Icc 0 1) 0 :=
      hyc.dist continuousWithinAt_const
    exact h1.eventually (gt_mem_nhds (by show dist (y 0) P < r; rw [h0, dist_self]; exact hr))
  -- the points of the chord at the heights of the path stay near its start
  have e4 : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0,
      dist (P + (y u (k + 2) / Q (k + 2)) • (Q - P)) P < r := by
    have h1 : ContinuousWithinAt (fun u => dist (P + (y u (k + 2) / Q (k + 2)) • (Q - P)) P)
        (Icc 0 1) 0 :=
      (continuousWithinAt_const.add ((hyk.div_const _).smul continuousWithinAt_const)).dist
        continuousWithinAt_const
    refine h1.eventually (gt_mem_nhds ?_)
    show dist (P + (y 0 (k + 2) / Q (k + 2)) • (Q - P)) P < r
    rw [hyk0, zero_div, zero_smul, add_zero, dist_self]
    exact hr
  obtain ⟨δ, hδ, hall⟩ := exists_pos_forall_mem_Icc (((e1.and e2).and e3).and e4)
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun ε hε hεδ => ?_⟩
  have hsub : Icc (0 : ℝ) ε ⊆ Icc (0 : ℝ) δ := Icc_subset_Icc_right (hεδ.trans (min_le_left _ _))
  refine ⟨⟨hε, hεδ.trans (min_le_right _ _), hP, hQ, hPk, hQk, hy, h0, hmem, hpos,
    fun x hx => (hall x (hsub hx)).1.1.1, fun x hx => (hall x (hsub hx)).1.1.2.le⟩,
    fun u hu => ⟨(hall u (hsub hu)).1.2, (hall u (hsub hu)).2⟩⟩

end HalfArc

end Surface
