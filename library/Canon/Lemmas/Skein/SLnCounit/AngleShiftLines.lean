/-
Pictures with the legs on descending lines.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftRay

/-!
# Descending lines

The vertical line with the coordinate `X`, run downwards at unit speed from the height `1`, is
described in polar coordinates so that it becomes a ray far away; two such lines keep their order
of angles on every circle.  Rays through the points of a row are moved to these lines, and the
first parts of the lines are slid to other places of the row.

## Main definitions

* `Skein.SLnCounit.lineRadius`, `Skein.SLnCounit.lineAngle`: the lines in polar coordinates.
* `Skein.SLnCounit.linesPicture`, `Skein.SLnCounit.straightPicture`: the pictures.

## Main results

* `Skein.SLnCounit.lineAngle_lt`: the order of two lines.
* `Skein.SLnCounit.bentVal_straightPicture`: the value bent by a straight picture.
-/

open CategoryTheory Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The distance on the line with the coordinate `X` at the time `s`, blended to the time between
the times `2` and `3`. -/
def lineRadius (X s : ℝ) : ℝ :=
  (1 - smoothStep 2 3 s) * √(X ^ 2 + (s - 1) ^ 2) + smoothStep 2 3 s * s

/-- The depth below the vertex at the time `s`, kept positive before the time `21/20`. -/
def lineGap (s : ℝ) : ℝ :=
  1 / 100 + (s - 1 - 1 / 100) * smoothStep 1 (21 / 20) s

/-- The angle on the line with the coordinate `X` at the time `s`. -/
def lineAngle (X s : ℝ) : ℝ :=
  rayAngle X (lineGap s)

variable {X : ℝ}

/-- Up to the time `2` it is the distance on the line. -/
theorem lineRadius_of_le {s : ℝ} (h : s ≤ 2) : lineRadius X s = √(X ^ 2 + (s - 1) ^ 2) := by
  simp [lineRadius, smoothStep_of_le (show (2 : ℝ) < 3 by norm_num) h]

/-- From the time `3` on it is the time. -/
theorem lineRadius_of_ge {s : ℝ} (h : 3 ≤ s) : lineRadius X s = s := by
  simp [lineRadius, smoothStep_of_ge (show (2 : ℝ) < 3 by norm_num) h]

/-- The distance is positive off the axis. -/
theorem lineRadius_pos (hX : X ≠ 0) (s : ℝ) : 0 < lineRadius X s := by
  have h : 0 < √(X ^ 2 + (s - 1) ^ 2) :=
    sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hX) (sq_nonneg _))
  rcases le_or_gt s 2 with hs | hs
  · rwa [lineRadius_of_le hs]
  · rcases eq_or_lt_of_le (smoothStep_nonneg 2 3 s) with e | e
    · simp [lineRadius, ← e, h]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (smoothStep_le_one 2 3 s)) h.le)
        (mul_pos e (by linarith))

/-- After the time `1` the distance is at most the time. -/
theorem sqrt_le_of_one_le (hX : |X| ≤ 1) {s : ℝ} (hs : 1 ≤ s) :
    √(X ^ 2 + (s - 1) ^ 2) ≤ s := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  nlinarith [abs_le.1 hX]

/-- The distance is smooth off the axis. -/
theorem contDiff_lineRadius (hX : X ≠ 0) : ContDiff ℝ ∞ (lineRadius X) :=
  ((contDiff_const.sub (contDiff_smoothStep 2 3)).mul
    ((by fun_prop : ContDiff ℝ ∞ fun s : ℝ => X ^ 2 + (s - 1) ^ 2).sqrt fun s =>
      (add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hX) (sq_nonneg _)).ne')).add
    ((contDiff_smoothStep 2 3).mul contDiff_id)

/-- After the time `1` the distance increases with positive speed. -/
theorem deriv_lineRadius_pos (hX : X ≠ 0) (hX' : |X| ≤ 1) {s : ℝ} (hs : 1 < s) :
    0 < deriv (lineRadius X) s := by
  have hpos : 0 < X ^ 2 + (s - 1) ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hX) (sq_nonneg _)
  have hS : HasDerivAt (smoothStep 2 3) (deriv (smoothStep 2 3) s) s :=
    ((contDiff_smoothStep 2 3).differentiable (by simp) s).hasDerivAt
  have hq : HasDerivAt (fun s : ℝ => X ^ 2 + (s - 1) ^ 2) (2 * (s - 1)) s := by
    simpa using ((((hasDerivAt_id s).sub_const 1).pow 2).const_add (X ^ 2))
  have hd := ((hS.const_sub 1).mul (hq.sqrt hpos.ne')).add (hS.mul (hasDerivAt_id s))
  rw [show deriv (lineRadius X) s = _ from hd.deriv]
  have h0 : 0 ≤ deriv (smoothStep 2 3) s :=
    ((smoothTransition.monotone).comp fun a b hab => by
      linarith).deriv_nonneg
  have h1 := sqrt_le_of_one_le hX' hs.le
  have h2 : 0 < 2 * (s - 1) / (2 * √(X ^ 2 + (s - 1) ^ 2)) := by positivity
  have h3 := mul_nonneg (sub_nonneg.2 (smoothStep_le_one 2 3 s)) h2.le
  have h4 := smoothStep_nonneg 2 3 s
  simp only [id]
  rcases eq_or_lt_of_le h4 with e | e
  · rw [← e]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- After the time `1` the distance is strictly increasing. -/
theorem strictMonoOn_lineRadius (hX : X ≠ 0) (hX' : |X| ≤ 1) :
    StrictMonoOn (lineRadius X) (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (contDiff_lineRadius hX).continuous.continuousOn
    fun s hs => deriv_lineRadius_pos hX hX' (by simpa using hs)

/-- The depth is positive. -/
theorem lineGap_pos (s : ℝ) : 0 < lineGap s := by
  have h0 := smoothStep_nonneg 1 (21 / 20) s
  have h1 := smoothStep_le_one 1 (21 / 20) s
  rcases le_or_gt s 1 with h | h
  · simp [lineGap, smoothStep_of_le (show (1 : ℝ) < 21 / 20 by norm_num) h]
  · simp only [lineGap]
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]
      norm_num
    · nlinarith [mul_pos (sub_pos.2 h) e]

/-- From the time `21/20` on the depth is that of the line. -/
theorem lineGap_of_ge {s : ℝ} (h : 21 / 20 ≤ s) : lineGap s = s - 1 := by
  simp [lineGap, smoothStep_of_ge (show (1 : ℝ) < 21 / 20 by norm_num) h]

/-- The angle is smooth. -/
theorem contDiff_lineAngle (X : ℝ) : ContDiff ℝ ∞ (lineAngle X) :=
  contDiff_const.add (contDiff_arctan.comp (contDiff_const.div
    (contDiff_const.add (((contDiff_id.sub contDiff_const).sub contDiff_const).mul
      (contDiff_smoothStep _ _))) fun s => (lineGap_pos s).ne'))

/-- Between the times `21/20` and `2` the polar point runs down the line. -/
theorem polarPoint_line {s : ℝ} (h1 : 21 / 20 ≤ s) (h2 : s ≤ 2) :
    polarPoint (lineRadius X s) (lineAngle X s) = (X, 1 - s) := by
  rw [lineRadius_of_le h2, lineAngle, lineGap_of_ge h1, polarPoint_rayAngle (by linarith), neg_sub]

/-- **On every circle the lines keep their order.** -/
theorem lineAngle_lt {X' : ℝ} (hX : |X| ≤ 1) (h : X < X') (h' : X' < 0) {s t : ℝ}
    (hs : 21 / 20 ≤ s) (ht : 21 / 20 ≤ t) (he : lineRadius X s = lineRadius X' t) :
    lineAngle X s < lineAngle X' t ∧ lineAngle X' t < lineAngle X s + 2 * π := by
  have hle : lineRadius X' t ≤ lineRadius X t := by
    refine add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_)
      (sub_nonneg.2 (smoothStep_le_one 2 3 t))) le_rfl
    nlinarith
  have hst : s ≤ t := by
    by_contra hlt
    have := strictMonoOn_lineRadius (h.trans h').ne hX (mem_Ici.2 (by linarith))
      (mem_Ici.2 (by linarith)) (lt_of_not_ge hlt)
    linarith
  have hdiv : X / (s - 1) < X' / (t - 1) := by
    calc X / (s - 1) ≤ X / (t - 1) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
      _ < X' / (t - 1) := div_lt_div_of_pos_right h (by linarith)
  refine ⟨?_, ?_⟩
  · rw [lineAngle, lineAngle, lineGap_of_ge hs, lineGap_of_ge ht]
    exact add_lt_add_right (arctan_strictMono hdiv) _
  · linarith [(rayAngle_mem X (lineGap s)).1, (rayAngle_mem X' (lineGap t)).2, pi_pos,
      show lineAngle X s = rayAngle X (lineGap s) from rfl,
      show lineAngle X' t = rayAngle X' (lineGap t) from rfl]

/-- The angle on the ray through the point `(X, -d)`, moved by `t` to that on the line. -/
def lineMix (X d t s : ℝ) : ℝ :=
  (1 - t) * rayAngle X d + t * lineAngle X s

/-- The moved angle is smooth. -/
theorem contDiff_lineMix (X d : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => lineMix X d q.1 q.2 :=
  ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
    (contDiff_fst.mul ((contDiff_lineAngle X).comp contDiff_snd))

/-- Left of the vertex the angle on a ray below it lies in a quarter turn. -/
theorem rayAngle_mem_of_neg {d : ℝ} (hX : X < 0) (hd : 0 < d) :
    rayAngle X d ∈ Ioo (-π) (-(π / 2)) := by
  have h := arctan_lt_zero.2 (div_neg_of_neg_of_pos hX hd)
  exact ⟨(rayAngle_mem _ _).1, by simp only [rayAngle]; linarith⟩

variable {d t s : ℝ}

/-- The moved angle lies between that of the ray and the downward direction. -/
theorem lineMix_mem (hX : X < 0) (hd : 1 / 20 ≤ d) (ht : t ∈ Icc (0 : ℝ) 1) (hs : 1 + d ≤ s) :
    lineMix X d t s ∈ Icc (rayAngle X d) (-(π / 2)) := by
  have h1 : rayAngle X d ≤ lineAngle X s := by
    refine add_le_add le_rfl (arctan_strictMono.monotone ?_)
    rw [lineGap_of_ge (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 := (rayAngle_mem_of_neg hX (show 0 < d by linarith)).2
  have h3 : lineAngle X s ≤ -(π / 2) := (rayAngle_mem_of_neg hX (lineGap_pos s)).2.le
  constructor <;> simp only [lineMix] <;>
    nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h1), mul_nonneg ht.1 (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h2.le)]

/-- The moved curve starts at the point of the ray. -/
theorem polarPoint_lineMix_start (hd : 1 / 20 ≤ d) (hd' : d ≤ 1) (t : ℝ) :
    polarPoint (lineRadius X (1 + d)) (lineMix X d t (1 + d)) = (X, -d) := by
  rw [lineRadius_of_le (by linarith), lineMix, lineAngle, lineGap_of_ge (by linarith),
    add_sub_cancel_left, ← add_mul, sub_add_cancel, one_mul, polarPoint_rayAngle (by linarith)]

/-- **After its start the moved curve is lower than its start.** -/
theorem lineMix_below (hX : X < 0) (hX' : |X| ≤ 1) (hd : 1 / 20 ≤ d) (hd' : d ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : 1 + d < s) :
    lineRadius X s * sin (lineMix X d t s) < -d := by
  obtain ⟨a1, a2⟩ := lineMix_mem hX hd ht hs.le
  obtain ⟨b1, b2⟩ := rayAngle_mem_of_neg hX (show 0 < d by linarith)
  have e : ∀ x, sin x = sin (-π - x) := fun x => by
    rw [show -π - x = -(π + x) by ring, sin_neg, add_comm π x, sin_add_pi, neg_neg]
  have h1 : sin (lineMix X d t s) ≤ sin (rayAngle X d) := by
    rw [e (lineMix X d t s), e (rayAngle X d)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) (by linarith)
  have h2 : lineRadius X (1 + d) * sin (rayAngle X d) = -d := by
    have := congrArg Prod.snd (polarPoint_lineMix_start (X := X) hd hd' 0)
    simpa [lineMix, polarPoint] using this
  have h3 := strictMonoOn_lineRadius hX.ne hX' (show 1 + d ∈ Ici 1 by simp; linarith)
    (mem_Ici.2 (by linarith)) hs
  have h4 : sin (rayAngle X d) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) b1
  nlinarith [mul_le_mul_of_nonneg_left h1 (lineRadius_pos hX.ne s).le]

/-- At its start the moved curve descends. -/
theorem lineMix_descends (hX : X < 0) (hX' : |X| ≤ 1) (hd : 1 / 10 ≤ d) (hd' : d ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    (deriv (fun s => polarPoint (lineRadius X s) (turnTo θ (lineMix X d t s) (lineRadius X s)))
      (1 + d)).2 < 0 := by
  have hsmall : lineRadius X (1 + d) < 4 := by
    rw [lineRadius_of_le (by linarith)]
    linarith [sqrt_le_of_one_le hX' (show (1 : ℝ) ≤ 1 + d by linarith)]
  have hTs : ContDiff ℝ ∞ (lineMix X d t) :=
    (contDiff_lineMix X d).comp (contDiff_const.prodMk contDiff_id)
  have hev : (fun s => polarPoint (lineRadius X s) (turnTo θ (lineMix X d t s) (lineRadius X s)))
      =ᶠ[𝓝 (1 + d)] fun s => polarPoint (lineRadius X s) (lineMix X d t s) := by
    filter_upwards [(contDiff_lineRadius hX.ne).continuous.continuousAt.eventually
      (eventually_lt_nhds hsmall)] with u hu
    rw [turnTo_of_le _ _ hu.le]
  rw [hev.deriv_eq, (hasDerivAt_polarPoint
    ((contDiff_lineRadius hX.ne).differentiable (by simp) _).hasDerivAt
    (hTs.differentiable (by simp) _).hasDerivAt).deriv]
  obtain ⟨a1, a2⟩ := lineMix_mem hX (show 1 / 20 ≤ d by linarith) ht le_rfl
  have b1 := (rayAngle_mem_of_neg hX (show 0 < d by linarith)).1
  have hdR := deriv_lineRadius_pos hX.ne hX' (show 1 < 1 + d by linarith)
  have hsin := sin_neg_of_neg_of_neg_pi_lt (x := lineMix X d t (1 + d))
    (by linarith [pi_pos]) (by linarith)
  have hcos : cos (lineMix X d t (1 + d)) ≤ 0 := by
    have := cos_nonneg_of_mem_Icc (x := lineMix X d t (1 + d) + π)
      ⟨by linarith [pi_pos], by linarith⟩
    rw [cos_add_pi] at this
    linarith
  have hdT : 0 ≤ deriv (lineMix X d t) (1 + d) := by
    have hline : HasDerivAt (fun s => -(π / 2) + arctan (X / (s - 1)))
        (1 / (1 + (X / (1 + d - 1)) ^ 2) *
          ((0 * (1 + d - 1) - X * 1) / (1 + d - 1) ^ 2)) (1 + d) :=
      (((hasDerivAt_const _ X).div ((hasDerivAt_id _).sub_const 1)
        (by simp; linarith)).arctan).const_add _
    have hev : lineMix X d t =ᶠ[𝓝 (1 + d)]
        fun s => (1 - t) * rayAngle X d + t * (-(π / 2) + arctan (X / (s - 1))) := by
      filter_upwards [eventually_gt_nhds (show 21 / 20 < 1 + d by linarith)] with u hu
      simp only [lineMix, lineAngle, lineGap_of_ge hu.le]
      rfl
    rw [hev.deriv_eq, ((hline.const_mul t).const_add _).deriv]
    exact mul_nonneg ht.1 (mul_nonneg (by positivity) (div_nonneg (by linarith) (sq_nonneg _)))
  linarith [mul_neg_of_pos_of_neg hdR hsin, mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (lineRadius_pos hX.ne (1 + d)).le hcos) hdT]

/-- From the time `2` on the distance on a line is at least `1`. -/
theorem one_le_lineRadius (hX : X ≠ 0) (hX' : |X| ≤ 1) (hs : 2 ≤ s) : 1 ≤ lineRadius X s := by
  refine le_trans ?_ ((strictMonoOn_lineRadius hX hX').monotoneOn (show (2 : ℝ) ∈ Ici 1 by simp)
    (mem_Ici.2 (by linarith)) hs)
  rw [lineRadius_of_le le_rfl]
  exact Real.one_le_sqrt.2 (by nlinarith)

variable {n : ℕ}

/-- **A criterion for pictures that agree late with a good one**: late means from the time `a`
on, and then from the time `2` on the distance is at least `1`; before, it is less than `1`, and
the curves are disjoint up to the time `2`. -/
theorem isGood_of_late {P Q : LegPicture n} {θ : Fin n → ℝ} (hQ : Q.IsGood θ)
    (hw : 0 < P.width) (hh : 0 < P.height) (hplace : ∀ k, P.place k ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono P.place) (hstart : P.start = Q.start)
    (hsmooth : ∀ k, ContDiff ℝ ∞ (P.curve k))
    (hfirst : ∀ k, P.curve k (P.start k) = P.box (P.place k, 0))
    (hdown : ∀ k, (deriv (P.curve k) (P.start k)).2 < 0) {a : ℝ} (ha : a < 2)
    (hlate : ∀ k s, a ≤ s → P.curve k s = Q.curve k s)
    (hfar : ∀ k s, 2 ≤ s → 1 ≤ (Q.curve k s).1 ^ 2 + (Q.curve k s).2 ^ 2)
    (hnear : ∀ k s, P.start k ≤ s → s ≤ a → (P.curve k s).1 ^ 2 + (P.curve k s).2 ^ 2 < 1)
    (hreg : ∀ k s, P.start k ≤ s → s < 2 → deriv (P.curve k) s ≠ 0)
    (hinj : ∀ k l s t, P.start k ≤ s → s ≤ 2 → P.start l ≤ t → t ≤ 2 →
      P.curve k s = P.curve l t → k = l ∧ s = t)
    (hoff : ∀ k s q, P.start k ≤ s → s ≤ 2 → q ∈ unitSquare → P.curve k s = P.box q →
      s = P.start k)
    (hbox : ∀ q ∈ unitSquare, (P.box q).1 ^ 2 + (P.box q).2 ^ 2 < 1) : P.IsGood θ := by
  have hfar' : ∀ k s, 2 ≤ s → 1 ≤ (P.curve k s).1 ^ 2 + (P.curve k s).2 ^ 2 := fun k s hs => by
    rw [hlate k s (ha.le.trans hs)]
    exact hfar k s hs
  have hsmall : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 1 → ‖p‖ ≤ 5 := fun p hp => by
    rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
    exact max_le (by nlinarith [abs_nonneg p.1, sq_abs p.1, sq_nonneg p.2])
      (by nlinarith [abs_nonneg p.2, sq_abs p.2, sq_nonneg p.1])
  refine
    { width_pos := hw
      height_pos := hh
      place_mem := hplace
      place_strictMono := hmono
      start_le := fun k => hstart ▸ hQ.start_le k
      curve_contDiff := hsmooth
      curve_start := hfirst
      descends := hdown
      ray := fun k s hs => (hlate k s (by linarith)).trans (hQ.ray k s hs)
      regular := fun k s hs => ?_
      disjoint := fun k l s t hs ht e => ?_
      off_box := fun k s q hs hq e => ?_
      curve_bound := fun k s hs => ?_
      box_bound := fun q hq => hsmall _ (hbox q hq) }
  · rcases lt_or_ge s 2 with h2 | h2
    · exact hreg k s hs h2
    · have hev : P.curve k =ᶠ[𝓝 s] Q.curve k := by
        filter_upwards [eventually_gt_nhds (ha.trans_le h2)] with u hu using hlate k u hu.le
      rw [hev.deriv_eq]
      exact hQ.regular k s (hstart ▸ hs)
  · have key : ∀ k l s t, P.start k ≤ s → P.start l ≤ t → s ≤ 2 → 2 < t →
        P.curve k s = P.curve l t → k = l ∧ s = t := by
      intro k l s t hs ht h2 h3 e
      rcases le_or_gt s a with h4 | h4
      · have := hfar' l t h3.le
        rw [← e] at this
        linarith [hnear k s hs h4]
      · rw [hlate k s h4.le, hlate l t (by linarith)] at e
        exact hQ.disjoint k l s t (hstart ▸ hs) (hstart ▸ ht) e
    rcases le_or_gt s 2 with h1 | h1 <;> rcases le_or_gt t 2 with h2 | h2
    · exact hinj k l s t hs h1 ht h2 e
    · exact key k l s t hs ht h1 h2 e
    · obtain ⟨rfl, rfl⟩ := key l k t s ht hs h2 h1 e.symm
      exact ⟨rfl, rfl⟩
    · rw [hlate k s (by linarith), hlate l t (by linarith)] at e
      exact hQ.disjoint k l s t (hstart ▸ hs) (hstart ▸ ht) e
  · rcases le_or_gt s 2 with h2 | h2
    · exact hoff k s q hs h2 hq e
    · have := hfar' k s h2.le
      rw [e] at this
      linarith [hbox q hq]
  · rcases le_or_gt s a with h2 | h2
    · exact hsmall _ (hnear k s hs.1 h2)
    · rw [hlate k s h2.le]
      exact hQ.curve_bound k s ⟨hstart ▸ hs.1, hs.2⟩

/-- The places of a row: increasing points in `(1/16, 1/2)`. -/
structure IsRow (y : Fin n → ℝ) : Prop where
  mem : ∀ k, y k ∈ Ioo (1 / 16 : ℝ) (1 / 2)
  strictMono : StrictMono y

/-- The coordinate of the place `b` of a row in the picture: the vertex is at `5/8`. -/
def rowCoord (b : ℝ) : ℝ :=
  b - 5 / 8

/-- The slide of the first part of a line, complete at the start and over at the time `8/5`. -/
def lineSlide (b s : ℝ) : ℝ :=
  smoothStep (1 / 3) (2 / 3) (51 / 10 - 3 * s) * (1 / 4 - b / 2)

/-- The slide is smooth. -/
theorem contDiff_lineSlide (b : ℝ) : ContDiff ℝ ∞ (lineSlide b) :=
  ((contDiff_smoothStep _ _).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    contDiff_const

/-- The picture of rays through a row, moved by `t` to the descending lines. -/
def linesPicture (θ : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) : LegPicture n where
  corner := (-9 / 16, -11 / 30)
  width := 1 / 2
  height := 1 / 3
  place k := 2 * (rowCoord (y k) + 9 / 16)
  start _ := 41 / 30
  curve k s := polarPoint (lineRadius (rowCoord (y k)) s)
    (turnTo (θ k) (lineMix (rowCoord (y k)) (11 / 30) t s) (lineRadius (rowCoord (y k)) s))

/-- The picture of descending lines with the first parts slid by `t` towards the coupon. -/
def straightPicture (θ : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) : LegPicture n where
  corner := (-9 / 16 + t * (3 / 16), -11 / 30)
  width := 1 / 2
  height := 1 / 3
  place k := (1 - t) * (2 * (rowCoord (y k) + 9 / 16)) + t * y k
  start _ := 41 / 30
  curve k s := (linesPicture θ y 1).curve k s + (t * lineSlide (y k) s, 0)

namespace IsRow

variable {y : Fin n → ℝ} (hy : IsRow y)
include hy

/-- The lines are left of the vertex. -/
theorem rowCoord_mem (k : Fin n) : rowCoord (y k) ∈ Ioo (-9 / 16 : ℝ) (-1 / 8) := by
  have := hy.mem k
  constructor <;> simp only [rowCoord] <;> linarith [this.1, this.2]

/-- The rectangle and the row are data of a ray picture. -/
theorem isRayData : IsRayData ((-9 / 16, -11 / 30) : ℝ × ℝ) (1 / 2) (1 / 3)
    fun k => rowCoord (y k) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun k => ?_, fun k l h => ?_⟩
  · exact ⟨(hy.rowCoord_mem k).1, by linarith [(hy.rowCoord_mem k).2]⟩
  · simp only [rowCoord]
    linarith [hy.strictMono h]

/-- **The pictures of lines are good.** -/
theorem isGood_linesPicture {θ : Fin n → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ k l, θ l < θ k + 2 * π) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (linesPicture θ y t).IsGood θ := by
  set X : Fin n → ℝ := fun k => rowCoord (y k)
  have hX : ∀ k, X k < 0 ∧ |X k| ≤ 1 := fun k => ⟨by linarith [(hy.rowCoord_mem k).2],
    abs_le.2 ⟨by linarith [(hy.rowCoord_mem k).1], by linarith [(hy.rowCoord_mem k).2]⟩⟩
  have e0 : (1 : ℝ) + 11 / 30 = 41 / 30 := by norm_num
  have hd : (1 / 20 : ℝ) ≤ 11 / 30 := by norm_num
  have hd' : (11 / 30 : ℝ) ≤ 1 := by norm_num
  have hR4 : ∀ k s, 1 ≤ s → s ≤ 2 → lineRadius (X k) s ≤ 4 := fun k s h1 h2 => by
    rw [lineRadius_of_le h2]
    linarith [sqrt_le_of_one_le (hX k).2 h1]
  refine isGood_of_polar (R := fun k => lineRadius (X k))
    (T := fun k s => turnTo (θ k) (lineMix (X k) (11 / 30) t s) (lineRadius (X k) s))
    (by simp [linesPicture]) (by simp [linesPicture]) (fun k => ?_) (fun k l hkl => ?_)
    (fun k => by norm_num [linesPicture]) (fun k s => rfl)
    (fun k => ⟨contDiff_lineRadius (hX k).1.ne, contDiffOn_univ.1 (contDiffOn_turnTo _
      ((contDiff_lineMix _ _).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      (contDiff_lineRadius (hX k).1.ne).contDiffOn)⟩)
    (fun k => ?_) (fun k => ?_) (fun k s hs => ?_)
    (fun k s hs => ⟨lineRadius_pos (hX k).1.ne s,
      deriv_lineRadius_pos (hX k).1.ne (hX k).2 ?_⟩)
    (fun k l s u hkl hs hu e => ?_) (fun k s q hs hq e => ?_) (fun q hq => ?_)
  · have := hy.rowCoord_mem k
    simp only [linesPicture]
    constructor <;> linarith [this.1, this.2]
  · simp only [linesPicture, rowCoord]
    linarith [hy.strictMono hkl]
  · have e : (linesPicture θ y t).curve k (41 / 30) = (X k, -(11 / 30)) := by
      refine Eq.trans ?_ (polarPoint_lineMix_start (X := X k) hd hd' t)
      rw [e0]
      exact congrArg (polarPoint _) (turnTo_of_le _ _ (hR4 k _ (by norm_num) (by norm_num)))
    refine e.trans ?_
    simp only [linesPicture, LegPicture.box, X]
    exact Prod.ext (by ring) (by ring)
  · show (deriv (fun s => polarPoint (lineRadius (X k) s) _) (41 / 30)).2 < 0
    rw [← e0]
    exact lineMix_descends (hX k).1 (hX k).2 (by norm_num) hd' ht (θ k)
  · refine ⟨lineRadius_of_ge (by linarith), 0, ?_⟩
    simp [lineRadius_of_ge (show (3 : ℝ) ≤ s by linarith), turnTo_of_ge _ _ hs]
  · exact lt_of_lt_of_le (by norm_num [linesPicture]) hs
  · simp only [linesPicture] at hs hu
    rw [← e]
    exact turnTo_lt ⟨hθ hkl, hθ' k l⟩ (combination_lt_turn ht
      ⟨rayAngle_lt (by norm_num) (hy.isRayData.slot_mono hkl), by
        linarith [(rayAngle_mem (X k) (11 / 30)).1, (rayAngle_mem (X l) (11 / 30)).2, pi_pos]⟩
      (lineAngle_lt (hX k).2 (hy.isRayData.slot_mono hkl) (hX l).1
        (by linarith) (by linarith) e))
  · obtain ⟨hq1, hq2⟩ := hq
    simp only [linesPicture, LegPicture.box] at hs e ⊢
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    by_contra hne
    have hlt : (1 : ℝ) + 11 / 30 < s := e0 ▸ lt_of_le_of_ne hs (Ne.symm hne)
    rcases le_or_gt s 2 with h2 | h2
    · rw [turnTo_of_le _ _ (hR4 k s (by linarith) h2)] at e2
      have := lineMix_below (hX k).1 (hX k).2 hd hd' ht hlt
      simp only [X] at this
      linarith [hq2.1]
    · have h := sq_add_sq_polarPoint (lineRadius (X k) s)
        (turnTo (θ k) (lineMix (X k) (11 / 30) t s) (lineRadius (X k) s))
      simp only [polarPoint, X] at h
      rw [e1, e2] at h
      have := one_le_lineRadius (hX k).1.ne (hX k).2 h2.le
      nlinarith [hq1.1, hq1.2, hq2.1, hq2.2]
  · obtain ⟨hq1, hq2⟩ := hq
    simp only [linesPicture, LegPicture.box, Prod.norm_def, norm_eq_abs]
    exact max_le (abs_le.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)
      (abs_le.2 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩)

/-- Between the times `21/20` and `2` the curves of the picture of lines run down the lines. -/
theorem linesPicture_curve (θ : Fin n → ℝ) (k : Fin n) {s : ℝ} (h1 : 21 / 20 ≤ s) (h2 : s ≤ 2) :
    (linesPicture θ y 1).curve k s = (rowCoord (y k), 1 - s) := by
  have hX1 : |rowCoord (y k)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hy.rowCoord_mem k).1], by linarith [(hy.rowCoord_mem k).2]⟩
  have hR : lineRadius (rowCoord (y k)) s ≤ 4 := by
    rw [lineRadius_of_le h2]
    linarith [sqrt_le_of_one_le hX1 (show (1 : ℝ) ≤ s by linarith)]
  simp [linesPicture, lineMix, turnTo_of_le _ _ hR, polarPoint_line h1 h2]

/-- The slide moves towards the vertex and not past it. -/
theorem lineSlide_mem (k : Fin n) (s : ℝ) :
    lineSlide (y k) s ∈ Icc 0 (1 / 4 - y k / 2) := by
  have := hy.mem k
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (51 / 10 - 3 * s)
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (51 / 10 - 3 * s)
  simp only [lineSlide]
  exact ⟨mul_nonneg h0 (by linarith [this.2]), mul_le_of_le_one_left (by linarith [this.2]) h1⟩

/-- **The straight pictures are good.** -/
theorem isGood_straightPicture {θ : Fin n → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ k l, θ l < θ k + 2 * π) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (straightPicture θ y t).IsGood θ := by
  have hL := hy.isGood_linesPicture hθ hθ' (t := 1) ⟨zero_le_one, le_rfl⟩
  have hcv : ∀ k s, (straightPicture θ y t).curve k s =
      (linesPicture θ y 1).curve k s + (t * lineSlide (y k) s, 0) := fun k s => rfl
  have hearly : ∀ k s, 21 / 20 ≤ s → s ≤ 2 → (straightPicture θ y t).curve k s =
      (rowCoord (y k) + t * lineSlide (y k) s, 1 - s) := fun k s h1 h2 => by
    simp [hcv, hy.linesPicture_curve θ k h1 h2]
  have hxmem : ∀ k s, rowCoord (y k) + t * lineSlide (y k) s ∈ Ioo (-9 / 16 : ℝ) 0 :=
    fun k s => by
      obtain ⟨a, b⟩ := hy.lineSlide_mem k s
      have := hy.mem k
      constructor <;> simp only [rowCoord] <;>
        nlinarith [mul_nonneg ht.1 a, mul_le_mul_of_nonneg_right ht.2 a, this.1, this.2]
  have hs0 : ∀ k, (straightPicture θ y t).start k = 41 / 30 := fun k => rfl
  have hdv : ∀ k s, 21 / 20 < s → s < 2 →
      HasDerivAt ((straightPicture θ y t).curve k) (t * deriv (lineSlide (y k)) s, -1) s := by
    intro k s h1 h2
    refine (((((contDiff_lineSlide (y k)).differentiable (by simp) s).hasDerivAt.const_mul
      t).const_add (rowCoord (y k))).prodMk
        ((hasDerivAt_id s).const_sub 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with u hu using hearly k u hu.1.le hu.2.le
  refine isGood_of_late hL (by simp [straightPicture]) (by simp [straightPicture])
    (fun k => ?_) (fun k l hkl => ?_) rfl (fun k => ?_) (fun k => ?_) (fun k => ?_)
    (a := 8 / 5) (by norm_num) (fun k s hs => ?_) (fun k s hs => ?_) (fun k s h1 h2 => ?_)
    (fun k s h1 h2 => ?_) (fun k l s u hs hs2 hu hu2 e => ?_) (fun k s q hs hs2 hq e => ?_)
    (fun q hq => ?_)
  · have := hy.mem k
    simp only [straightPicture, rowCoord]
    constructor <;> nlinarith [ht.1, ht.2, this.1, this.2]
  · have := hy.strictMono hkl
    simp only [straightPicture, rowCoord]
    nlinarith [ht.1, ht.2, combination_pos (sub_pos.2 this) (sub_pos.2 this) ht]
  · exact (hL.curve_contDiff k).add
      ((contDiff_const.mul (contDiff_lineSlide (y k))).prodMk contDiff_const)
  · rw [hs0, hearly k _ (by norm_num) (by norm_num)]
    simp only [straightPicture, LegPicture.box, lineSlide, rowCoord,
      smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
        (show (2 / 3 : ℝ) ≤ 51 / 10 - 3 * (41 / 30) by norm_num)]
    exact Prod.ext (by ring) (by ring)
  · rw [hs0, (hdv k _ (by norm_num) (by norm_num)).deriv]
    norm_num
  · rw [hcv, lineSlide, smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
      (show 51 / 10 - 3 * s ≤ 1 / 3 by linarith)]
    simp
  · simp only [linesPicture, sq_add_sq_polarPoint]
    have hX := hy.rowCoord_mem k
    nlinarith [one_le_lineRadius (X := rowCoord (y k)) (by linarith [hX.2])
      (abs_le.2 ⟨by linarith [hX.1], by linarith [hX.2]⟩) hs]
  · rw [hs0] at h1
    rw [hearly k s (by linarith) (by linarith)]
    nlinarith [(hxmem k s).1, (hxmem k s).2]
  · rw [hs0] at h1
    rw [(hdv k s (by linarith) h2).deriv]
    exact fun h => by simpa using congrArg Prod.snd h
  · rw [hs0] at hs hu
    rw [hearly k s (by linarith) hs2, hearly l u (by linarith) hu2] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : s = u := by linarith
    refine ⟨hy.strictMono.injective ?_, rfl⟩
    have h0 := smoothStep_nonneg (1 / 3) (2 / 3) (51 / 10 - 3 * s)
    have h1 := smoothStep_le_one (1 / 3) (2 / 3) (51 / 10 - 3 * s)
    have e' : (y k - y l) * (1 - t * smoothStep (1 / 3) (2 / 3) (51 / 10 - 3 * s) / 2) = 0 := by
      simp only [rowCoord, lineSlide] at e1
      linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_right (by
      nlinarith [ht.1, ht.2, mul_le_one₀ ht.2 h0 h1]))
  · rw [hs0] at hs ⊢
    obtain ⟨hq1, hq2⟩ := hq
    rw [hearly k s (by linarith) hs2] at e
    simp only [LegPicture.box, straightPicture] at e
    linarith [(Prod.mk.inj e).2, hq2.1]
  · obtain ⟨hq1, hq2⟩ := hq
    simp only [straightPicture, LegPicture.box]
    nlinarith [ht.1, ht.2, hq1.1, hq1.2, hq2.1, hq2.2]

end IsRow

variable {R : Type u} [CommRing R] [NeZero n] (v : Rˣ) {N : Net n} {D : Drawing N} {C : Choice N}
  {η δ : ℝ} {c : Fin N.vertices} {r : Fin N.vertices → ℝ}

/-- **The straight picture of a row gives the value of the resolved drawing.** -/
theorem bentVal_straightPicture (hB : BentFits D C η c δ r) {y : Fin n → ℝ} (hy : IsRow y) :
    bentVal v D C η c (straightPicture (C.legDirection c) y 1) 1 = shapeVal v D C η := by
  set θ := C.legDirection c
  have hθ := strictMono_legDirection hB.fits.adapted c
  have hθ' := legDirection_lt_add hB.fits.adapted c
  have hX : ∀ k, rowCoord (y k) ≠ 0 := fun k => by linarith [(hy.rowCoord_mem k).2]
  have hlines : IsSmoothPictureFamily (linesPicture θ y) := by
    refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, fun k => contDiffOn_const,
      fun k => ?_⟩
    have hR : ContDiff ℝ ∞ fun q : ℝ × ℝ => lineRadius (rowCoord (y k)) q.2 :=
      (contDiff_lineRadius (hX k)).comp contDiff_snd
    have hT := contDiffOn_turnTo (θ k) (contDiff_lineMix (rowCoord (y k)) (11 / 30)).contDiffOn
      (hR.contDiffOn (s := Icc (0 : ℝ) 1 ×ˢ univ))
    exact (hR.contDiffOn.mul (contDiff_cos.comp_contDiffOn hT)).prodMk
      (hR.contDiffOn.mul (contDiff_sin.comp_contDiffOn hT))
  have hstraight : IsSmoothPictureFamily (straightPicture θ y) := by
    refine ⟨(by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
      ((-9 / 16 + t * (3 / 16) : ℝ), (-11 / 30 : ℝ))).contDiffOn, contDiffOn_const,
      contDiffOn_const, fun k => contDiffOn_const, fun k => ?_⟩
    have hL := (hy.isGood_linesPicture hθ hθ' (t := 1) ⟨zero_le_one, le_rfl⟩).curve_contDiff k
    exact ((hL.comp contDiff_snd).add ((contDiff_fst.mul
      ((contDiff_lineSlide (y k)).comp contDiff_snd)).prodMk contDiff_const)).contDiffOn
  have h1 := hB.bentVal_eq_of_family v hlines (μ := fun _ => 1) contDiff_const fun t ht =>
    ⟨hy.isGood_linesPicture hθ hθ' ht, zero_le_one, le_rfl⟩
  have h2 := hB.bentVal_eq_of_family v hstraight (μ := fun _ => 1) contDiff_const fun t ht =>
    ⟨hy.isGood_straightPicture hθ hθ' ht, zero_le_one, le_rfl⟩
  have e : straightPicture θ y 0 = linesPicture θ y 1 := by
    simp [straightPicture, linesPicture, ← Prod.zero_eq_mk]
  rw [e] at h2
  rw [← h2, ← h1, ← bentVal_rayPicture v hB hy.isRayData]
  refine (hB.bentVal_eq_of_retime v (hy.isRayData.isGood hθ hθ')
    (hy.isGood_linesPicture hθ hθ' ⟨le_rfl, zero_le_one⟩) rfl
    (g := fun k => lineRadius (rowCoord (y k))) (fun k => contDiff_lineRadius (hX k))
    (fun k s hs => deriv_lineRadius_pos (hX k) ?_ ?_) (fun k => ?_)
    (fun k s hs => lineRadius_of_ge (by linarith)) (fun k s => ?_)).symm
  · exact abs_le.2 ⟨by linarith [(hy.rowCoord_mem k).1], by linarith [(hy.rowCoord_mem k).2]⟩
  · exact lt_of_lt_of_le (by norm_num [linesPicture]) hs
  · simp only [rayPicture, linesPicture, lineRadius_of_le (show (41 / 30 : ℝ) ≤ 2 by norm_num)]
    norm_num
  · simp [rayPicture, linesPicture, lineMix, neg_div]


end Skein.SLnCounit

end
