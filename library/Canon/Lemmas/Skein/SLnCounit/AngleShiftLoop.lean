/-
The value bent by a loop and lines.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftSweptPicture

/-!
# Moving rays to a loop and lines

The pictures in which the last leg runs round the vertex and the others down lines are good, and
they give the value of the resolved drawing.

## Main results

* `Skein.SLnCounit.IsSweptRow.isGood_loopPicture`: the pictures are good.
* `Skein.SLnCounit.bentVal_loopPicture`: the value bent by the loop and the lines.
-/

open CategoryTheory Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {μ t s : ℝ}

/-- The increasing distance up to the time `1`. -/
theorem loopRadius_of_le (h : s ≤ 1) : loopRadius s = 7 / 60 + 1 / 5 * (s + 2 / 15) := by
  simp [loopRadius, smoothStep_of_le (show (1 : ℝ) < 11 / 10 by norm_num) h]

/-- From the time `11/10` on it is the distance on the line. -/
theorem loopRadius_of_ge (h : 11 / 10 ≤ s) : loopRadius s = lineRadius (-1 / 2) s := by
  simp [loopRadius, smoothStep_of_ge (show (1 : ℝ) < 11 / 10 by norm_num) h]

/-- After the time `1` the distance on the line `-1/2` is at least `1/2`. -/
theorem half_le_lineRadius (h : 1 ≤ s) : 1 / 2 ≤ lineRadius (-1 / 2) s := by
  refine le_trans ?_ ((strictMonoOn_lineRadius (by norm_num) (by norm_num)).monotoneOn
    (show (1 : ℝ) ∈ Ici 1 by simp) (mem_Ici.2 h) h)
  rw [lineRadius_of_le (by norm_num)]
  norm_num [Real.le_sqrt]

/-- The increasing distance is smooth. -/
theorem contDiff_loopRadius : ContDiff ℝ ∞ loopRadius :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).mul
    (contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const)))).add
    ((contDiff_smoothStep _ _).mul (contDiff_lineRadius (by norm_num)))

/-- The increasing distance increases with positive speed. -/
theorem deriv_loopRadius_pos (s : ℝ) : 0 < deriv loopRadius s := by
  have hS : HasDerivAt (smoothStep 1 (11 / 10)) (deriv (smoothStep 1 (11 / 10)) s) s :=
    ((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt
  have hL : HasDerivAt (lineRadius (-1 / 2)) (deriv (lineRadius (-1 / 2)) s) s :=
    ((contDiff_lineRadius (by norm_num)).differentiable (by simp) s).hasDerivAt
  have hd := ((hS.const_sub 1).mul ((((hasDerivAt_id s).add_const (2 / 15)).const_mul
    (1 / 5)).const_add (7 / 60))).add (hS.mul hL)
  rw [show deriv loopRadius s = _ from hd.deriv]
  have d0 := deriv_smoothStep_nonneg (show (1 : ℝ) < 11 / 10 by norm_num) s
  simp only [id]
  rcases le_or_gt s 1 with h1 | h1
  · have e0 := smoothStep_of_le (show (1 : ℝ) < 11 / 10 by norm_num) h1
    have e1 : deriv (smoothStep 1 (11 / 10)) s = 0 := by
      have hmin : IsLocalMin (smoothStep 1 (11 / 10)) s := Filter.Eventually.of_forall fun v => by
        rw [e0]
        exact smoothStep_nonneg _ _ _
      exact hmin.deriv_eq_zero
    rw [e0, e1]
    norm_num
  · have h0 := smoothStep_nonneg 1 (11 / 10) s
    have h01 := smoothStep_le_one 1 (11 / 10) s
    have hl := deriv_lineRadius_pos (X := -1 / 2) (by norm_num) (by norm_num) h1
    have hprod : 0 ≤ deriv (smoothStep 1 (11 / 10)) s *
        (lineRadius (-1 / 2) s - (7 / 60 + 1 / 5 * (s + 2 / 15))) := by
      rcases le_or_gt s (11 / 10) with h2 | h2
      · exact mul_nonneg d0 (by linarith [half_le_lineRadius h1.le])
      · rw [deriv_smoothStep_of_gt (by norm_num) h2]
        simp
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]
      linarith
    · nlinarith [mul_pos e hl]

/-- The increasing distance is strictly increasing. -/
theorem strictMonoOn_loopRadius : StrictMonoOn loopRadius (Ici (-2 / 15)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_loopRadius.continuous.continuousOn
    fun s _ => deriv_loopRadius_pos s

/-- From the time `13/15` on the loop runs down the line. -/
theorem sqrt_loopSq_of_ge (h : 13 / 15 ≤ s) :
    √(loopSq (s + 2 / 15)) = √((-1 / 2) ^ 2 + (s - 1) ^ 2) := by
  rw [loopSq_of_nonneg (by linarith), loopPoint_of_ge (by linarith)]
  norm_num
  congr 1
  ring

/-- The moved distance up to the time `2`. -/
theorem sweptRadius_of_le (μ : ℝ) (h : s ≤ 2) :
    sweptRadius μ s = (1 - μ) * loopRadius s + μ * √(loopSq (s + 2 / 15)) := by
  simp [sweptRadius, smoothStep_of_le (show (2 : ℝ) < 3 by norm_num) h]

/-- From the time `13/15` on the moved distance is moved towards that on the line. -/
theorem sweptRadius_eq (μ : ℝ) (h : 13 / 15 ≤ s) :
    sweptRadius μ s = (1 - μ) * loopRadius s + μ * lineRadius (-1 / 2) s := by
  rw [sweptRadius, sqrt_loopSq_of_ge h, lineRadius]

/-- From the time `11/10` on it is the distance on the line. -/
theorem sweptRadius_of_ge (μ : ℝ) (h : 11 / 10 ≤ s) :
    sweptRadius μ s = lineRadius (-1 / 2) s := by
  rw [sweptRadius_eq μ (by linarith), loopRadius_of_ge h]
  ring

/-- In the first part the loop runs straight down. -/
theorem sqrt_loopSq_of_le (h : s ∈ Icc (-2 / 15 : ℝ) (7 / 60)) :
    √(loopSq (s + 2 / 15)) = 7 / 60 + (s + 2 / 15) := by
  rw [loopSq_of_nonneg (by linarith [h.1]), loopPoint_of_le (by linarith [h.2])]
  simp only
  rw [show (0 : ℝ) ^ 2 + (-(7 / 60) - (s + 2 / 15)) ^ 2 = (7 / 60 + (s + 2 / 15)) ^ 2 by ring,
    sqrt_sq (by linarith [h.1])]

/-- The moved distance in the first part. -/
theorem sweptRadius_of_mem (μ : ℝ) (h : s ∈ Icc (-2 / 15 : ℝ) (7 / 60)) :
    sweptRadius μ s = 7 / 60 + ((1 - μ) / 5 + μ) * (s + 2 / 15) := by
  rw [sweptRadius_of_le μ (by linarith [h.2]), loopRadius_of_le (by linarith [h.2]),
    sqrt_loopSq_of_le h]
  ring

/-- The moved distance is smooth. -/
theorem contDiff_sweptRadius : ContDiff ℝ ∞ fun q : ℝ × ℝ => sweptRadius q.1 q.2 :=
  ((contDiff_const.sub contDiff_fst).mul (contDiff_loopRadius.comp contDiff_snd)).add
    (contDiff_fst.mul (((contDiff_const.sub (contDiff_smoothStep 2 3)).mul
      ((contDiff_loopSq.comp (contDiff_id.add contDiff_const)).sqrt fun _ =>
        (loopSq_pos _).ne')).add ((contDiff_smoothStep 2 3).mul contDiff_id) |>.comp contDiff_snd))

/-- The moved distance is smooth in the time. -/
theorem contDiff_sweptRadius_right (μ : ℝ) : ContDiff ℝ ∞ (sweptRadius μ) :=
  contDiff_sweptRadius.comp (contDiff_const.prodMk contDiff_id)

/-- In the first part the moved distance increases with positive speed. -/
theorem deriv_sweptRadius_of_mem (μ : ℝ) (h : s ∈ Icc (-2 / 15 : ℝ) (7 / 60)) :
    deriv (sweptRadius μ) s = (1 - μ) / 5 + μ := by
  have h1 : HasDerivWithinAt (sweptRadius μ) (deriv (sweptRadius μ) s)
      (Icc (-2 / 15) (7 / 60)) s :=
    ((contDiff_sweptRadius_right μ).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (sweptRadius μ) (((1 - μ) / 5 + μ) * 1)
      (Icc (-2 / 15) (7 / 60)) s :=
    (((((hasDerivAt_id s).add_const (2 / 15)).const_mul _).const_add
      (7 / 60)).hasDerivWithinAt).congr (fun u hu => sweptRadius_of_mem μ hu)
        (sweptRadius_of_mem μ h)
  rw [(uniqueDiffOn_Icc (by norm_num) s h).eq_deriv _ h1 h2, mul_one]

variable (hμ : μ ∈ Icc (0 : ℝ) 1)
include hμ

/-- The moved distance stays positive. -/
theorem sweptRadius_lower (hs : 7 / 60 ≤ s) :
    2 / 15 ≤ sweptRadius μ s ∧ (1 < s → 343 / 1000 ≤ sweptRadius μ s) := by
  have key : ∀ a b c : ℝ, c ≤ a → c ≤ b → c ≤ (1 - μ) * a + μ * b := fun a b c ha hb => by
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hμ.2),
      mul_le_mul_of_nonneg_left hb hμ.1]
  have hA : (1 < s → 343 / 1000 ≤ loopRadius s) ∧ 2 / 15 ≤ loopRadius s := by
    have h0 := strictMonoOn_loopRadius.monotoneOn (show (7 / 60 : ℝ) ∈ Ici (-2 / 15) by norm_num)
      (mem_Ici.2 (by linarith)) hs
    rw [loopRadius_of_le (by norm_num)] at h0
    refine ⟨fun h1 => ?_, by linarith⟩
    have h2 := strictMonoOn_loopRadius.monotoneOn (show (1 : ℝ) ∈ Ici (-2 / 15) by norm_num)
      (mem_Ici.2 (by linarith)) h1.le
    rw [loopRadius_of_le le_rfl] at h2
    linarith
  refine ⟨?_, fun h1 => ?_⟩
  · rcases le_or_gt s 2 with h2 | h2
    · rw [sweptRadius_of_le μ h2]
      exact key _ _ _ hA.2 ((Real.le_sqrt (by norm_num) (loopSq_pos _).le).2
        (le_loopSq (by linarith)))
    · rw [sweptRadius_of_ge μ (by linarith)]
      linarith [half_le_lineRadius (s := s) (by linarith)]
  · rw [sweptRadius_eq μ (by linarith)]
    exact key _ _ _ (hA.1 h1) (by linarith [half_le_lineRadius h1.le])

/-- The moved distance is positive after the start. -/
theorem sweptRadius_pos (hs : -2 / 15 ≤ s) : 0 < sweptRadius μ s := by
  rcases le_or_gt s (7 / 60) with h | h
  · rw [sweptRadius_of_mem μ ⟨hs, h⟩]
    nlinarith [mul_nonneg (show 0 ≤ (1 - μ) / 5 + μ by linarith [hμ.1, hμ.2])
      (show 0 ≤ s + 2 / 15 by linarith)]
  · linarith [(sweptRadius_lower hμ h.le).1]

/-- Up to the time `11/10` the moved distance is less than `1`. -/
theorem sweptRadius_lt_one (hs : s ∈ Icc (-2 / 15 : ℝ) (11 / 10)) : sweptRadius μ s < 1 := by
  have hA : loopRadius s < 1 := by
    refine lt_of_le_of_lt (strictMonoOn_loopRadius.monotoneOn hs.1
      (show (11 / 10 : ℝ) ∈ Ici (-2 / 15) by norm_num) hs.2) ?_
    rw [loopRadius_of_ge le_rfl, lineRadius_of_le (by norm_num)]
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hB : √(loopSq (s + 2 / 15)) < 1 := by
    rw [Real.sqrt_lt' one_pos, loopSq_of_nonneg (by linarith [hs.1]), one_pow]
    exact sq_loopPoint_lt_one ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [sweptRadius_of_le μ (by linarith [hs.2])]
  rcases eq_or_lt_of_le hμ.1 with e | e
  · subst e
    simpa using hA
  · nlinarith [mul_pos e (sub_pos.2 hB), mul_nonneg (sub_nonneg.2 hμ.2) (sub_pos.2 hA).le]

/-- Up to the time `2` the moved distance is at most `4`. -/
theorem sweptRadius_le (hs : s ∈ Icc (-2 / 15 : ℝ) 2) : sweptRadius μ s ≤ 2 := by
  rcases le_or_gt s (11 / 10) with h | h
  · linarith [sweptRadius_lt_one hμ ⟨hs.1, h⟩]
  · rw [sweptRadius_of_ge μ h.le, lineRadius_of_le hs.2]
    linarith [hs.2, sqrt_le_of_one_le (show |(-1 / 2 : ℝ)| ≤ 1 by norm_num)
      (show (1 : ℝ) ≤ s by linarith)]

omit hμ

/-- The moved angle of the loop lies within one turn above the downward direction. -/
theorem loopMix_mem (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    loopMix t s ∈ Icc (-(π / 2)) (loopAngle (s + 2 / 15)) := by
  have h := (loopAngle_mem (s + 2 / 15)).1
  constructor <;> simp only [loopMix] <;>
    nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h)]

/-- The moved angle is smooth. -/
theorem contDiff_loopMix : ContDiff ℝ ∞ fun q : ℝ × ℝ => loopMix q.1 q.2 :=
  ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
    (contDiff_fst.mul (contDiff_loopAngle.comp (contDiff_snd.add contDiff_const)))

/-- In the first part the moved angle is straight down. -/
theorem loopMix_of_le (t : ℝ) (h : s ≤ 7 / 60) : loopMix t s = -(π / 2) := by
  rw [loopMix, loopAngle_of_le (by linarith)]
  ring

/-- **On every circle the loop follows the lines within one turn.** -/
theorem lineAngle_lt_loopAngle (hμ : μ ∈ Icc (0 : ℝ) 1) {X : ℝ} (hX : X ∈ Ico (-5 / 16 : ℝ) 0)
    {s u : ℝ} (hs : 67 / 60 ≤ s) (he : lineRadius X s = sweptRadius μ u) :
    lineAngle X s < loopAngle (u + 2 / 15) ∧
      loopAngle (u + 2 / 15) < lineAngle X s + 2 * π := by
  have hA : lineAngle X s ∈ Ioo (-π) (-(π / 2)) := rayAngle_mem_of_neg hX.2 (lineGap_pos s)
  refine ⟨lt_of_lt_of_le hA.2 (loopAngle_mem _).1, ?_⟩
  rcases le_or_gt u (13 / 15) with h1 | h1
  · linarith [loopAngle_lt_pi (show u + 2 / 15 ≤ 1 by linarith), hA.1, pi_pos]
  rcases le_or_gt u 1 with h2 | h2
  · have hT := loopAngle_mem_left (show (1 : ℝ) ≤ u + 2 / 15 by linarith)
    have hsgn := (loopAngle_sign (show 0 ≤ u + 2 / 15 by linarith)).2.1
    rw [loopPoint_of_ge (by linarith)] at hsgn
    have hle : loopAngle (u + 2 / 15) ≤ π := by
      by_contra hgt
      have hneg : sin (loopAngle (u + 2 / 15)) < 0 := by
        rw [← sin_sub_two_pi]
        exact sin_neg_of_neg_of_neg_pi_lt (by linarith [hT.2, pi_pos]) (by linarith [not_le.1 hgt])
      rcases eq_or_lt_of_le h2 with e | e
      · subst e
        have := congrArg Prod.snd (polarPoint_loop (show (0 : ℝ) ≤ 1 + 2 / 15 by norm_num))
        simp only [polarPoint, loopPoint_of_ge (show (1 : ℝ) ≤ 1 + 2 / 15 by norm_num)] at this
        nlinarith [sqrt_pos.2 (loopSq_pos (1 + 2 / 15))]
      · linarith [hsgn.1 (show (0 : ℝ) < 17 / 15 - (u + 2 / 15) by linarith)]
    linarith [hA.1]
  rw [loopAngle_eq_rayAngle h2]
  refine add_lt_add_left ?_ _
  rcases le_or_gt (11 / 10) u with h3 | h3
  · rw [sweptRadius_of_ge μ h3] at he
    have := (lineAngle_lt (show |(-1 / 2 : ℝ)| ≤ 1 by norm_num)
      (show (-1 / 2 : ℝ) < X by linarith [hX.1]) hX.2 (by linarith) (by linarith) he.symm).1
    rwa [lineAngle, lineGap_of_ge (by linarith)] at this
  · have hR := (sweptRadius_lower hμ (show 7 / 60 ≤ u by linarith)).2 h2
    rw [← he] at hR
    have hs1 : 14 / 100 ≤ s - 1 := by
      rcases le_or_gt s 2 with h4 | h4
      · rw [lineRadius_of_le h4, Real.le_sqrt (by norm_num) (by positivity)] at hR
        nlinarith [hX.1, hX.2]
      · linarith
    rw [lineAngle, lineGap_of_ge (by linarith)]
    refine add_lt_add_right (arctan_strictMono ?_) _
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hX.1, hX.2]

/-- The moved loop is regular. -/
theorem deriv_sweptRadius_or_ne_zero (hμ : μ ∈ Icc (0 : ℝ) 1) (htμ : μ = 0 ∨ t = 1) (θ₀ : ℝ)
    (hs : -2 / 15 ≤ s) : deriv (sweptRadius μ) s ≠ 0 ∨
      deriv (fun s => turnTo θ₀ (loopMix t s) (sweptRadius μ s)) s ≠ 0 := by
  have hlate : ∀ s, 11 / 10 ≤ s → 0 < deriv (sweptRadius μ) s ∨ s = 11 / 10 := fun s h => by
    rcases eq_or_lt_of_le h with e | e
    · exact .inr e.symm
    · refine .inl ?_
      have hev : sweptRadius μ =ᶠ[𝓝 s] lineRadius (-1 / 2) := by
        filter_upwards [eventually_gt_nhds e] with v hv using sweptRadius_of_ge μ hv.le
      rw [hev.deriv_eq]
      exact deriv_lineRadius_pos (by norm_num) (by norm_num) (by linarith)
  have hturn : ∀ s, 7 / 60 < s → 0 < deriv (fun s => loopMix 1 s) s := fun s h => by
    have hev : (fun s => loopMix 1 s) = fun s => loopAngle (s + 2 / 15) := by
      funext v
      simp [loopMix]
    rw [hev, deriv_comp_add_const]
    exact deriv_loopAngle_pos (by linarith)
  rcases le_or_gt s (7 / 60) with h1 | h1
  · left
    rw [deriv_sweptRadius_of_mem μ ⟨hs, h1⟩]
    exact ne_of_gt (by linarith [hμ.1, hμ.2])
  rcases htμ with rfl | rfl
  · left
    have e : sweptRadius 0 = loopRadius := funext fun v => by simp [sweptRadius]
    rw [e]
    exact (deriv_loopRadius_pos s).ne'
  rcases lt_or_ge s 2 with h2 | h2
  · right
    have hev : (fun s => turnTo (θ₀) (loopMix 1 s) (sweptRadius μ s)) =ᶠ[𝓝 s]
        fun s => loopMix 1 s := by
      filter_upwards [Ioo_mem_nhds (show (-2 / 15 : ℝ) < s by linarith) h2] with v hv
      exact turnTo_of_le _ _
        (by linarith [sweptRadius_le hμ (s := v) ⟨hv.1.le, hv.2.le⟩])
    rw [hev.deriv_eq]
    exact (hturn s h1).ne'
  · exact (hlate s (by linarith)).elim (fun h => .inl h.ne') (fun h => absurd h (by linarith))

/-- The moved loop does not meet itself. -/
theorem eq_of_loop_eq (ht : t ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1) (htμ : μ = 0 ∨ t = 1)
    (θ₀ : ℝ) {u : ℝ} (hs : -2 / 15 ≤ s) (hu : -2 / 15 ≤ u)
    (e : polarPoint (sweptRadius μ s) (turnTo θ₀ (loopMix t s) (sweptRadius μ s)) =
      polarPoint (sweptRadius μ u) (turnTo θ₀ (loopMix t u) (sweptRadius μ u))) : s = u := by
  obtain ⟨hR, k, hk⟩ := eq_of_polarPoint_eq (sweptRadius_pos hμ hs) (sweptRadius_pos hμ hu) e
  have hmono : ∀ a b : ℝ, 11 / 10 ≤ a → 11 / 10 ≤ b →
      sweptRadius μ a = sweptRadius μ b → a = b := fun a b ha hb h => by
    rw [sweptRadius_of_ge μ ha, sweptRadius_of_ge μ hb] at h
    exact (strictMonoOn_lineRadius (by norm_num) (by norm_num)).injOn
      (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) h
  have hbig : ∀ a, 2 ≤ a → 1 ≤ sweptRadius μ a := fun a ha => by
    rw [sweptRadius_of_ge μ (by linarith)]
    exact one_le_lineRadius (by norm_num) (by norm_num) ha
  by_cases h2 : s ≤ 2 ∧ u ≤ 2
  · rw [turnTo_of_le _ _ (by linarith [sweptRadius_le hμ ⟨hs, h2.1⟩]),
      turnTo_of_le _ _ (by linarith [sweptRadius_le hμ ⟨hu, h2.2⟩])] at hk
    have hTeq : loopMix t s = loopMix t u := by
      have a1 := loopMix_mem ht s
      have a2 := loopMix_mem ht u
      have b1 := (loopAngle_mem (s + 2 / 15)).2
      have b2 := (loopAngle_mem (u + 2 / 15)).2
      have hk0 : k = 0 := by
        have p1 : k < 1 := by
          by_contra hc
          have : (1 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hc
          nlinarith [a1.2, a2.1, pi_pos]
        have p2 : -1 < k := by
          by_contra hc
          have : (k : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hc
          nlinarith [a1.1, a2.2, pi_pos]
        omega
      rw [hk0] at hk
      push_cast at hk
      linarith
    rcases eq_or_ne t 0 with ht0 | ht0
    · obtain rfl : μ = 0 := htμ.resolve_right (by rw [ht0]; norm_num)
      simp only [sweptRadius, sub_zero, one_mul, zero_mul, add_zero] at hR
      exact strictMonoOn_loopRadius.injOn hs hu hR
    have hA : loopAngle (s + 2 / 15) = loopAngle (u + 2 / 15) := by
      simp only [loopMix] at hTeq
      exact mul_left_cancel₀ ht0 (by linarith)
    by_cases h3 : s ≤ 7 / 60 ∧ u ≤ 7 / 60
    · rw [sweptRadius_of_mem μ ⟨hs, h3.1⟩, sweptRadius_of_mem μ ⟨hu, h3.2⟩] at hR
      exact add_right_cancel (mul_left_cancel₀
        (show (1 - μ) / 5 + μ ≠ 0 by linarith [hμ.1, hμ.2]) (add_left_cancel hR))
    · have hflat : ∀ a b, a ≤ 7 / 60 → 7 / 60 < b →
          loopAngle (a + 2 / 15) ≠ loopAngle (b + 2 / 15) := fun a b ha hb => by
        rw [loopAngle_of_le (by linarith), ← loopAngle_of_le (le_refl (1 / 4 : ℝ))]
        exact (strictMonoOn_loopAngle (show (1 / 4 : ℝ) ∈ Ici (1 / 4) by simp)
          (mem_Ici.2 (by linarith)) (by linarith)).ne
      rcases le_or_gt s (7 / 60) with h4 | h4
      · exact absurd hA (hflat s u h4 (not_le.1 fun h => h3 ⟨h4, h⟩))
      rcases le_or_gt u (7 / 60) with h5 | h5
      · exact absurd hA.symm (hflat u s h5 h4)
      have := strictMonoOn_loopAngle.injOn (mem_Ici.2 (by linarith))
        (mem_Ici.2 (by linarith)) hA
      linarith
  · rcases le_or_gt s (11 / 10) with h3 | h3
    · linarith [sweptRadius_lt_one hμ ⟨hs, h3⟩,
        hbig u (not_lt.1 fun h => h2 ⟨by linarith, h.le⟩)]
    rcases le_or_gt u (11 / 10) with h4 | h4
    · linarith [sweptRadius_lt_one hμ ⟨hu, h4⟩,
        hbig s (not_lt.1 fun h => h2 ⟨h.le, by linarith⟩)]
    exact hmono s u h3.le h4.le hR

/-- The moved loop meets the rectangle only at its start. -/
theorem loop_off_box (ht : t ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1) (θ₀ : ℝ)
    (hs : -2 / 15 ≤ s) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e1 : sweptRadius μ s * cos (turnTo θ₀ (loopMix t s) (sweptRadius μ s)) =
      -7 / 16 + 1 / 2 * q.1)
    (e2 : sweptRadius μ s * sin (turnTo θ₀ (loopMix t s) (sweptRadius μ s)) =
      -7 / 60 + 1 / 48 * q.2) : s = -2 / 15 := by
  obtain ⟨hq1, hq2⟩ := hq
  have hR0 := sweptRadius_pos hμ hs
  rcases le_or_gt s (7 / 60) with h1 | h1
  · rw [turnTo_of_le _ _
      (by linarith [sweptRadius_le hμ (s := s) ⟨hs, by linarith⟩]), loopMix_of_le t h1,
      sin_neg, sin_pi_div_two, sweptRadius_of_mem μ ⟨hs, h1⟩] at e2
    have : ((1 - μ) / 5 + μ) * (s + 2 / 15) ≤ 0 := by linarith [hq2.1]
    nlinarith [hμ.1, hμ.2]
  exfalso
  have hsq := sq_add_sq_polarPoint (sweptRadius μ s)
    (turnTo (θ₀) (loopMix t s) (sweptRadius μ s))
  simp only [polarPoint] at hsq
  rw [e1, e2] at hsq
  have hlow := (sweptRadius_lower hμ h1.le).1
  have hR2 : sweptRadius μ s ^ 2 ≤ (453 / 1000) ^ 2 := by
    nlinarith [hq1.1, hq1.2, hq2.1, hq2.2]
  have hRle := abs_le_of_sq_le_sq' hR2 (by norm_num)
  have hs1 : s < 11 / 10 := by
    by_contra hc
    rw [sweptRadius_of_ge μ (not_lt.1 hc)] at hRle
    linarith [half_le_lineRadius (s := s) (by linarith [not_lt.1 hc]), hRle.2]
  rw [turnTo_of_le _ _ (by linarith [hRle.2])] at e1 e2
  have hx : -7 / 16 + 1 / 2 * q.1 < 0 := by
    by_contra hc
    nlinarith [hq1.2, hq2.1, hq2.2, not_lt.1 hc]
  obtain ⟨a1, a2⟩ := loopMix_mem ht s
  have hcos : cos (loopMix t s) < 0 := by
    by_contra hc
    nlinarith [mul_nonneg hR0.le (not_lt.1 hc)]
  have hT2 : π / 2 < loopMix t s := by
    by_contra hc
    linarith [cos_nonneg_of_mem_Icc ⟨a1, not_lt.1 hc⟩]
  have hTπ : π < loopMix t s := by
    by_contra hc
    have := sin_nonneg_of_nonneg_of_le_pi (x := loopMix t s) (by linarith [pi_pos])
      (not_lt.1 hc)
    nlinarith [mul_nonneg hR0.le this, hq2.2]
  have hs13 : 13 / 15 < s := by
    by_contra hc
    linarith [loopAngle_lt_pi (show s + 2 / 15 ≤ 1 by linarith [not_lt.1 hc])]
  have hs0 : 1 < s := by
    by_contra hc
    have hT := loopAngle_mem_left (show (1 : ℝ) ≤ s + 2 / 15 by linarith)
    have hneg : sin (loopAngle (s + 2 / 15)) < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by linarith [hT.2, pi_pos]) (by linarith)
    have := congrArg Prod.snd (polarPoint_loop (show (0 : ℝ) ≤ s + 2 / 15 by linarith))
    rw [loopPoint_of_ge (by linarith)] at this
    simp only [polarPoint] at this
    nlinarith [sqrt_pos.2 (loopSq_pos (s + 2 / 15)), not_lt.1 hc]
  have hA := loopAngle_mem (s + 2 / 15)
  have hsin : sin (loopAngle (s + 2 / 15)) ≤ sin (loopMix t s) := by
    have e : ∀ x, sin x = sin (π - x) := fun x => (sin_pi_sub x).symm
    rw [e (loopMix t s), e (loopAngle (s + 2 / 15))]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hA.2]) (by linarith) (by linarith)
  have hval : -1 / 5 ≤ sin (loopAngle (s + 2 / 15)) := by
    rw [loopAngle_eq_rayAngle hs0, sin_add_two_pi]
    have h := congrArg Prod.snd (polarPoint_rayAngle (sub_pos.2 hs0) (-1 / 2))
    simp only [polarPoint] at h
    have hq : 1 / 2 ≤ √((-1 / 2) ^ 2 + (s - 1) ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (hval.trans hsin) hR0.le, hq2.2, hRle.2]

variable {m : ℕ}

namespace IsSweptRow

variable {y g : Fin m → ℝ} (hy : IsSweptRow y g)
include hy

/-- The lines lie between the loop and the vertex. -/
theorem rowCoord_mem (k : Fin m) : rowCoord (y k) ∈ Ico (-5 / 16 : ℝ) (-1 / 8) := by
  have := hy.row_mem k
  exact ⟨by simp only [rowCoord]; linarith [this.1], by simp only [rowCoord]; linarith [this.2]⟩

/-- The rays to the places of the loop and the lines are data of a ray picture. -/
theorem isRayData : IsRayData ((-7 / 16, -7 / 60) : ℝ × ℝ) (1 / 2) (1 / 48)
    (Fin.snoc (α := fun _ => ℝ) (fun k => rowCoord (y k)) 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun k => ?_, fun k l h => ?_⟩
  · induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; norm_num
    | cast k =>
      simp only [Fin.snoc_castSucc]
      exact ⟨by linarith [(hy.rowCoord_mem k).1], by linarith [(hy.rowCoord_mem k).2]⟩
  · induction l using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd h (lt_irrefl _)
      | cast k =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        linarith [(hy.rowCoord_mem k).2]
    | cast l =>
      induction k using Fin.lastCases with
      | last => exact absurd h (not_lt.2 (Fin.le_last _))
      | cast k =>
        simp only [Fin.snoc_castSucc, rowCoord]
        linarith [hy.row_strictMono (show k < l from h)]

/-- **The pictures of the loop and the lines are good.** -/
theorem isGood_loopPicture {θ : Fin (m + 1) → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ k l, θ l < θ k + 2 * π) (ht : t ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (htμ : μ = 0 ∨ t = 1) : (loopPicture θ y t μ).IsGood θ := by
  set X : Fin m → ℝ := fun k => rowCoord (y k)
  have hX : ∀ k, X k < 0 ∧ |X k| ≤ 1 := fun k => ⟨by linarith [(hy.rowCoord_mem k).2],
    abs_le.2 ⟨by linarith [(hy.rowCoord_mem k).1], by linarith [(hy.rowCoord_mem k).2]⟩⟩
  have e0 : (1 : ℝ) + 7 / 60 = 67 / 60 := by norm_num
  have hd : (1 / 20 : ℝ) ≤ 7 / 60 := by norm_num
  have hd' : (7 / 60 : ℝ) ≤ 1 := by norm_num
  have hR4 : ∀ k s, 1 ≤ s → s ≤ 2 → lineRadius (X k) s ≤ 4 := fun k s h1 h2 => by
    rw [lineRadius_of_le h2]
    linarith [sqrt_le_of_one_le (hX k).2 h1]
  have hT : ContDiff ℝ ∞ (loopMix t) := contDiff_loopMix.comp (contDiff_const.prodMk contDiff_id)
  refine isGood_of_polar_of_injective
    (R := Fin.snoc (α := fun _ => ℝ → ℝ) (fun k => lineRadius (X k)) (sweptRadius μ))
    (T := Fin.snoc (α := fun _ => ℝ → ℝ)
      (fun k s => turnTo (θ k.castSucc) (lineMix (X k) (7 / 60) t s) (lineRadius (X k) s))
      (fun s => turnTo (θ (Fin.last m)) (loopMix t s) (sweptRadius μ s)))
    (by simp [loopPicture]) (by simp [loopPicture]) (fun k => ?_) (fun k l hkl => ?_)
    (fun k => ?_) (fun k s => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k s hs => ?_)
    (fun k s hs => ?_) (fun k s u hs hu e => ?_) (fun k l s u hkl hs hu e => ?_)
    (fun k s q hs hq e => ?_) (fun k s hs => ?_) (fun q hq => ?_)
  · have := hy.isRayData.slot_mem k
    simp only [loopPicture]
    constructor <;> linarith [this.1, this.2]
  · simp only [loopPicture]
    linarith [hy.isRayData.slot_mono hkl]
  · induction k using Fin.lastCases <;> simp [loopPicture] <;> norm_num
  · induction k using Fin.lastCases <;> simp [loopPicture, X]
  · induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact ⟨contDiff_sweptRadius_right μ, contDiffOn_univ.1 (contDiffOn_turnTo _ hT.contDiffOn
        (contDiff_sweptRadius_right μ).contDiffOn)⟩
    | cast k =>
      simp only [Fin.snoc_castSucc]
      exact ⟨contDiff_lineRadius (hX k).1.ne, contDiffOn_univ.1 (contDiffOn_turnTo _
        ((contDiff_lineMix _ _).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
        (contDiff_lineRadius (hX k).1.ne).contDiffOn)⟩
  · induction k using Fin.lastCases with
    | last =>
      have h1 : sweptRadius μ (-2 / 15) = 7 / 60 := by
        rw [sweptRadius_of_mem μ ⟨le_rfl, by norm_num⟩]
        ring
      simp only [loopPicture, Fin.snoc_last, LegPicture.box, h1,
        turnTo_of_le _ _ (show (7 / 60 : ℝ) ≤ 4 by norm_num),
        loopMix_of_le t (show (-2 / 15 : ℝ) ≤ 7 / 60 by norm_num), polarPoint, cos_neg,
        cos_pi_div_two, sin_neg, sin_pi_div_two]
      exact Prod.ext (by ring) (by ring)
    | cast k =>
      have e : polarPoint (lineRadius (X k) (67 / 60)) (turnTo (θ k.castSucc)
          (lineMix (X k) (7 / 60) t (67 / 60)) (lineRadius (X k) (67 / 60))) =
          (X k, -(7 / 60)) := by
        rw [turnTo_of_le _ _ (hR4 k _ (by norm_num) (by norm_num))]
        have := polarPoint_lineMix_start (X := X k) hd hd' t
        rwa [e0] at this
      simp only [loopPicture, Fin.snoc_castSucc]
      refine e.trans ?_
      simp only [LegPicture.box, X]
      exact Prod.ext (by ring) (by ring)
  · induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last]
      have hev : (fun s => polarPoint (sweptRadius μ s)
          (turnTo (θ (Fin.last m)) (loopMix t s) (sweptRadius μ s))) =ᶠ[𝓝 (-2 / 15)]
          fun s => polarPoint (sweptRadius μ s) (-(π / 2)) := by
        filter_upwards [(contDiff_sweptRadius_right μ).continuous.continuousAt.eventually
          (eventually_lt_nhds (show sweptRadius μ (-2 / 15) < 4 by
            linarith [sweptRadius_le hμ (s := -2 / 15) ⟨le_rfl, by norm_num⟩])),
          eventually_lt_nhds (show (-2 / 15 : ℝ) < 7 / 60 by norm_num)] with v hv hv'
        rw [turnTo_of_le _ _ hv.le, loopMix_of_le t hv'.le]
      rw [hev.deriv_eq, (hasDerivAt_polarPoint
        ((contDiff_sweptRadius_right μ).differentiable (by simp) _).hasDerivAt
        (hasDerivAt_const _ _)).deriv,
        deriv_sweptRadius_of_mem μ ⟨le_rfl, show (-2 / 15 : ℝ) ≤ 7 / 60 by norm_num⟩]
      simp only [sin_neg, sin_pi_div_two, mul_zero, add_zero]
      linarith [hμ.1, hμ.2]
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc]
      rw [← e0]
      exact lineMix_descends (hX k).1 (hX k).2 (by norm_num) hd' ht (θ k.castSucc)
  · induction k using Fin.lastCases with
    | last =>
      have hR : sweptRadius μ s = s := by
        rw [sweptRadius_of_ge μ (by linarith), lineRadius_of_ge (by linarith)]
      simp only [Fin.snoc_last]
      exact ⟨hR, 0, by simp [hR, turnTo_of_ge _ _ hs]⟩
    | cast k =>
      simp only [Fin.snoc_castSucc]
      exact ⟨lineRadius_of_ge (by linarith), 0, by
        simp [lineRadius_of_ge (show (3 : ℝ) ≤ s by linarith), turnTo_of_ge _ _ hs]⟩
  · induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last] at hs ⊢
      refine ⟨sweptRadius_pos hμ hs, ?_⟩
      exact deriv_sweptRadius_or_ne_zero hμ htμ _ hs
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc] at hs ⊢
      exact ⟨lineRadius_pos (hX k).1.ne s,
        .inl (deriv_lineRadius_pos (hX k).1.ne (hX k).2 (by linarith)).ne'⟩
  · induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last] at hs hu e
      exact eq_of_loop_eq ht hμ htμ _ hs hu e
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc] at hs hu e
      exact (strictMonoOn_lineRadius (hX k).1.ne (hX k).2).injOn (mem_Ici.2 (by linarith))
        (mem_Ici.2 (by linarith))
        (eq_of_polarPoint_eq (lineRadius_pos (hX k).1.ne _) (lineRadius_pos (hX k).1.ne _) e).1
  · induction k using Fin.lastCases with
    | last => exact absurd hkl (not_lt.2 (Fin.le_last _))
    | cast k =>
      have hslot := hy.isRayData.slot_mono hkl
      induction l using Fin.lastCases with
      | last =>
        simp only [loopPicture, Fin.snoc_castSucc, Fin.snoc_last] at hs hu e ⊢
        rw [← e]
        refine turnTo_lt ⟨hθ hkl, hθ' _ _⟩ (combination_lt_turn ht ⟨?_, ?_⟩
          (lineAngle_lt_loopAngle hμ ⟨(hy.rowCoord_mem k).1, (hX k).1⟩ hs e))
        · exact (rayAngle_mem_of_neg (hX k).1 (by norm_num)).2
        · linarith [(rayAngle_mem_of_neg (hX k).1 (show (0 : ℝ) < 7 / 60 by norm_num)).1, pi_pos]
      | cast l =>
        simp only [Fin.snoc_castSucc] at hslot
        simp only [loopPicture, Fin.snoc_castSucc] at hs hu e ⊢
        rw [← e]
        exact turnTo_lt ⟨hθ hkl, hθ' _ _⟩ (combination_lt_turn ht
          ⟨rayAngle_lt (by norm_num) hslot, by
            linarith [(rayAngle_mem (X k) (7 / 60)).1, (rayAngle_mem (X l) (7 / 60)).2, pi_pos]⟩
          (lineAngle_lt (hX k).2 hslot (hX l).1 (by linarith) (by linarith) e))
  · obtain ⟨hq1, hq2⟩ := hq
    induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last, LegPicture.box, polarPoint] at hs e ⊢
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact loop_off_box ht hμ _ hs ⟨hq1, hq2⟩ e1 e2
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc, LegPicture.box, polarPoint] at hs e ⊢
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      by_contra hne
      have hlt : (1 : ℝ) + 7 / 60 < s := e0 ▸ lt_of_le_of_ne hs (Ne.symm hne)
      rcases le_or_gt s 2 with h2 | h2
      · rw [turnTo_of_le _ _ (hR4 k s (by linarith) h2)] at e2
        have := lineMix_below (hX k).1 (hX k).2 hd hd' ht hlt
        simp only [X] at this
        linarith [hq2.1]
      · have h := sq_add_sq_polarPoint (lineRadius (X k) s)
          (turnTo (θ k.castSucc) (lineMix (X k) (7 / 60) t s) (lineRadius (X k) s))
        simp only [polarPoint, X] at h
        rw [e1, e2] at h
        have := one_le_lineRadius (hX k).1.ne (hX k).2 h2.le
        nlinarith [hq1.1, hq1.2, hq2.1, hq2.2]
  · induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last] at hs ⊢
      rcases le_or_gt s (11 / 10) with h | h
      · linarith [sweptRadius_lt_one hμ ⟨hs.1, h⟩]
      · rw [sweptRadius_of_ge μ h.le]
        exact ((strictMonoOn_lineRadius (by norm_num) (by norm_num)).monotoneOn
          (mem_Ici.2 (by linarith)) (show (5 : ℝ) ∈ Ici 1 by norm_num) hs.2).trans
          (lineRadius_of_ge (by norm_num)).le
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc] at hs ⊢
      exact ((strictMonoOn_lineRadius (hX k).1.ne (hX k).2).monotoneOn
        (mem_Ici.2 (by linarith [hs.1])) (show (5 : ℝ) ∈ Ici 1 by norm_num) hs.2).trans
        (lineRadius_of_ge (by norm_num)).le
  · obtain ⟨hq1, hq2⟩ := hq
    simp only [loopPicture, LegPicture.box, Prod.norm_def, norm_eq_abs]
    exact max_le (abs_le.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)
      (abs_le.2 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩)

end IsSweptRow

variable {R : Type u} [CommRing R] (v : Rˣ) {N : Net (m + 1)} {D : Drawing N} {C : Choice N}
  {η δ : ℝ} {c : Fin N.vertices} {r : Fin N.vertices → ℝ}

/-- **The picture of the loop and the lines gives the value of the resolved drawing.** -/
theorem bentVal_loopPicture (hB : BentFits D C η c δ r) {y g : Fin m → ℝ}
    (hy : IsSweptRow y g) :
    bentVal v D C η c (loopPicture (C.legDirection c) y 1 1) 1 = shapeVal v D C η := by
  set θ := C.legDirection c
  have hθ := strictMono_legDirection hB.fits.adapted c
  have hθ' := legDirection_lt_add hB.fits.adapted c
  have hX : ∀ k, rowCoord (y k) < 0 := fun k => by linarith [(hy.rowCoord_mem k).2]
  have hfam : ∀ t μ : ℝ → ℝ, ContDiff ℝ ∞ t → ContDiff ℝ ∞ μ →
      IsSmoothPictureFamily fun a => loopPicture θ y (t a) (μ a) := by
    intro t μ ht hμ
    refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, fun k => contDiffOn_const,
      fun k => ?_⟩
    induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last]
      have hR : ContDiff ℝ ∞ fun q : ℝ × ℝ => sweptRadius (μ q.1) q.2 :=
        contDiff_sweptRadius.comp ((hμ.comp contDiff_fst).prodMk contDiff_snd)
      have hT := contDiffOn_turnTo (θ (Fin.last m))
        (contDiff_loopMix.comp ((ht.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        (hR.contDiffOn (s := Icc (0 : ℝ) 1 ×ˢ univ))
      exact (hR.contDiffOn.mul (contDiff_cos.comp_contDiffOn hT)).prodMk
        (hR.contDiffOn.mul (contDiff_sin.comp_contDiffOn hT))
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc]
      have hR : ContDiff ℝ ∞ fun q : ℝ × ℝ => lineRadius (rowCoord (y k)) q.2 :=
        (contDiff_lineRadius (hX k).ne).comp contDiff_snd
      have hT := contDiffOn_turnTo (θ k.castSucc) ((contDiff_lineMix (rowCoord (y k))
        (7 / 60)).comp ((ht.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        (hR.contDiffOn (s := Icc (0 : ℝ) 1 ×ˢ univ))
      exact (hR.contDiffOn.mul (contDiff_cos.comp_contDiffOn hT)).prodMk
        (hR.contDiffOn.mul (contDiff_sin.comp_contDiffOn hT))
  have h1 := hB.bentVal_eq_of_family v (hfam id (fun _ => 0) contDiff_id contDiff_const)
    (μ := fun _ => 1) contDiff_const fun a ha =>
      ⟨hy.isGood_loopPicture hθ hθ' ha ⟨le_rfl, zero_le_one⟩ (.inl rfl), zero_le_one, le_rfl⟩
  have h2 := hB.bentVal_eq_of_family v (hfam (fun _ => 1) id contDiff_const contDiff_id)
    (μ := fun _ => 1) contDiff_const fun a ha =>
      ⟨hy.isGood_loopPicture hθ hθ' ⟨zero_le_one, le_rfl⟩ ha (.inr rfl), zero_le_one, le_rfl⟩
  simp only [id] at h1 h2
  rw [← h2, ← h1, ← bentVal_rayPicture v hB hy.isRayData]
  refine (hB.bentVal_eq_of_retime v (hy.isRayData.isGood hθ hθ')
    (hy.isGood_loopPicture hθ hθ' ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (.inl rfl)) rfl
    (g := Fin.snoc (α := fun _ => ℝ → ℝ) (fun k => lineRadius (rowCoord (y k))) loopRadius)
    (fun k => ?_) (fun k s hs => ?_) (fun k => ?_) (fun k s hs => ?_) (fun k s => ?_)).symm
  · induction k using Fin.lastCases with
    | last => simpa using contDiff_loopRadius
    | cast k => simpa using contDiff_lineRadius (hX k).ne
  · induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, Fin.snoc_last] at hs ⊢
      exact deriv_loopRadius_pos s
    | cast k =>
      simp only [loopPicture, Fin.snoc_castSucc] at hs ⊢
      exact deriv_lineRadius_pos (hX k).ne
        (abs_le.2 ⟨by linarith [(hy.rowCoord_mem k).1], by linarith [hX k]⟩) (by linarith)
  · induction k using Fin.lastCases with
    | last =>
      simp only [loopPicture, rayPicture, Fin.snoc_last,
        loopRadius_of_le (show (-2 / 15 : ℝ) ≤ 1 by norm_num)]
      norm_num [Real.sqrt_sq]
    | cast k =>
      simp only [loopPicture, rayPicture, Fin.snoc_castSucc,
        lineRadius_of_le (show (67 / 60 : ℝ) ≤ 2 by norm_num)]
      norm_num
  · induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      rw [loopRadius_of_ge (by linarith), lineRadius_of_ge (by linarith)]
    | cast k =>
      simp only [Fin.snoc_castSucc]
      exact lineRadius_of_ge (by linarith)
  · induction k using Fin.lastCases with
    | last => simp [loopPicture, rayPicture, sweptRadius, loopMix, rayAngle]
    | cast k => simp [loopPicture, rayPicture, lineMix, neg_div]

end Skein.SLnCounit

end
