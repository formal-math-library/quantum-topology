import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcs

/-!
# Where the middle side passes under the side on top

While they turn from their places in a leg to the plane of the legs, the middle side and the side
on top lie over one another at exactly one share of the turn: there the one on top is the higher,
and the difference of their places to the side changes at a negative rate.

## Main results

* `Canon.ChainMail.existsUnique_turnMeeting`;
* `Canon.ChainMail.turnMeeting_props`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.ChainMail

/-- The turned middles of a middle side and of the side on top, in the range of the turn. -/
lemma middleTurn_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (middleTurn 1 t).1 ∧ (middleTurn 1 t).1 ≤ 1 / 2 ∧ (middleTurn 1 t).2 ≤ -(2 / 3 * t) ∧
      0 ≤ (middleTurn 3 t).2 ∧ (0 < t → 0 < (middleTurn 3 t).1) ∧ 0 ≤ (middleTurn 3 t).1 := by
  obtain ⟨t0, t1⟩ := ht
  simp [middleTurn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · intro h
    nlinarith
  · nlinarith

/-- A middle side and the side on top are nowhere in one direction. -/
theorem cross_middleArm_pos {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    0 < (middleArm 3 t).2 * (middleArm 1 t).1 - (middleArm 1 t).2 * (middleArm 3 t).1 := by
  obtain ⟨a0, a1, b, c, d, -⟩ := middleTurn_bounds ⟨ht.1.le, ht.2⟩
  have l1 : |(middleTurn 1 t).2| ≤ planeLength (middleTurn 1 t) := abs_snd_le_planeLength _
  have l3 : planeLength (middleTurn 3 t) ≤ (middleTurn 3 t).1 + (middleTurn 3 t).2 := by
    have hd := d ht.1
    rw [planeLength, sqrt_le_left (by linarith)]
    nlinarith
  simp only [middleArm]
  set x := (middleTurn 1 t).1
  set w := (middleTurn 1 t).2
  set y := (middleTurn 3 t).1
  set v := (middleTurn 3 t).2
  set A := planeLength (middleTurn 1 t)
  set B := planeLength (middleTurn 3 t)
  have hA : 0 ≤ A := planeLength_nonneg _
  have hd := d ht.1
  have h1 : x * (v - 3 / 4 * t * B) ≥ x * (-(3 / 4 * t * y)) := by
    refine mul_le_mul_of_nonneg_left ?_ a0
    nlinarith [mul_le_mul_of_nonneg_left l3 ht.1.le, mul_nonneg c (sub_nonneg.2 ht.2)]
  nlinarith [mul_pos (mul_pos ht.1 hd) (show (0 : ℝ) < 2 / 3 - 3 / 4 * x by linarith),
    mul_nonneg (mul_nonneg ht.1.le hA) hd.le]

private lemma hasDerivAt_coords {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).1) f'.1 t ∧ HasDerivAt (fun s => (f s).2) f'.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf⟩

/-- A moving plane point keeps its distance times the time increasing, if a polynomial says so. -/
lemma hasDerivAt_mul_planeLength {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f f' t)
    (h0 : f t ≠ 0) (h : 0 ≤ planeLength (f t) ^ 2 + t * ((f t).1 * f'.1 + (f t).2 * f'.2)) :
    ∃ d, 0 ≤ d ∧ HasDerivAt (fun s => s * planeLength (f s)) d t := by
  have hl := planeLength_pos h0
  have hl2 := planeLength_sq (f t)
  obtain ⟨h1, h2⟩ := hasDerivAt_coords hf
  have hne : (f t).1 ^ 2 + (f t).2 ^ 2 ≠ 0 := by
    rw [← hl2]
    exact (pow_pos hl 2).ne'
  refine ⟨(planeLength (f t) ^ 2 + t * ((f t).1 * f'.1 + (f t).2 * f'.2)) / planeLength (f t),
    div_nonneg h hl.le, ?_⟩
  have hs := (hasDerivAt_id t).mul (((h1.pow 2).add (h2.pow 2)).sqrt hne)
  refine hs.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, id_eq, ← planeLength.eq_def]
  field_simp
  ring

/-- The rates of the turn of a middle side and of the side on top. -/
theorem hasDerivAt_middleArm {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∃ d : ℝ × ℝ, HasDerivAt (middleArm 1) d t ∧ d.1 ≤ 0 ∧ d.2 < 0) ∧
      ∃ d : ℝ × ℝ, HasDerivAt (middleArm 3) d t ∧ 0 < d.1 ∧ d.2 < 0 := by
  obtain ⟨t0, t1⟩ := ht
  have hI : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1.le⟩
  have e := hasDerivAt_id t
  have q : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  constructor
  · have hx : HasDerivAt (fun s : ℝ => (2 - s - s ^ 2) / 4) ((-1 - 2 * t) / 4) t :=
      ((e.const_sub 2).sub q).div_const 4
    have hw : HasDerivAt (fun s : ℝ => -(s * (5 - s) / 6)) (-(5 - 2 * t) / 6) t :=
      (((e.mul (e.const_sub 5)).div_const 6).neg).congr_deriv (by simp; ring)
    have hf : HasDerivAt (middleTurn 1) ((-1 - 2 * t) / 4, -(5 - 2 * t) / 6) t := by
      simpa [middleTurn] using hx.prodMk hw
    obtain ⟨d, hd, hd'⟩ := hasDerivAt_mul_planeLength hf (middle_props 1 hI).1 (by
      rw [planeLength_sq]
      simp [middleTurn]
      nlinarith [mul_pos t0 (sub_pos.2 t1), mul_pos (mul_pos t0 t0) (sub_pos.2 t1)])
    refine ⟨((-1 - 2 * t) / 4, -(5 - 2 * t) / 6 - 3 / 4 * d), ?_, by simp only; linarith,
      by simp only; linarith⟩
    have hz := hw.sub (hd'.const_mul (3 / 4 : ℝ))
    exact (hx.prodMk hz).congr_of_eventuallyEq (.of_forall fun s => by
      simp [middleArm, middleTurn]; ring)
  · have hx : HasDerivAt (fun s : ℝ => 3 / 4 * s * (1 - s / 3)) (3 / 4 * (1 - 2 * t / 3)) t :=
      ((e.const_mul (3 / 4 : ℝ)).mul ((e.div_const 3).const_sub 1)).congr_deriv (by simp; ring)
    have hw : HasDerivAt (fun s : ℝ => (1 - s / 2) * (1 - s / 3)) (-(5 / 6) + t / 3) t :=
      (((e.div_const 2).const_sub 1).mul ((e.div_const 3).const_sub 1)).congr_deriv
        (by simp; ring)
    have hf : HasDerivAt (middleTurn 3) (3 / 4 * (1 - 2 * t / 3), -(5 / 6) + t / 3) t := by
      simpa [middleTurn] using hx.prodMk hw
    obtain ⟨d, hd, hd'⟩ := hasDerivAt_mul_planeLength hf (middle_props 3 hI).1 (by
      rw [planeLength_sq]
      simp [middleTurn]
      nlinarith [mul_pos t0 (sub_pos.2 t1), mul_pos (mul_pos t0 t0) (sub_pos.2 t1)])
    refine ⟨(3 / 4 * (1 - 2 * t / 3), -(5 / 6) + t / 3 - 3 / 4 * d), ?_, by simp only; linarith,
      by simp only; linarith⟩
    have hz := hw.sub (hd'.const_mul (3 / 4 : ℝ))
    exact (hx.prodMk hz).congr_of_eventuallyEq (.of_forall fun s => by
      simp [middleArm, middleTurn]; ring)

/-- The difference of the places to the side of a middle side and of the side on top. -/
def turnGap (t : ℝ) : ℝ := (middleDir 1 t).1 - (middleDir 3 t).1

/-- Their crossed product. -/
private def turnSum (t : ℝ) : ℝ :=
  (middleArm 3 t).2 * (middleArm 1 t).1 + (middleArm 1 t).2 * (middleArm 3 t).1

/-- Where the two lie over one another the one on top is above the middle of the leg, the middle
side below it. -/
theorem turnGap_eq_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : turnGap t = 0) :
    0 < t ∧ t < 1 ∧ (middleDir 3 t).2 = -(middleDir 1 t).2 ∧ (middleDir 1 t).2 < 0 ∧
      0 < (middleArm 3 t).2 ∧ turnSum t = 0 := by
  obtain ⟨e0, e1, -, e3⟩ := middleDir_one
  rw [turnGap, sub_eq_zero] at h
  have t0 : 0 < t := ht.1.lt_of_ne' fun e => by
    rw [e, middleDir_zero (by decide), middleDir_three_zero] at h
    norm_num at h
  have t1 : t < 1 := ht.2.lt_of_ne fun e => by
    rw [e, e1, e3, e0] at h
    linarith [strandDisc_props.2.1]
  obtain ⟨-, bneg⟩ := (middleDir_signs 1 ht).2 (by decide)
  have hneg := bneg t0
  have hl1 := planeLength_sq (middleDir 1 t)
  have hl3 := planeLength_sq (middleDir 3 t)
  rw [planeLength_middleDir 1 ht] at hl1
  rw [planeLength_middleDir 3 ht, ← h] at hl3
  have hp1 := planeLength_pos (middle_props 1 ht).2.1
  have hp3 := planeLength_pos (middle_props 3 ht).2.1
  have f : ∀ c, middleArm c t = planeLength (middleArm c t) • middleDir c t ∨
      middleArm c t = 0 := fun c => by
    by_cases hc : planeLength (middleArm c t) = 0
    · right
      by_contra hne
      exact (planeLength_pos hne).ne' hc
    · left
      rw [middleDir, smul_inv_smul₀ hc]
  have g1 := (f 1).resolve_right (middle_props 1 ht).2.1
  have g3 := (f 3).resolve_right (middle_props 3 ht).2.1
  have key : (middleDir 3 t).2 = -(middleDir 1 t).2 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (middleDir 3 t).2 (middleDir 1 t).2 (by linarith) with e | e
    · exfalso
      have := cross_middleArm_pos ⟨t0, ht.2⟩
      rw [g1, g3] at this
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e, ← h] at this
      linarith [mul_comm (planeLength (middleArm 1 t)) (planeLength (middleArm 3 t))]
    · exact e
  refine ⟨t0, t1, key, hneg, ?_, ?_⟩
  · rw [g3]
    simp only [Prod.smul_snd, smul_eq_mul, key]
    exact mul_pos hp3 (by linarith)
  · rw [turnSum, g1, g3]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, key, ← h]
    ring

/-- Where the side on top is still above the middle the crossed product falls. -/
private lemma turnSum_deriv_neg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : 0 < (middleArm 3 t).2) :
    ∃ d < 0, HasDerivAt turnSum d t := by
  obtain ⟨⟨a, ha, a1, a2⟩, b, hb, b1, b2⟩ := hasDerivAt_middleArm ht
  have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have x1 : 0 < (middleArm 1 t).1 := by
    simp [middleArm, middleTurn]
    nlinarith [ht.1, ht.2]
  have x3 := (middle_props 3 hI).2.2.1
  obtain ⟨-, hz⟩ := (middle_props 1 hI).2.2.2 (by decide)
  refine ⟨_, ?_, ((hasDerivAt_coords hb).2.mul (hasDerivAt_coords ha).1).add
    ((hasDerivAt_coords ha).2.mul (hasDerivAt_coords hb).1)⟩
  nlinarith [mul_neg_of_neg_of_pos b2 x1, mul_nonpos_of_nonneg_of_nonpos h.le a1,
    mul_nonpos_of_nonpos_of_nonneg a2.le x3, mul_neg_of_neg_of_pos (hz ht.1) b1]

/-- The middle side and the side on top lie over one another at exactly one share of the turn. -/
theorem existsUnique_turnMeeting : ∃! t, t ∈ Icc (0 : ℝ) 1 ∧ turnGap t = 0 := by
  obtain ⟨e0, e1, -, e3⟩ := middleDir_one
  have hcont : ContinuousOn turnGap (Icc 0 1) := fun t ht =>
    ((contDiffAt_middleDir 1 ht).continuousAt.fst.sub
      (contDiffAt_middleDir 3 ht).continuousAt.fst).continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hcont (show (0 : ℝ) ∈ _ from
    ⟨by simp [turnGap, e1, e3, e0]; linarith [strandDisc_props.2.1],
      by simp [turnGap, middleDir_zero (show (1 : Fin 4) ≠ 3 by decide), middleDir_three_zero]⟩)
  refine ⟨t, ⟨ht, he⟩, fun s ⟨hs, hse⟩ => ?_⟩
  by_contra hne
  obtain ⟨a, b, ha, hb, hab, hza, hzb⟩ : ∃ a b, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ a < b ∧
      turnGap a = 0 ∧ turnGap b = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨s, t, hs, ht, h, hse, he⟩
    · exact ⟨t, s, ht, hs, h, he, hse⟩
  obtain ⟨a0, -, -, -, -, sa⟩ := turnGap_eq_zero ha hza
  obtain ⟨-, b1, -, -, zb, sb⟩ := turnGap_eq_zero hb hzb
  have hI : ∀ x ∈ Icc a b, x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨a0.trans_le hx.1, hx.2.trans_lt b1⟩
  have hz : StrictAntiOn (fun x => (middleArm 3 x).2) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨-, d, hd, -, -⟩ := hasDerivAt_middleArm (hI x hx)
      exact (hasDerivAt_coords hd).2.continuousAt.continuousWithinAt
    · obtain ⟨-, d, hd, -, hd2⟩ := hasDerivAt_middleArm (hI x (interior_subset hx))
      rw [(hasDerivAt_coords hd).2.deriv]
      exact hd2
  have hpos : ∀ x ∈ Icc a b, 0 < (middleArm 3 x).2 := fun x hx => by
    rcases hx.2.eq_or_lt with h | h
    · rw [h]; exact zb
    · exact zb.trans (hz hx (right_mem_Icc.2 hab.le) h)
  have hanti : StrictAntiOn turnSum (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨d, -, hd⟩ := turnSum_deriv_neg (hI x hx) (hpos x hx)
      exact hd.continuousAt.continuousWithinAt
    · obtain ⟨d, hd0, hd⟩ := turnSum_deriv_neg (hI x (interior_subset hx))
        (hpos x (interior_subset hx))
      rw [hd.deriv]
      exact hd0
  have := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  rw [sa, sb] at this
  exact lt_irrefl 0 this

/-- At the meeting the side on top is higher and the gap between the two falls at a nonzero
rate. -/
theorem turnMeeting_props {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : turnGap t = 0) :
    (middleDir 1 t).2 < (middleDir 3 t).2 ∧ ∃ d < 0, HasDerivAt turnGap d t := by
  obtain ⟨t0, t1, key, hneg, hpos, -⟩ := turnGap_eq_zero ht h
  refine ⟨by linarith, ?_⟩
  obtain ⟨d, hd0, hd⟩ := turnSum_deriv_neg ⟨t0, t1⟩ hpos
  have hdiff : ∀ c, DifferentiableAt ℝ (middleDir c) t := fun c =>
    (contDiffAt_middleDir c ht).differentiableAt (by simp)
  set a := deriv (middleDir 1) t
  set b := deriv (middleDir 3) t
  have ha := (hdiff 1).hasDerivAt
  have hb := (hdiff 3).hasDerivAt
  refine ⟨a.1 - b.1, ?_, (hasDerivAt_coords ha).1.sub (hasDerivAt_coords hb).1⟩
  -- the two unit vectors turn at right angles to themselves
  have orth : ∀ c, (middleDir c t).1 * (deriv (middleDir c) t).1 +
      (middleDir c t).2 * (deriv (middleDir c) t).2 = 0 := fun c => by
    have hc := hasDerivAt_coords (hdiff c).hasDerivAt
    have h1 := (hc.1.pow 2).add (hc.2.pow 2)
    have h2 : HasDerivAt (fun s => (middleDir c s).1 ^ 2 + (middleDir c s).2 ^ 2) 0 t := by
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds t0 t1] with s hs
      rw [← planeLength_sq, planeLength_middleDir c hs, one_pow]
    have := h1.unique h2
    simp at this
    linarith
  -- the crossed product is a positive multiple of that of the unit vectors
  set G := fun s => (middleDir 3 s).2 * (middleDir 1 s).1 + (middleDir 1 s).2 * (middleDir 3 s).1
  set P := fun s => planeLength (middleArm 1 s) * planeLength (middleArm 3 s)
  have hne : ∀ c, middleArm c t ≠ 0 := fun c => (middle_props c ht).2.1
  have hP : 0 < P t := mul_pos (planeLength_pos (hne 1)) (planeLength_pos (hne 3))
  have hG : HasDerivAt G (b.2 * (middleDir 1 t).1 + (middleDir 3 t).2 * a.1 +
      (a.2 * (middleDir 3 t).1 + (middleDir 1 t).2 * b.1)) t :=
    ((hasDerivAt_coords hb).2.mul (hasDerivAt_coords ha).1).add
      ((hasDerivAt_coords ha).2.mul (hasDerivAt_coords hb).1)
  have hprod : turnSum =ᶠ[nhds t] fun s => P s * G s := by
    filter_upwards [Icc_mem_nhds t0 t1] with s hs
    have n1 := (planeLength_pos (middle_props 1 hs).2.1).ne'
    have n3 := (planeLength_pos (middle_props 3 hs).2.1).ne'
    simp only [turnSum, P, G, middleDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  obtain ⟨⟨a', ha', -⟩, b', hb', -⟩ := hasDerivAt_middleArm ⟨t0, t1⟩
  have hlen : ∀ {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ}, HasDerivAt f f' t → f t ≠ 0 →
      DifferentiableAt ℝ (fun s => planeLength (f s)) t := fun {f f'} hf h0 => by
    have hne : (f t).1 ^ 2 + (f t).2 ^ 2 ≠ 0 := by
      rw [← planeLength_sq]
      exact (pow_pos (planeLength_pos h0) 2).ne'
    exact ((((hasDerivAt_coords hf).1.pow 2).add ((hasDerivAt_coords hf).2.pow 2)).sqrt hne).differentiableAt
  have hGt : G t = 0 := by
    rw [turnGap, sub_eq_zero] at h
    simp only [G, key, ← h]
    ring
  have hP' := ((hlen ha' (hne 1)).mul (hlen hb' (hne 3))).hasDerivAt
  have hval := hd.unique ((hP'.mul hG).congr_of_eventuallyEq hprod)
  rw [show G t = 0 from hGt, mul_zero, zero_add] at hval
  have hneg' : b.2 * (middleDir 1 t).1 + (middleDir 3 t).2 * a.1 +
      (a.2 * (middleDir 3 t).1 + (middleDir 1 t).2 * b.1) < 0 := by
    by_contra hle
    rw [not_lt] at hle
    simp only [Pi.mul_apply] at hval
    simp only [P] at hP
    nlinarith [mul_nonneg hP.le hle]
  rw [turnGap, sub_eq_zero] at h
  have oa := orth 1
  have ob := orth 3
  rw [← h, key] at ob
  rw [key, ← h] at hneg'
  set c := (middleDir 1 t).1
  set z := (middleDir 1 t).2
  have hlz := planeLength_sq (middleDir 1 t)
  rw [planeLength_middleDir 1 ht] at hlz
  have e : z * (b.2 * c + -z * a.1 + (a.2 * c + z * b.1)) = -(a.1 - b.1) := by
    linear_combination (a.1 - b.1) * hlz + c * oa - c * ob
  nlinarith [mul_pos_of_neg_of_neg hneg hneg']

end Canon.ChainMail

end
