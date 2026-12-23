import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Plane
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcsRegular
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.TurnMeeting

/-!
# The three crossings of a block

In the vertical projection two different arcs of the model of a block meet at exactly three
places: the arc on top passes over a middle side while both turn, over the straight middle arc in
the centre, and over the other middle side at the mirrored share. Blocks of either sign have the
same six curves.

## Main definitions

* `Canon.ChainMail.crossedArc`: the arcs under the one on top, in the order along it;
* `Canon.ChainMail.meetingTime`: the shares at which it passes them.

## Main results

* `Canon.ChainMail.coreArc_eq`: the arcs do not depend on the sign of the block;
* `Canon.ChainMail.coreArc_meets`: the three double points, the arc on top being the higher;
* `Canon.ChainMail.coreArc_planeCross`: they are transversal, with the signs of the crossings;
* `Canon.ChainMail.groundPoint_coreArc_eq`: there are no others between different arcs.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Either sign -/

lemma sideCoord_reverse (cL cR : Fin 4) (τ : ℝ) :
    sideCoord cR cL (1 - τ) =
      ((sideCoord cL cR τ).2.1, (sideCoord cL cR τ).1, (sideCoord cL cR τ).2.2) := by
  simp only [sideCoord, sub_sub_cancel, show 4 * (1 - τ) - 2 = 2 - 4 * τ by ring,
    show 2 - 4 * (1 - τ) = 4 * τ - 2 by ring]
  rw [add_comm (middleDir cR _).2]

lemma arcVector_mirror (n : Fin 6) (τ : ℝ) :
    mirrorPoint (arcVector (mirrorArc n) (if mirrorReverse n then 1 - τ else τ)) =
      arcVector n τ := by
  have h := sideCoord_reverse 0 1 τ
  have h' := sideCoord_reverse 1 0 τ
  fin_cases n <;> ext l <;> fin_cases l <;>
    simp [arcVector, mirrorArc, mirrorReverse, mirrorPoint, h, h',
      show 2 - 4 * (1 - τ) = 4 * τ - 2 by ring, show 4 * (1 - τ) - 2 = 2 - 4 * τ by ring,
      add_comm (turnShare (4 * τ - 2))]
  all_goals ring

/-- The arcs of a block are the same for either sign. -/
theorem coreArc_eq (positive : Bool) (n : Fin 6) (τ : ℝ) :
    coreArc positive n τ = surfacePoint (arcVector n τ) := by
  cases positive
  swap; · simp [coreArc]
  have e : ∀ X : E3, mirrorPoint (surfacePoint X) = surfacePoint (mirrorPoint X) := fun X => by
    rw [surfacePoint, surfacePoint, blockGauge_mirrorPoint]
    ext l
    fin_cases l <;> simp [mirrorPoint]
  rw [coreArc, if_neg Bool.false_ne_true, e, arcVector_mirror]

/-- The other middle side is the mirror image of the first, run backwards; so is the arc on top
of itself. -/
lemma coreArc_reverse (positive : Bool) (τ : ℝ) :
    coreArc positive 4 τ = mirrorPoint (coreArc positive 3 (1 - τ)) ∧
      coreArc positive 5 τ = mirrorPoint (coreArc positive 5 (1 - τ)) := by
  simp only [coreArc_eq positive]
  constructor <;>
    (rw [← coreArc_eq false]; simp [coreArc, mirrorArc, mirrorReverse])

/-! ### Coordinates -/

/-- The factor by which the direction of an arc is scaled to the surface. -/
private def arcScale (n : Fin 6) (τ : ℝ) : ℝ := (2 * blockGauge (arcVector n τ))⁻¹

private lemma arcScale_pos (n : Fin 6) (τ : ℝ) : 0 < arcScale n τ :=
  inv_pos.2 (mul_pos two_pos (blockGauge_arcVector_pos n τ))

private lemma coreArc_apply (positive : Bool) (n : Fin 6) (τ : ℝ) (k : Fin 3) :
    coreArc positive n τ k = arcScale n τ * arcVector n τ k := by
  rw [coreArc_eq, surfacePoint, PiLp.smul_apply, smul_eq_mul, arcScale]

lemma turnShare_add_mem (τ : ℝ) :
    turnShare (2 - 4 * τ) + turnShare (4 * τ - 2) ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt τ (1 / 2) with h | h
  · rw [turnShare_eq_zero (s := 4 * τ - 2) (by linarith), add_zero]
    exact turnShare_mem _
  · rw [turnShare_eq_zero (s := 2 - 4 * τ) (by linarith), zero_add]
    exact turnShare_mem _

lemma middleDir_fst_le (c : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (middleDir c t).1 ≤ 1 :=
  (le_abs_self _).trans ((abs_fst_le_planeLength _).trans (planeLength_middleDir c ht).le)

/-- An outer side stays on its side. -/
lemma middleDir_fst_pos {c : Fin 4} (hc : c = 0 ∨ c = 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (middleDir c t).1 := by
  have h := inv_pos.2 (planeLength_pos (middle_props c ht).2.1)
  simp only [middleDir, Prod.smul_fst, smul_eq_mul]
  refine mul_pos h ?_
  rcases hc with rfl | rfl <;> simp [middleArm, middleTurn]
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- The signs of the coordinates in the plane of the directions of the arcs. -/
lemma arcVector_signs (n : Fin 6) (τ : ℝ) :
    ![0 < arcVector n τ 0 ∧ arcVector n τ 1 < 0, arcVector n τ 0 = 0,
      arcVector n τ 0 < 0 ∧ arcVector n τ 1 < 0, arcVector n τ 0 < 0 ∧ 0 ≤ arcVector n τ 1,
      0 < arcVector n τ 0 ∧ 0 ≤ arcVector n τ 1, 0 ≤ arcVector n τ 1] n := by
  have f := arcFall_nonneg τ
  have f' := arcFall_nonneg (1 - τ)
  have hm := turnShare_mem (2 - 4 * τ)
  have hm' := turnShare_mem (4 * τ - 2)
  have a := middleDir_fst_pos (c := 0) (.inl rfl) hm
  have a' := middleDir_fst_pos (c := 0) (.inl rfl) hm'
  have b := middleDir_fst_pos (c := 2) (.inr rfl) hm'
  have c := (middleDir_signs 1 hm).1
  have c' := (middleDir_signs 1 hm').1
  have d := (middleDir_signs 3 (turnShare_add_mem τ)).1
  fin_cases n <;> simp [arcVector, sideCoord]
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact d

/-- The middle side and the arc on top in the range of the turn at their first ends. -/
lemma coreArc_near (positive : Bool) {τ : ℝ} (h : τ ≤ 17 / 50) :
    coreArc positive 3 τ = !₂[-(2 - 4 * τ), (middleDir 1 (turnShare (2 - 4 * τ))).1 / 16,
        (middleDir 1 (turnShare (2 - 4 * τ))).2 / 16] ∧
      coreArc positive 5 τ = !₂[-(2 - 4 * τ), (middleDir 3 (turnShare (2 - 4 * τ))).1 / 16,
        (middleDir 3 (turnShare (2 - 4 * τ))).2 / 16] := by
  have tr : turnShare (4 * τ - 2) = 0 := turnShare_eq_zero (by linarith)
  have hm := turnShare_mem (2 - 4 * τ)
  have key : ∀ p : ℝ × ℝ, planeLength p = 1 →
      surfacePoint (axisPoint 1 (32 - 64 * τ) p.1 p.2) =
        !₂[-(2 - 4 * τ), p.1 / 16, p.2 / 16] := fun p hp => by
    rw [surfacePoint_far (by linarith) hp]
    ext l
    fin_cases l <;> simp [axisPoint, axisDirection]
    ring
  simp only [coreArc_eq]
  constructor
  · rw [← key _ (planeLength_middleDir 1 hm)]
    congr 1
    ext l
    fin_cases l <;>
      simp [arcVector, sideCoord, axisPoint, axisDirection, arcFall_eq_line h, tr,
        arcFall_eq_zero (τ := 1 - τ) (by linarith), middleDir_zero (show (0 : Fin 4) ≠ 3 by decide)]
    all_goals ring
  · rw [← key _ (planeLength_middleDir 3 hm)]
    congr 1
    ext l
    fin_cases l <;> simp [arcVector, axisPoint, axisDirection, tr]

/-- Near the middle the arc on top is not far out along a leg. -/
lemma abs_coreArc_five_lt (positive : Bool) {τ : ℝ} (h : 17 / 50 < τ) (h' : τ ≤ 1 / 2) :
    |coreArc positive 5 τ 0| < 16 / 25 := by
  set a := 64 * τ - 32 with ha
  have hX : arcVector 5 τ = !₂[a, 0, 1] := by
    ext l
    fin_cases l <;> simp [arcVector, turnShare_eq_zero (show 2 - 4 * τ ≤ 71 / 100 by linarith),
      turnShare_eq_zero (show 4 * τ - 2 ≤ 71 / 100 by linarith), middleDir_three_zero, ha]
  rw [coreArc_apply, arcScale, hX]
  set N := ‖(!₂[a, 0, 1] : E3)‖ with hN
  have hN2 : N ^ 2 = a ^ 2 + 1 := by
    simp [hN, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hN0 : 1 ≤ N := by nlinarith [norm_nonneg (!₂[a, 0, 1] : E3)]
  have hone : legBulge 1 = 0 := legBulge_of_large (by norm_num)
  have hQ : blockShape !₂[a, 0, 1] = 1 + legBulge ((1 / N) ^ 2) := by
    rw [blockShape, ← hN]
    simp [hone, ← hN2, div_self (pow_ne_zero 2 (show N ≠ 0 by linarith))]
  have hbound : blockShape !₂[a, 0, 1] ≤ max 1 (N / 8) := by
    rw [hQ, legBulge, sqrt_sq (by positivity)]
    rcases le_or_gt N 8 with h8 | h8
    · have : 1 / 8 ≤ 1 / N := one_div_le_one_div_of_le (by linarith) h8
      rw [legShare, smoothTransition.one_of_one_le (by linarith)]
      simp
    · refine le_max_of_le_right ?_
      have hx : 1 / (8 * (1 / N)) = N / 8 := by field_simp
      rw [hx]
      nlinarith [smoothTransition.nonneg ((1 / N - 1 / 10) / (1 / 40)),
        show legShare (1 / N) = smoothTransition ((1 / N - 1 / 10) / (1 / 40)) from rfl]
  have hQ0 : 1 ≤ blockShape !₂[a, 0, 1] := one_le_blockShape (by simp) (by simp; positivity)
  have e : (2 * blockGauge !₂[a, 0, 1])⁻¹ * (!₂[a, 0, 1] : E3) 0 =
      a * blockShape !₂[a, 0, 1] / (2 * N) := by
    rw [blockGauge, ← hN]
    simp
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos (show 0 < 2 * N by linarith),
    abs_of_pos (show 0 < blockShape !₂[a, 0, 1] by linarith), div_lt_iff₀ (by linarith)]
  have haN : |a| ≤ N := abs_le_of_sq_le_sq (by linarith) (by linarith)
  have ha10 : |a| < 256 / 25 := abs_lt.2 ⟨by linarith, by linarith⟩
  rcases le_max_iff.1 hbound with hb | hb <;> nlinarith [abs_nonneg a]

/-! ### The meeting in the turn -/

/-- Where the turn is neither begun nor done its share grows. -/
lemma exists_hasDerivAt_turnShare {s : ℝ} (h : turnShare s ∈ Ioo (0 : ℝ) 1) :
    ∃ d > 0, HasDerivAt turnShare d s := by
  have hs : 71 / 100 < s := by
    by_contra hle
    linarith [h.1, turnShare_eq_zero (not_lt.1 hle)]
  set g := (1 / s - 1 / 2 - 81 / 100) / (2 / 25) with hg
  have hval : turnShare s = 1 - smoothTransition g := by
    rw [turnShare, if_neg (by linarith), discShare]
  rw [hval] at h
  have g0 : 0 < g := by
    by_contra hle
    linarith [h.2, smoothTransition.zero_of_nonpos (not_lt.1 hle)]
  have g1 : g < 1 := by
    by_contra hle
    linarith [h.1, smoothTransition.one_of_one_le (not_lt.1 hle)]
  have hin : HasDerivAt (fun x : ℝ => (1 / x - 1 / 2 - 81 / 100) / (2 / 25))
      (-(s ^ 2)⁻¹ / (2 / 25)) s := by
    simp only [one_div]
    exact (((hasDerivAt_inv (show s ≠ 0 by linarith)).sub_const _).sub_const _).div_const _
  have hout := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero g).hasDerivAt
  refine ⟨deriv smoothTransition g * ((s ^ 2)⁻¹ / (2 / 25)),
    mul_pos (deriv_smoothTransition_pos g0 g1) (div_pos (inv_pos.2 (by positivity)) (by norm_num)),
    ((hout.comp s hin).const_sub 1 |>.congr_deriv (by ring)).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_gt_nhds (show (1 / 2 : ℝ) < s by linarith)] with x hx
  rw [turnShare, if_neg (not_le.2 hx), discShare]
  rfl

lemma existsUnique_sideMeeting :
    ∃! τ, τ ∈ Ioo (1 / 4 : ℝ) (17 / 50) ∧ turnGap (turnShare (2 - 4 * τ)) = 0 := by
  obtain ⟨t, ⟨ht, hz⟩, huniq⟩ := existsUnique_turnMeeting
  obtain ⟨t0, t1, -⟩ := turnGap_eq_zero ht hz
  obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc' (show (1 / 4 : ℝ) ≤ 17 / 50 by norm_num)
    ((contDiff_turnShare.continuous.comp (continuous_const.sub
      (continuous_const.mul continuous_id))).continuousOn (f := fun τ => turnShare (2 - 4 * τ)))
    (show t ∈ Icc _ _ from
      ⟨(turnShare_eq_zero (s := 2 - 4 * (17 / 50)) (by norm_num)).le.trans t0.le,
        t1.le.trans (turnShare_eq_one (s := 2 - 4 * (1 / 4)) (by norm_num)).ge⟩)
  simp only at he
  have hne : τ ≠ 1 / 4 ∧ τ ≠ 17 / 50 := by
    constructor <;> rintro rfl
    · rw [turnShare_eq_one (by norm_num)] at he; linarith
    · rw [turnShare_eq_zero (by norm_num)] at he; linarith
  refine ⟨τ, ⟨⟨hτ.1.lt_of_ne' hne.1, hτ.2.lt_of_ne hne.2⟩, by rw [he]; exact hz⟩,
    fun σ ⟨_, hσz⟩ => ?_⟩
  have e : turnShare (2 - 4 * σ) = t := huniq _ ⟨turnShare_mem _, hσz⟩
  have inj : InjOn turnShare (turnShare ⁻¹' Ioo 0 1) := by
    intro x hx y hy hxy
    have pos : ∀ {x}, turnShare x ∈ Ioo (0 : ℝ) 1 →
        1 / 2 < x ∧ (1 / x - 1 / 2 - 81 / 100) / (2 / 25) ∈ Icc (0 : ℝ) 1 := fun {x} hx => by
      have h₁ : 1 / 2 < x := by
        by_contra hle
        linarith [hx.1, turnShare_eq_zero (s := x) (by linarith)]
      rw [turnShare, if_neg (not_le.2 h₁), discShare] at hx
      refine ⟨h₁, ?_, ?_⟩ <;> by_contra hle
      · linarith [hx.2, smoothTransition.zero_of_nonpos (not_le.1 hle).le]
      · linarith [hx.1, smoothTransition.one_of_one_le (not_le.1 hle).le]
    obtain ⟨x0, xm⟩ := pos hx
    obtain ⟨y0, ym⟩ := pos hy
    rw [turnShare, turnShare, if_neg (not_le.2 x0), if_neg (not_le.2 y0), discShare, discShare,
      sub_right_inj] at hxy
    have := smoothTransition_strictMonoOn.injOn xm ym hxy
    rw [div_left_inj' (by norm_num), sub_left_inj, sub_left_inj] at this
    simpa using this
  have := inj (x₁ := 2 - 4 * σ) (by rw [mem_preimage, e]; exact ⟨t0, t1⟩)
    (x₂ := 2 - 4 * τ) (by rw [mem_preimage, he]; exact ⟨t0, t1⟩) (e.trans he.symm)
  linarith

/-- The share at which the arc on top passes the first middle side. -/
def sideMeeting : ℝ := existsUnique_sideMeeting.choose

lemma sideMeeting_spec :
    sideMeeting ∈ Ioo (1 / 4 : ℝ) (17 / 50) ∧ turnGap (turnShare (2 - 4 * sideMeeting)) = 0 :=
  existsUnique_sideMeeting.choose_spec.1

/-- The arcs that pass under the one on top, in the order along it. -/
def crossedArc : Fin 3 → Fin 6 := ![3, 1, 4]

/-- The shares at which the arc on top passes them, the same on both arcs. -/
def meetingTime : Fin 3 → ℝ := ![sideMeeting, 1 / 2, 1 - sideMeeting]

theorem meetingTime_mem (i : Fin 3) : meetingTime i ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨⟨a, b⟩, -⟩ := sideMeeting_spec
  fin_cases i <;> constructor <;> simp [meetingTime] <;> linarith

theorem strictMono_meetingTime : StrictMono meetingTime := by
  obtain ⟨⟨a, b⟩, -⟩ := sideMeeting_spec
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> simp [meetingTime] <;> linarith

/-- The straight middle arc and the arc on top in the centre. -/
lemma coreArc_centre (positive : Bool) :
    ∃ c > 0, arcScale 1 (1 / 2) = c ∧ arcScale 5 (1 / 2) = c ∧
      arcVector 1 (1 / 2) = !₂[0, 0, -1] ∧ arcVector 5 (1 / 2) = !₂[0, 0, 1] ∧
      coreArc positive 1 (1 / 2) = !₂[0, 0, -c] ∧ coreArc positive 5 (1 / 2) = !₂[0, 0, c] := by
  have h1 : arcVector 1 (1 / 2) = !₂[0, 0, -1] := by
    ext l
    fin_cases l <;> simp [arcVector]
    norm_num
  have h5 : arcVector 5 (1 / 2) = !₂[0, 0, 1] := by
    ext l
    fin_cases l <;>
      simp [arcVector] <;> norm_num [turnShare_eq_zero, middleDir_three_zero]
  have e : arcScale 1 (1 / 2) = arcScale 5 (1 / 2) := by
    rw [arcScale, arcScale, h1, h5, blockGauge, blockGauge, blockShape, blockShape]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨_, arcScale_pos 5 (1 / 2), e, rfl, h1, h5, ?_, ?_⟩ <;> ext l <;> rw [coreArc_apply]
  · rw [h1, e]
    fin_cases l <;> simp
  · rw [h5]
    fin_cases l <;> simp

private lemma groundPoint_mirrorPoint (x : E3) :
    groundPoint (mirrorPoint x) = (-(groundPoint x).1, (groundPoint x).2) := by
  simp [groundPoint, mirrorPoint]

/-- **The double points of a block:** there the arc on top is the higher. -/
theorem coreArc_meets (positive : Bool) (i : Fin 3) :
    groundPoint (coreArc positive (crossedArc i) (meetingTime i)) =
        groundPoint (coreArc positive 5 (meetingTime i)) ∧
      coreArc positive (crossedArc i) (meetingTime i) 2 < coreArc positive 5 (meetingTime i) 2 := by
  obtain ⟨⟨a, b⟩, hz⟩ := sideMeeting_spec
  obtain ⟨hlow, -⟩ := turnMeeting_props (turnShare_mem _) hz
  obtain ⟨e3, e5⟩ := coreArc_near positive b.le
  rw [turnGap, sub_eq_zero] at hz
  fin_cases i <;> simp [crossedArc, meetingTime]
  · simp [groundPoint, e3, e5, hz]
    linarith
  · obtain ⟨c, hc, -, -, -, -, h1, h5⟩ := coreArc_centre positive
    simp only [one_div] at h1 h5
    simp [groundPoint, h1, h5]
    linarith
  · obtain ⟨r4, r5⟩ := coreArc_reverse positive (1 - sideMeeting)
    rw [sub_sub_cancel] at r4 r5
    rw [r4, r5]
    simp [groundPoint, mirrorPoint, e3, e5, hz]
    linarith

/-- **The double points are transversal,** and the crossed product of the velocities, the lower
first, has their signs. -/
theorem coreArc_planeCross (positive : Bool) (i : Fin 3) :
    ∃ v w : ℝ × ℝ,
      HasDerivAt (fun τ => groundPoint (coreArc positive (crossedArc i) τ)) v (meetingTime i) ∧
      HasDerivAt (fun τ => groundPoint (coreArc positive 5 τ)) w (meetingTime i) ∧
      0 < ![-1, -1, 1] i * Link.planeCross v w := by
  obtain ⟨⟨a, b⟩, hz⟩ := sideMeeting_spec
  set s := sideMeeting
  set T := turnShare (2 - 4 * s)
  obtain ⟨t0, t1, -⟩ := turnGap_eq_zero (turnShare_mem _) hz
  obtain ⟨D, hD, hT⟩ := exists_hasDerivAt_turnShare (s := 2 - 4 * s) ⟨t0, t1⟩
  obtain ⟨-, g, hg, hgap⟩ := turnMeeting_props (turnShare_mem _) hz
  have hd : ∀ c, HasDerivAt (fun x => (middleDir c x).1) (deriv (fun x => (middleDir c x).1) T) T :=
    fun c => ((contDiffAt_middleDir c (turnShare_mem _)).fst.differentiableAt (by simp)).hasDerivAt
  set a₁ := deriv (fun x => (middleDir 1 x).1) T
  set a₃ := deriv (fun x => (middleDir 3 x).1) T
  have hgd : a₁ - a₃ = g := ((hd 1).sub (hd 3)).unique hgap
  have hlin : HasDerivAt (fun τ : ℝ => 2 - 4 * τ) (-4) s := by
    simpa using ((hasDerivAt_id s).const_mul (4 : ℝ)).const_sub 2
  have hT' := hT.comp s hlin
  have key : ∀ (n : Fin 6) (c : Fin 4) (d : ℝ), HasDerivAt (fun x => (middleDir c x).1) d T →
      (∀ τ ≤ 17 / 50, groundPoint (coreArc positive n τ) =
        (-(2 - 4 * τ), (middleDir c (turnShare (2 - 4 * τ))).1 / 16)) →
      HasDerivAt (fun τ => groundPoint (coreArc positive n τ)) (4, d * (D * -4) / 16) s :=
    fun n c d hd e => by
      refine (((hlin.neg.congr_deriv (neg_neg 4)).prodMk
        ((hd.comp s hT').div_const 16))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds b] with τ hτ
      exact e τ hτ.le
  have h3 := key 3 1 a₁ (hd 1) fun τ hτ => by simp [groundPoint, (coreArc_near positive hτ).1]
  have h5 := key 5 3 a₃ (hd 3) fun τ hτ => by simp [groundPoint, (coreArc_near positive hτ).2]
  have hneg : 4 * (a₃ * (D * -4) / 16) - a₁ * (D * -4) / 16 * 4 < 0 := by
    nlinarith [mul_neg_of_pos_of_neg hD hg]
  have hrev : ∀ (n m : Fin 6) (v : ℝ × ℝ),
      (∀ τ, coreArc positive n τ = mirrorPoint (coreArc positive m (1 - τ))) →
      HasDerivAt (fun τ => groundPoint (coreArc positive m τ)) v s →
      HasDerivAt (fun τ => groundPoint (coreArc positive n τ)) (v.1, -v.2) (1 - s) :=
    fun n m v e hv => by
      have h1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) (1 - s) := (hasDerivAt_id _).const_sub 1
      rw [← sub_sub_cancel (1 : ℝ) s] at hv
      have h2 := hv.scomp (1 - s) h1
      have f := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (1 - s) h2).neg
      have g := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (1 - s) h2
      refine ((f.prodMk g).congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun τ => ?_)
      simp [e, groundPoint_mirrorPoint]
  fin_cases i
  · refine ⟨_, _, h3, h5, ?_⟩
    simp [Link.planeCross]
    linarith
  · obtain ⟨c, hc, c1, c5, x1, x5, -, -⟩ := coreArc_centre positive
    have hdiff : ∀ n, DifferentiableAt ℝ (arcScale n) (1 / 2) := fun n => by
      have h := blockGauge_arcVector_pos n (1 / 2)
      exact ((((contDiffAt_blockGauge h).differentiableAt (by simp)).comp (1 / 2 : ℝ)
        ((contDiff_arcVector n).differentiable (by simp) (1 / 2))).const_mul 2).inv (by positivity)
    have hline : HasDerivAt (fun τ : ℝ => 64 * τ - 32) 64 (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (64 : ℝ)).sub_const 32
    have hmul : ∀ n, HasDerivAt (fun τ => arcScale n τ * (64 * τ - 32)) (arcScale n (1 / 2) * 64)
        (1 / 2) := fun n =>
      ((hdiff n).hasDerivAt.fun_mul hline).congr_deriv (by ring)
    refine ⟨(0, c * 64), (c * 64, 0), ?_, ?_, ?_⟩
    · refine ((hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk
        (c1 ▸ hmul 1)).congr_of_eventuallyEq (.of_forall fun τ => ?_)
      simp [crossedArc, groundPoint, coreArc_apply, arcVector]
    · refine ((c5 ▸ hmul 5).prodMk
        (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (show (7 / 20 : ℝ) < 1 / 2 by norm_num),
        eventually_lt_nhds (show (1 / 2 : ℝ) < 13 / 20 by norm_num)] with τ h h'
      simp [groundPoint, coreArc_apply, arcVector, middleDir_three_zero,
        turnShare_eq_zero (show 2 - 4 * τ ≤ 71 / 100 by linarith),
        turnShare_eq_zero (show 4 * τ - 2 ≤ 71 / 100 by linarith)]
    · simp [Link.planeCross]
      positivity
  · refine ⟨_, _, hrev 4 3 _ (fun τ => (coreArc_reverse positive τ).1) h3,
      hrev 5 5 _ (fun τ => (coreArc_reverse positive τ).2) h5, ?_⟩
    simp [Link.planeCross]
    linarith

/-! ### No others -/

/-- The middle side and the arc on top lie over one another only at their meeting. -/
lemma eq_sideMeeting (positive : Bool) {σ τ : ℝ}
    (e : groundPoint (coreArc positive 3 σ) = groundPoint (coreArc positive 5 τ)) :
    σ = sideMeeting ∧ τ = sideMeeting := by
  obtain ⟨ex, ey⟩ := Prod.mk.inj e
  have hx : coreArc positive 3 σ 0 < 0 := by
    rw [coreArc_apply]
    exact mul_neg_of_pos_of_neg (arcScale_pos _ _) (arcVector_signs 3 σ).1
  have hτ : τ < 1 / 2 := by
    rw [ex, coreArc_apply] at hx
    by_contra hle
    refine hx.not_ge (mul_nonneg (arcScale_pos _ _).le ?_)
    simp [arcVector]
    linarith
  have hm := turnShare_mem (2 - 4 * σ)
  rcases le_or_gt σ (17 / 50) with hσ | hσ
  · -- both run along the leg at the same distance
    obtain ⟨e3, -⟩ := coreArc_near positive hσ
    have hτ' : τ ≤ 17 / 50 := by
      by_contra hlt
      have := (abs_lt.1 (abs_coreArc_five_lt positive (not_le.1 hlt) hτ.le)).1
      simp [e3] at ex
      linarith
    obtain ⟨-, e5⟩ := coreArc_near positive hτ'
    simp [e3, e5] at ex ey
    obtain rfl : σ = τ := by linarith
    have hz : turnGap (turnShare (2 - 4 * σ)) = 0 := by rw [turnGap]; linarith
    obtain ⟨t0, t1, -⟩ := turnGap_eq_zero hm hz
    have hI : σ ∈ Ioo (1 / 4 : ℝ) (17 / 50) := by
      constructor <;> by_contra hle
      · linarith [turnShare_eq_one (s := 2 - 4 * σ) (by linarith)]
      · linarith [turnShare_eq_zero (s := 2 - 4 * σ) (by linarith)]
    exact ⟨existsUnique_sideMeeting.unique ⟨hI, hz⟩ sideMeeting_spec,
      existsUnique_sideMeeting.unique ⟨hI, hz⟩ sideMeeting_spec⟩
  · -- the middle side is off the leg
    exfalso
    have hB : 1 ≤ arcVector 3 σ 1 := by
      simp [arcVector, sideCoord, turnShare_eq_zero (show 2 - 4 * σ ≤ 71 / 100 by linarith),
        middleDir_zero (show (1 : Fin 4) ≠ 3 by decide)]
      exact arcFall_nonneg _
    have hA : -arcVector 3 σ 0 ≤ 256 / 25 := by
      have hf : arcFall σ ≤ 231 / 25 := by
        rcases le_or_gt (33 / 50) σ with h | h
        · rw [arcFall_eq_zero h]; norm_num
        · rw [show (231 / 25 : ℝ) = arcFall (17 / 50) by rw [arcFall_eq_line le_rfl]; norm_num]
          refine (antitoneOn_of_deriv_nonpos (convex_Icc (17 / 50 : ℝ) σ)
            contDiff_arcFall.continuous.continuousOn
            ((contDiff_arcFall.differentiable (by simp)).differentiableOn) fun x hx => ?_)
            (left_mem_Icc.2 hσ.le) (right_mem_Icc.2 hσ.le) hσ.le
          rw [interior_Icc] at hx
          obtain ⟨A, hA, hd, -⟩ := exists_hasDerivAt_arcFall (τ := x) (by linarith [hx.2])
          rw [hd.deriv]
          exact hA
      have := middleDir_fst_le 0 (turnShare_mem (4 * σ - 2))
      simp [arcVector, sideCoord]
      linarith
    have hc := arcScale_pos 3 σ
    rw [coreArc_apply] at ex ey
    have hTpos : 0 < turnShare (2 - 4 * τ) := by
      refine (turnShare_mem _).1.lt_of_ne' fun h0 => ?_
      have : coreArc positive 5 τ 1 = 0 := by
        simp [coreArc_apply, arcVector, h0, middleDir_three_zero,
          turnShare_eq_zero (show 4 * τ - 2 ≤ 71 / 100 by linarith)]
      rw [this] at ey
      nlinarith [mul_le_mul_of_nonneg_left hB hc.le]
    have hτ' : 71 / 100 < 2 - 4 * τ := by
      by_contra hle
      linarith [turnShare_eq_zero (not_lt.1 hle)]
    obtain ⟨-, e5⟩ := coreArc_near positive (τ := τ) (by linarith)
    simp [e5] at ex ey
    have := middleDir_fst_le 3 (turnShare_mem (2 - 4 * τ))
    nlinarith [mul_le_mul_of_nonneg_left hB hc.le, mul_le_mul_of_nonneg_left hA hc.le]

/-- **Two different arcs lie over one another only at the three double points.** -/
theorem groundPoint_coreArc_eq (positive : Bool) {n n' : Fin 6} (hne : n ≠ n') {τ τ' : ℝ}
    (e : groundPoint (coreArc positive n τ) = groundPoint (coreArc positive n' τ')) :
    ∃ i, τ = meetingTime i ∧ τ' = meetingTime i ∧
      (n = crossedArc i ∧ n' = 5 ∨ n = 5 ∧ n' = crossedArc i) := by
  suffices key : ∀ (n n' : Fin 6) (τ τ' : ℝ), n < n' →
      groundPoint (coreArc positive n τ) = groundPoint (coreArc positive n' τ') →
      ∃ i, τ = meetingTime i ∧ τ' = meetingTime i ∧ n = crossedArc i ∧ n' = 5 by
    rcases hne.lt_or_gt with h | h
    · obtain ⟨i, a, b, c⟩ := key n n' τ τ' h e
      exact ⟨i, a, b, .inl c⟩
    · obtain ⟨i, a, b, c⟩ := key n' n τ' τ h e.symm
      exact ⟨i, b, a, .inr c.symm⟩
  clear! n n' τ τ'
  intro n n' τ τ' hlt e
  obtain ⟨e0, e1⟩ := Prod.mk.inj e
  rw [coreArc_apply, coreArc_apply] at e0 e1
  have h := arcVector_signs n τ
  have h' := arcVector_signs n' τ'
  have sgn : ∀ {a b : ℝ}, arcScale n τ * a = arcScale n' τ' * b →
      (0 < a → 0 < b) ∧ (a < 0 → b < 0) ∧ (a = 0 → b = 0) := fun {a b} he => by
    have c := arcScale_pos n τ
    have c' := arcScale_pos n' τ'
    refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_⟩
    · exact pos_of_mul_pos_right (he ▸ mul_pos c ha) c'.le
    · exact neg_of_mul_neg_right (he ▸ mul_neg_of_pos_of_neg c ha) c'.le
    · rw [ha, mul_zero] at he
      exact (mul_eq_zero.1 he.symm).resolve_left c'.ne'
  obtain ⟨x₁, x₂, x₃⟩ := sgn e0
  obtain ⟨-, y₂, -⟩ := sgn e1
  have centre : n = 1 → n' = 5 →
      ∃ i, τ = meetingTime i ∧ τ' = meetingTime i ∧ n = crossedArc i ∧ n' = 5 := by
    rintro rfl rfl
    have hτ' : τ' = 1 / 2 := by
      have := x₃ h
      simp [arcVector] at this
      linarith
    subst hτ'
    obtain ⟨c, hc, -, -, -, -, -, h5⟩ := coreArc_centre positive
    have hy : coreArc positive 1 τ 1 = 0 := by
      rw [show coreArc positive 1 τ 1 = coreArc positive 5 (1 / 2) 1 from congrArg Prod.snd e, h5]
      simp
    rw [coreArc_apply, mul_eq_zero] at hy
    have := hy.resolve_left (arcScale_pos 1 τ).ne'
    simp [arcVector] at this
    exact ⟨1, by simp [meetingTime]; linarith, by simp [meetingTime], rfl, rfl⟩
  have first : n = 3 → n' = 5 →
      ∃ i, τ = meetingTime i ∧ τ' = meetingTime i ∧ n = crossedArc i ∧ n' = 5 := by
    rintro rfl rfl
    obtain ⟨a, b⟩ := eq_sideMeeting positive e
    exact ⟨0, a, b, rfl, rfl⟩
  have last : n = 4 → n' = 5 →
      ∃ i, τ = meetingTime i ∧ τ' = meetingTime i ∧ n = crossedArc i ∧ n' = 5 := by
    rintro rfl rfl
    rw [(coreArc_reverse positive τ).1, (coreArc_reverse positive τ').2, groundPoint_mirrorPoint,
      groundPoint_mirrorPoint] at e
    obtain ⟨a, b⟩ := Prod.mk.inj e
    obtain ⟨a', b'⟩ := eq_sideMeeting positive (Prod.ext (neg_inj.1 a) b)
    exact ⟨2, by simp [meetingTime]; linarith, by simp [meetingTime]; linarith, rfl, rfl⟩
  fin_cases n <;> fin_cases n' <;>
    first
      | exact centre rfl rfl
      | exact first rfl rfl
      | exact last rfl rfl
      | exact absurd hlt (by decide)
      | (simp at h h' x₁ x₂ x₃ y₂; exfalso
         first
           | linarith [x₁ h.1, h'.1]
           | linarith [x₂ h.1, h'.1]
           | linarith [y₂ h.2, h'.2]
           | linarith [x₁ h.1]
           | linarith [x₂ h.1]
           | linarith [x₃ h, h'.1]
           | linarith [y₂ h.2])

end Canon.ChainMail

end
