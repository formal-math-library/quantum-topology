/-
The legs of a coupon that replaces a vertex.
-/
import Canon.Lemmas.RibbonGraph.Tail.Step
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Spiders

A vertex whose half edges are straight is replaced by a coupon of size `η²` just below it, with
the legs on its bottom base.  In the coordinates of the vertex the leg with the slope `c` leaves
the base at `(η² c, -2 η²)` along the ray from the origin, turns in the ring of radii between
`4 η²` and `5 η²` to the angle `θ` of its half edge, and follows the half edge from the time `η`
on.  Legs are told apart by their angles, which are compared on the same circle.

## Main definitions

* `Skein.SLnCounit.spiderPoint`: the leg.

## Main results

* `Skein.SLnCounit.spiderPoint_of_le`: from the time `η` on it is the half edge.
* `Skein.SLnCounit.eq_of_spiderPoint_eq`: legs with the angles in one order are disjoint.
* `Skein.SLnCounit.eq_zero_of_spiderPoint_mem`: a leg meets the coupon only in its first point.
-/

open Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-- The slopes of the places of `n` legs on the base of a coupon, between `-1/2` and `1/2`. -/
def spiderSlope (n : ℕ) (k : Fin n) : ℝ :=
  ((k : ℝ) + 1) / (n + 1) - 1 / 2

/-- The slopes lie strictly between `-1/2` and `1/2`. -/
theorem spiderSlope_mem (n : ℕ) (k : Fin n) : spiderSlope n k ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have h : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : ((k : ℝ) + 1) / (n + 1) < 1 := (div_lt_one hn).2 (by linarith)
  have h0 : 0 < ((k : ℝ) + 1) / (n + 1) := by positivity
  constructor <;> simp only [spiderSlope] <;> linarith

/-- The slopes increase. -/
theorem strictMono_spiderSlope (n : ℕ) : StrictMono (spiderSlope n) := by
  intro k l h
  have h' : (k : ℝ) < l := by exact_mod_cast h
  unfold spiderSlope
  gcongr

/-- The angle under which the first point of the leg with the slope `c` is seen. -/
def spiderAngle (c : ℝ) : ℝ :=
  -(π / 2) + arctan (c / 2)

/-- The first angles increase with the slope. -/
theorem strictMono_spiderAngle : StrictMono spiderAngle := fun c d h => by
  have := arctan_strictMono (show c / 2 < d / 2 by linarith)
  simp only [spiderAngle]
  linarith

/-- Two first angles differ by less than `π`. -/
theorem abs_spiderAngle_sub_lt (c d : ℝ) : |spiderAngle c - spiderAngle d| < π := by
  have h1 := arctan_mem_Ioo (c / 2)
  have h2 := arctan_mem_Ioo (d / 2)
  rw [abs_lt]
  constructor <;> simp only [spiderAngle] <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The distance of the first point from the vertex, in units of the size. -/
def spiderArm (c : ℝ) : ℝ :=
  √(c ^ 2 + 4)

/-- The arm is positive. -/
theorem spiderArm_pos (c : ℝ) : 0 < spiderArm c :=
  sqrt_pos.2 (by positivity)

/-- The arm is less than `3` for the slopes of coupons. -/
theorem spiderArm_lt_three {c : ℝ} (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : spiderArm c < 3 :=
  (sqrt_lt' (by norm_num)).2 (by nlinarith [hc.1, hc.2])

/-- The first point of the ray. -/
theorem spiderArm_mul_cos (c : ℝ) : spiderArm c * cos (spiderAngle c) = c := by
  have h : spiderArm c = 2 * √(1 + (c / 2) ^ 2) := by
    rw [spiderArm, show c ^ 2 + 4 = 2 ^ 2 * (1 + (c / 2) ^ 2) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have h0 : (0 : ℝ) < √(1 + (c / 2) ^ 2) := sqrt_pos.2 (by positivity)
  rw [spiderAngle, cos_add, cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two, sin_arctan, h]
  field_simp
  ring

/-- The first point of the ray. -/
theorem spiderArm_mul_sin (c : ℝ) : spiderArm c * sin (spiderAngle c) = -2 := by
  have h : spiderArm c = 2 * √(1 + (c / 2) ^ 2) := by
    rw [spiderArm, show c ^ 2 + 4 = 2 ^ 2 * (1 + (c / 2) ^ 2) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have h0 : (0 : ℝ) < √(1 + (c / 2) ^ 2) := sqrt_pos.2 (by positivity)
  rw [spiderAngle, sin_add, cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two, cos_arctan, h]
  field_simp
  ring

/-- A bound for the derivatives of smooth steps of unit length. -/
def stepBound : ℝ :=
  Classical.choose exists_deriv_smoothStep_le

/-- The bound of the smooth steps is positive and bounds them. -/
theorem stepBound_spec : 0 < stepBound ∧
    ∀ a b t : ℝ, a < b → |deriv (smoothStep a b) t| ≤ stepBound / (b - a) :=
  Classical.choose_spec exists_deriv_smoothStep_le

/-- The size `η` is small enough for a half edge of horizontal speed `ρ`. -/
structure SpiderScale (η ρ : ℝ) : Prop where
  pos : 0 < η
  speed : 3 * stepBound * η < ρ
  reach : 5 * η ≤ ρ

/-- A smaller size is small enough too. -/
theorem SpiderScale.mono {η η' ρ : ℝ} (h : SpiderScale η ρ) (h0 : 0 < η') (hle : η' ≤ η) :
    SpiderScale η' ρ :=
  ⟨h0, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by linarith [stepBound_spec.1])) h.speed,
    le_trans (mul_le_mul_of_nonneg_left hle (by norm_num)) h.reach⟩

/-- The speed of a half edge is positive. -/
theorem SpiderScale.speed_pos {η ρ : ℝ} (h : SpiderScale η ρ) : 0 < ρ :=
  lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 5) h.pos) h.reach

/-- The distance from the vertex along a leg. -/
def spiderRadius (η c ρ u : ℝ) : ℝ :=
  η ^ 2 * spiderArm c * (1 - smoothStep 0 η u) + ρ * u

/-- The angle along a leg, a function of the distance from the vertex. -/
def spiderTurn (η c θ R : ℝ) : ℝ :=
  spiderAngle c + smoothTransition (R / η ^ 2 - 4) * (θ - spiderAngle c)

/-- The leg with the slope `c` towards the half edge with the angle `θ`, the horizontal speed `ρ`
and the speed `z` along the framing, at the time `u`. -/
def spiderPoint (η c θ ρ z u : ℝ) : ℝ × ℝ × ℝ :=
  (spiderRadius η c ρ u * cos (spiderTurn η c θ (spiderRadius η c ρ u)),
    spiderRadius η c ρ u * sin (spiderTurn η c θ (spiderRadius η c ρ u)),
    z * u * smoothStep 0 η u)

variable {η c θ ρ z : ℝ}

/-- The distance from the vertex has the expected derivative. -/
theorem hasDerivAt_spiderRadius (η c ρ u : ℝ) :
    HasDerivAt (spiderRadius η c ρ)
      (ρ - η ^ 2 * spiderArm c * deriv (smoothStep 0 η) u) u := by
  have hs : HasDerivAt (smoothStep 0 η) (deriv (smoothStep 0 η) u) u :=
    ((contDiff_smoothStep _ _).differentiable (by simp) u).hasDerivAt
  have h := ((hs.const_sub 1).const_mul (η ^ 2 * spiderArm c)).add
    ((hasDerivAt_id u).const_mul ρ)
  exact h.congr_deriv (by ring)

/-- The distance from the vertex increases with positive speed. -/
theorem deriv_spiderRadius_pos (h : SpiderScale η ρ) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    (u : ℝ) : 0 < ρ - η ^ 2 * spiderArm c * deriv (smoothStep 0 η) u := by
  have h1 := (abs_le.1 (stepBound_spec.2 0 η u h.pos)).2
  have h2 : η ^ 2 * spiderArm c * deriv (smoothStep 0 η) u ≤
      η ^ 2 * spiderArm c * (stepBound / η) := by
    refine mul_le_mul_of_nonneg_left (by simpa using h1) ?_
    exact mul_nonneg (sq_nonneg _) (spiderArm_pos c).le
  have h3 : η ^ 2 * spiderArm c * (stepBound / η) = spiderArm c * (stepBound * η) := by
    field_simp [h.pos.ne']
  have h4 : spiderArm c * (stepBound * η) ≤ 3 * (stepBound * η) :=
    mul_le_mul_of_nonneg_right (spiderArm_lt_three hc).le
      (mul_nonneg stepBound_spec.1.le h.pos.le)
  linarith [h.speed]

/-- The distance from the vertex is strictly increasing. -/
theorem strictMono_spiderRadius (h : SpiderScale η ρ) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    StrictMono (spiderRadius η c ρ) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_spiderRadius η c ρ u).deriv]
    exact deriv_spiderRadius_pos h hc u

/-- The distance from the vertex at the start. -/
theorem spiderRadius_zero (hη : 0 < η) : spiderRadius η c ρ 0 = η ^ 2 * spiderArm c := by
  simp [spiderRadius, smoothStep_of_le hη le_rfl]

/-- The distance from the vertex is positive. -/
theorem spiderRadius_pos (h : SpiderScale η ρ) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) {u : ℝ}
    (hu : 0 ≤ u) : 0 < spiderRadius η c ρ u := by
  refine lt_of_lt_of_le ?_ ((strictMono_spiderRadius h hc).monotone hu)
  rw [spiderRadius_zero h.pos]
  exact mul_pos (pow_pos h.pos 2) (spiderArm_pos c)

/-- From the time `η` on the leg is the half edge. -/
theorem spiderPoint_of_le (h : SpiderScale η ρ) {u : ℝ} (hu : η ≤ u) :
    spiderPoint η c θ ρ z u = (ρ * u * cos θ, ρ * u * sin θ, z * u) := by
  have hs := smoothStep_of_ge h.pos hu
  have hR : spiderRadius η c ρ u = ρ * u := by simp [spiderRadius, hs]
  have hT : spiderTurn η c θ (ρ * u) = θ := by
    have h2 : 5 ≤ ρ * u / η ^ 2 := by
      rw [le_div_iff₀ (pow_pos h.pos 2), pow_two]
      calc 5 * (η * η) = 5 * η * η := by ring
        _ ≤ ρ * η := mul_le_mul_of_nonneg_right h.reach h.pos.le
        _ ≤ ρ * u := mul_le_mul_of_nonneg_left hu h.speed_pos.le
    rw [spiderTurn, smoothTransition.one_of_one_le (by linarith)]
    ring
  simp [spiderPoint, hR, hT, hs]

/-- The leg starts on the base of the coupon. -/
theorem spiderPoint_zero (hη : 0 < η) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    spiderPoint η c θ ρ z 0 = (η ^ 2 * c, η ^ 2 * -2, 0) := by
  have hT : spiderTurn η c θ (η ^ 2 * spiderArm c) = spiderAngle c := by
    rw [spiderTurn, mul_div_cancel_left₀ _ (pow_ne_zero 2 hη.ne'),
      smoothTransition.zero_of_nonpos (by linarith [spiderArm_lt_three hc])]
    ring
  simp only [spiderPoint, spiderRadius_zero hη, hT, mul_assoc, spiderArm_mul_cos,
    spiderArm_mul_sin, mul_zero, zero_mul]

/-- Points of two legs on different sides of the angles of a common circle are different. -/
theorem eq_of_spiderPoint_eq {c' θ' ρ' z' u u' : ℝ} (h : SpiderScale η ρ)
    (h' : SpiderScale η ρ') (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    (hc' : c' ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (he : spiderPoint η c θ ρ z u = spiderPoint η c' θ' ρ' z' u') :
    spiderRadius η c ρ u = spiderRadius η c' ρ' u' ∧
      ¬ (c < c' ∧ θ < θ' ∧ θ' < θ + 2 * π) := by
  have h1 : _ = _ := congrArg Prod.fst he
  have h2 : _ = _ := congrArg (fun p => p.2.1) he
  simp only [spiderPoint] at h1 h2
  set R := spiderRadius η c ρ u
  set R' := spiderRadius η c' ρ' u'
  have hR : 0 < R := spiderRadius_pos h hc hu
  have hR' : 0 < R' := spiderRadius_pos h' hc' hu'
  have hRR : R = R' := by
    have e : R ^ 2 = R' ^ 2 := by
      have e1 := sin_sq_add_cos_sq (spiderTurn η c θ R)
      have e2 := sin_sq_add_cos_sq (spiderTurn η c' θ' R')
      linear_combination (R * cos (spiderTurn η c θ R) + R' * cos (spiderTurn η c' θ' R')) * h1 +
        (R * sin (spiderTurn η c θ R) + R' * sin (spiderTurn η c' θ' R')) * h2 -
        R ^ 2 * e1 + R' ^ 2 * e2
    exact (pow_left_inj₀ hR.le hR'.le two_ne_zero).1 e
  refine ⟨hRR, fun ⟨hcc, hθ, hθ'⟩ => ?_⟩
  rw [← hRR] at h1 h2
  have hA : ((spiderTurn η c θ R : ℝ) : Real.Angle) = (spiderTurn η c' θ' R : ℝ) :=
    Real.Angle.cos_sin_inj (mul_left_cancel₀ hR.ne' h1) (mul_left_cancel₀ hR.ne' h2)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  have hΦ := strictMono_spiderAngle hcc
  have hΦ' := (abs_lt.1 (abs_spiderAngle_sub_lt c c')).1
  set S := smoothTransition (R / η ^ 2 - 4)
  have hS0 : 0 ≤ S := smoothTransition.nonneg _
  have hS1 : S ≤ 1 := smoothTransition.le_one _
  have hd : spiderTurn η c θ R - spiderTurn η c' θ' R =
      (1 - S) * (spiderAngle c - spiderAngle c') + S * (θ - θ') := by
    simp only [spiderTurn]
    ring
  have hneg : spiderTurn η c θ R - spiderTurn η c' θ' R < 0 := by
    rw [hd]
    rcases eq_or_lt_of_le hS1 with hS | hS
    · rw [hS]
      linarith
    · have h3 := mul_neg_of_pos_of_neg (sub_pos.2 hS) (sub_neg.2 hΦ)
      have h4 := mul_nonpos_of_nonneg_of_nonpos hS0 (sub_nonpos.2 hθ.le)
      linarith
  have hgt : -(2 * π) < spiderTurn η c θ R - spiderTurn η c' θ' R := by
    rw [hd]
    rcases eq_or_lt_of_le hS1 with hS | hS
    · rw [hS]
      linarith
    · have h3 := mul_lt_mul_of_pos_left (show -(2 * π) < spiderAngle c - spiderAngle c' by
        linarith [pi_pos]) (sub_pos.2 hS)
      have h4 := mul_le_mul_of_nonneg_left (show -(2 * π) ≤ θ - θ' by linarith) hS0
      linarith
  rw [hk] at hneg hgt
  have hk0 : (k : ℝ) < 0 := by
    by_contra hk0
    nlinarith [pi_pos]
  have hk1 : (-1 : ℝ) < k := by
    by_contra hk1
    nlinarith [pi_pos]
  have hk0' : k < 0 := by exact_mod_cast hk0
  have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
  omega

/-- A leg meets the coupon only in its first point. -/
theorem eq_zero_of_spiderPoint_mem (h : SpiderScale η ρ) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    {u x y : ℝ} (hu : 0 ≤ u) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (he : spiderPoint η c θ ρ z u = (η ^ 2 * (x - 1 / 2), η ^ 2 * (y - 2), 0)) :
    u = 0 ∧ y = 0 := by
  have h1 : _ = _ := congrArg Prod.fst he
  have h2 : _ = _ := congrArg (fun p => p.2.1) he
  simp only [spiderPoint] at h1 h2
  set R := spiderRadius η c ρ u with hRdef
  have hR := spiderRadius_pos h hc hu
  have hη2 : 0 < η ^ 2 := pow_pos h.pos 2
  have hR0 : η ^ 2 * spiderArm c ≤ R := by
    rw [← spiderRadius_zero (ρ := ρ) h.pos]
    exact (strictMono_spiderRadius h hc).monotone hu
  have hsq : R ^ 2 = (η ^ 2) ^ 2 * ((x - 1 / 2) ^ 2 + (y - 2) ^ 2) := by
    have e1 := sin_sq_add_cos_sq (spiderTurn η c θ R)
    linear_combination (R * cos (spiderTurn η c θ R) + η ^ 2 * (x - 1 / 2)) * h1 +
      (R * sin (spiderTurn η c θ R) + η ^ 2 * (y - 2)) * h2 - R ^ 2 * e1
  have hR4 : R ≤ η ^ 2 * 4 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [hsq, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hT : spiderTurn η c θ R = spiderAngle c := by
    rw [spiderTurn, smoothTransition.zero_of_nonpos
      (by rw [sub_nonpos, div_le_iff₀ hη2]; linarith)]
    ring
  rw [hT] at h2
  have hs : spiderArm c * sin (spiderAngle c) = -2 := spiderArm_mul_sin c
  have key : R * -2 = η ^ 2 * (y - 2) * spiderArm c := by
    rw [← hs, ← h2]
    ring
  have hy0 : y = 0 := by
    by_contra hy0
    have := mul_pos (mul_pos hη2 (spiderArm_pos c)) (lt_of_le_of_ne hy.1 (Ne.symm hy0))
    nlinarith
  have hRe : R = η ^ 2 * spiderArm c := by
    rw [hy0] at key
    linarith
  rw [← spiderRadius_zero (ρ := ρ) h.pos] at hRe
  exact ⟨(strictMono_spiderRadius h hc).injective hRe, hy0⟩

/-- The leg leaves the coupon along the ray of its first point. -/
theorem hasDerivAt_spiderPoint_zero (h : SpiderScale η ρ) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (spiderPoint η c θ ρ z)
      (ρ * cos (spiderAngle c), ρ * sin (spiderAngle c), 0) 0 := by
  have hR : Continuous (spiderRadius η c ρ) :=
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_spiderRadius η c ρ u).continuousAt
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), spiderTurn η c θ (spiderRadius η c ρ u) = spiderAngle c := by
    have hlim : spiderRadius η c ρ 0 < η ^ 2 * 4 := by
      rw [spiderRadius_zero h.pos]
      exact mul_lt_mul_of_pos_left (by linarith [spiderArm_lt_three hc]) (pow_pos h.pos 2)
    filter_upwards [hR.continuousAt.eventually (eventually_lt_nhds hlim)] with u hu
    rw [spiderTurn, smoothTransition.zero_of_nonpos
      (by rw [sub_nonpos, div_le_iff₀ (pow_pos h.pos 2)]; linarith)]
    ring
  have hd : deriv (smoothStep 0 η) 0 = 0 := by
    have hmin : IsLocalMin (smoothStep 0 η) 0 :=
      Filter.Eventually.of_forall fun u => by
        rw [smoothStep_of_le h.pos le_rfl]
        exact smoothStep_nonneg _ _ _
    exact hmin.deriv_eq_zero
  have h1 : HasDerivAt (spiderRadius η c ρ) ρ 0 :=
    (hasDerivAt_spiderRadius η c ρ 0).congr_deriv (by rw [hd]; ring)
  have h3 : HasDerivAt (fun u : ℝ => z * u * smoothStep 0 η u) 0 0 := by
    have hs : HasDerivAt (smoothStep 0 η) 0 0 :=
      ((contDiff_smoothStep 0 η).differentiable (by simp) 0).hasDerivAt.congr_deriv hd
    exact (((hasDerivAt_id (0 : ℝ)).const_mul z).mul hs).congr_deriv
      (by simp [smoothStep_of_le h.pos le_rfl])
  refine HasDerivAt.congr_of_eventuallyEq
    ((h1.mul_const (cos (spiderAngle c))).prodMk
      ((h1.mul_const (sin (spiderAngle c))).prodMk h3)) ?_
  filter_upwards [hev] with u hu
  simp only [spiderPoint, hu]

/-- The velocity of a leg is not along the framing: its radial part is positive. -/
theorem radial_deriv_spiderPoint_pos (h : SpiderScale η ρ) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    {u : ℝ} (hu : 0 ≤ u) {d : ℝ × ℝ × ℝ} (hd : HasDerivAt (spiderPoint η c θ ρ z) d u) :
    d.1 ≠ 0 ∨ d.2.1 ≠ 0 := by
  by_contra hne
  simp only [ne_eq, not_or, not_not] at hne
  have e1 : HasDerivAt (fun v => (spiderPoint η c θ ρ z v).1) d.1 u :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u hd
  have e2 : HasDerivAt (fun v => (spiderPoint η c θ ρ z v).2.1) d.2.1 u :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt u hd
  rw [hne.1] at e1
  rw [hne.2] at e2
  have esq : HasDerivAt (fun v => spiderRadius η c ρ v * spiderRadius η c ρ v) 0 u :=
    (((e1.mul e1).add (e2.mul e2)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => by
        simp only [spiderPoint, Pi.add_apply, Pi.mul_apply]
        linear_combination -(spiderRadius η c ρ v ^ 2) *
          sin_sq_add_cos_sq (spiderTurn η c θ (spiderRadius η c ρ v)))
  have e4 := hasDerivAt_spiderRadius η c ρ u
  have e5 := esq.unique (e4.mul e4)
  have h6 := deriv_spiderRadius_pos h hc u
  have h7 := spiderRadius_pos h hc hu
  nlinarith [mul_pos h6 h7]

/-- Early points of a leg are near the vertex. -/
theorem norm_spiderPoint_le (h : SpiderScale η ρ) (hc : c ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    (hη : η ≤ 1) {u : ℝ} (hu : 0 ≤ u) (huη : u ≤ η) :
    ‖spiderPoint η c θ ρ z u‖ ≤ (3 + ρ + |z|) * η := by
  have hR := spiderRadius_pos h hc hu
  have hρ := h.speed_pos
  have hRle : spiderRadius η c ρ u ≤ (3 + ρ) * η := by
    have h1 : η ^ 2 * spiderArm c * (1 - smoothStep 0 η u) ≤ η * 3 * 1 := by
      refine mul_le_mul (mul_le_mul (by nlinarith [h.pos]) (spiderArm_lt_three hc).le
        (spiderArm_pos c).le h.pos.le) (by linarith [smoothStep_nonneg 0 η u])
        (by linarith [smoothStep_le_one 0 η u]) (by linarith [h.pos])
    have h2 : ρ * u ≤ ρ * η := mul_le_mul_of_nonneg_left huη hρ.le
    rw [spiderRadius]
    linarith
  have hz : |z * u * smoothStep 0 η u| ≤ |z| * η := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (smoothStep_nonneg _ _ _)]
    calc |z| * u * smoothStep 0 η u ≤ |z| * u * 1 :=
          mul_le_mul_of_nonneg_left (smoothStep_le_one _ _ _) (by positivity)
      _ ≤ |z| * η := by rw [mul_one]; exact mul_le_mul_of_nonneg_left huη (abs_nonneg z)
  have habs : ∀ t : ℝ, |t| ≤ 1 → |spiderRadius η c ρ u * t| ≤ spiderRadius η c ρ u := fun t ht => by
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le ht
  have hzn : 0 ≤ |z| * η := mul_nonneg (abs_nonneg z) h.pos.le
  have hρn : 0 ≤ (3 + ρ) * η := mul_nonneg (by linarith) h.pos.le
  simp only [spiderPoint, Prod.norm_def, norm_eq_abs]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith [habs _ (abs_cos_le_one (spiderTurn η c θ (spiderRadius η c ρ u)))]
  · linarith [habs _ (abs_sin_le_one (spiderTurn η c θ (spiderRadius η c ρ u)))]
  · linarith

/-- Legs depend smoothly on all data, the size not vanishing. -/
theorem contDiffAt_spiderPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    {hη hθ hρ hz hu : E → ℝ} {a : E} (eη : ContDiffAt ℝ ∞ hη a) (eθ : ContDiffAt ℝ ∞ hθ a)
    (eρ : ContDiffAt ℝ ∞ hρ a) (ez : ContDiffAt ℝ ∞ hz a) (eu : ContDiffAt ℝ ∞ hu a)
    (h0 : hη a ≠ 0) :
    ContDiffAt ℝ ∞ (fun e => spiderPoint (hη e) c (hθ e) (hρ e) (hz e) (hu e)) a := by
  have hstep : ContDiffAt ℝ ∞ (fun e => smoothStep 0 (hη e) (hu e)) a := by
    have h1 : (fun e => smoothStep 0 (hη e) (hu e)) =
        fun e => Real.smoothTransition (hu e / hη e) := funext fun e => by simp [smoothStep]
    rw [h1]
    exact smoothTransition.contDiffAt.comp a (eu.div eη h0)
  have hR : ContDiffAt ℝ ∞ (fun e => spiderRadius (hη e) c (hρ e) (hu e)) a :=
    (((eη.pow 2).mul contDiffAt_const).mul (contDiffAt_const.sub hstep)).add (eρ.mul eu)
  have hT : ContDiffAt ℝ ∞
      (fun e => spiderTurn (hη e) c (hθ e) (spiderRadius (hη e) c (hρ e) (hu e))) a :=
    contDiffAt_const.add ((smoothTransition.contDiffAt.comp a
      ((hR.div (eη.pow 2) (pow_ne_zero 2 h0)).sub contDiffAt_const)).mul
        (eθ.sub contDiffAt_const))
  exact (hR.mul (contDiff_cos.contDiffAt.comp a hT)).prodMk
    ((hR.mul (contDiff_sin.contDiffAt.comp a hT)).prodMk ((ez.mul eu).mul hstep))

end Skein.SLnCounit

end
