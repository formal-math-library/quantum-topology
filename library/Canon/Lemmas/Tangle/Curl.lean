/-
The framed first Reidemeister move with its handedness: a strand with a kink, in the blackboard
framing, is fixed-end isotopic to the straight strand whose framing makes one full turn. The
framing number of an arc under the isotopies of framed tangles.
-/
import Canon.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.BlackboardFrame
import Canon.Lemmas.Tangle.LinkingExamples

/-!
# The curl of a ribbon

A kink in a ribbon can be pulled straight at the cost of a full twist of the ribbon. This file
proves it by an explicit isotopy, and records which kink gives which twist.

* `TangleB.Curve.kinkedStrand e p`: the strand with a kink of size `p` in the unit box. For
  `p = 0` it is the straight strand descending over `(1/2, 0)`; for `p = 1` its diagram has one
  double point, and the kink is positive for `e = 1` and negative for `e = -1`. It is the image,
  under the shear `(x, y, z) ↦ (x, y, z + 2y)`, of a coil that winds once around the straight
  strand.
* `FramedTangleB.curl pos`: the strand with a full kink in the blackboard framing.
* `FramedTangleB.curl_fixedEndIsotopic`: the curl with the positive kink is fixed-end isotopic
  to the straight strand whose framing makes one right-handed full turn, and the curl with the
  negative kink to the one whose framing makes one left-handed full turn.
* `FramedTangleB.FixedEndIsotopic.exists_perm_framingNumber_eq`,
  `FramedTangleB.IsotopicB.exists_perm_framingNumber_eq` and
  `FramedTangleB.FreeEndIsotopic.exists_perm_framingNumber_eq`: isotopic framed tangles have the
  same framing numbers, up to the numbering of the arcs.
* `FramedTangleB.framingNumber_curl`: the framing number of the curl is `1` for the positive kink
  and `-1` for the negative one.

The isotopy has three stages. On the straight strand the turning frame is moved to the frame
that turns at constant speed. Then the kink grows, the frame `kinkedFrame` still turning once
about the strand. Finally, on the strand with the full kink, this frame is moved along a segment
to the blackboard vector; no vector of the segment is tangent because the kink is large enough.
-/

open Set
open scoped ContDiff

namespace TangleB.Curve

/-! ### Two systems of equations without solutions -/

/-- A system of three equations that has no solution: it says that the field along the strand
with a kink is a multiple of the velocity. -/
theorem kinkedFrame_system_false {e p r σ c q : ℝ} (he : e * e = 1)
    (hsc : σ ^ 2 + c ^ 2 = 1) (hq0 : 0 < q) (hq4 : q ≤ 4)
    (h1 : -e * σ = r * (e * (p / 8) * (2 * q * (σ * (2 * c - 1)))))
    (h2 : -c = r * (-(p / 8) * (2 * q * (σ ^ 2 + (1 - c) * c))))
    (h3 : 2 * p * (1 - c) = r * (-1 - p / 4 * (2 * q * (σ ^ 2 + (1 - c) * c)))) : False := by
  have hσ2 : σ ^ 2 = 1 - c ^ 2 := by linarith
  rw [hσ2] at h2 h3
  -- m = r p q / 4
  have h1' : σ * (1 + r * p * q / 4 * (2 * c - 1)) = 0 := by
    have := congrArg (fun x => e * x) h1
    beta_reduce at this
    have e1 : e * (-e * σ) = -σ := by
      have : e * (-e * σ) = -(e * e) * σ := by ring
      rw [this, he]; ring
    have e2 : e * (r * (e * (p / 8) * (2 * q * (σ * (2 * c - 1))))) =
        (e * e) * (r * (p / 8) * (2 * q * (σ * (2 * c - 1)))) := by ring
    rw [e1, e2, he] at this
    linarith
  rcases mul_eq_zero.1 h1' with hσ | hm
  · -- σ = 0
    have hc2 : c ^ 2 = 1 := by rw [hσ] at hsc; linarith
    have hc : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases hc with rfl | rfl
    · norm_num at h2
    · -- c = -1
      have hm : r * p * q = 2 := by linarith
      have hr : r = 2 - 4 * p := by nlinarith
      rw [hr] at hm
      nlinarith [sq_nonneg (p - 1 / 4), mul_nonneg hq0.le (sq_nonneg (p - 1 / 4))]
  · -- σ ≠ 0 branch
    have : c * (2 * c - 1) = -((1 - c) * (1 + 2 * c)) := by
      have h2' : c = r * p * q / 4 * ((1 - c) * (1 + 2 * c)) := by linarith
      have hm' : r * p * q / 4 * (2 * c - 1) = -1 := by linarith
      calc c * (2 * c - 1) = r * p * q / 4 * ((1 - c) * (1 + 2 * c)) * (2 * c - 1) := by
            rw [← h2']
        _ = (r * p * q / 4 * (2 * c - 1)) * ((1 - c) * (1 + 2 * c)) := by ring
        _ = -((1 - c) * (1 + 2 * c)) := by rw [hm']; ring
    nlinarith

/-- A system of three equations that has no solution: it says that a vector of the segment from
the field along the strand with a kink of size one to the blackboard vector is a multiple of the
velocity. -/
theorem kinkedSegment_system_false {e u r σ c q : ℝ} (he : e * e = 1) (hu1 : u ≤ 1)
    (hsc : σ ^ 2 + c ^ 2 = 1) (hq3 : 2 ≤ q)
    (h1 : -e * σ + u * (0 - -e * σ) = r * (e * (1 / 8) * (2 * q * (σ * (2 * c - 1)))))
    (h2 : -c + u * (-1 - -c) = r * (-(1 / 8) * (2 * q * (σ ^ 2 + (1 - c) * c))))
    (h3 : 2 * (1 - c) + u * (0 - 2 * (1 - c)) =
      r * (-1 - 1 / 4 * (2 * q * (σ ^ 2 + (1 - c) * c)))) : False := by
  have hσ2 : σ ^ 2 = 1 - c ^ 2 := by linarith
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg σ]
  rw [hσ2] at h2 h3
  have h1' : σ * ((1 - u) + r * q / 4 * (2 * c - 1)) = 0 := by
    have := congrArg (fun x => e * x) h1
    beta_reduce at this
    have e1 : e * (-e * σ + u * (0 - -e * σ)) = -(e * e) * ((1 - u) * σ) := by ring
    have e2 : e * (r * (e * (1 / 8) * (2 * q * (σ * (2 * c - 1))))) =
        (e * e) * (r * (1 / 8) * (2 * q * (σ * (2 * c - 1)))) := by ring
    rw [e1, e2, he] at this
    linarith
  rcases mul_eq_zero.1 h1' with hσ | hm
  · have hc2 : c ^ 2 = 1 := by rw [hσ] at hsc; linarith
    have hc : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases hc with rfl | rfl
    · norm_num at h2
    · -- c = -1: r = -2, then u = (1+q)/2 > 1
      have hr : r = -2 := by nlinarith
      rw [hr] at h2
      nlinarith
  · -- σ ≠ 0 branch: (1-u) + m (2c-1) = 0, m = r q / 4
    have h2' : (1 - u) * c + u = r * q / 4 * ((1 - c) * (1 + 2 * c)) := by linarith
    have h4 : 1 - 2 * u + 2 * u * c = 0 := by
      have : ((1 - u) * c + u) * (2 * c - 1) = -(1 - u) * ((1 - c) * (1 + 2 * c)) := by
        calc ((1 - u) * c + u) * (2 * c - 1)
            = (r * q / 4 * (2 * c - 1)) * ((1 - c) * (1 + 2 * c)) := by rw [h2']; ring
          _ = -(1 - u) * ((1 - c) * (1 + 2 * c)) := by
            have : r * q / 4 * (2 * c - 1) = -(1 - u) := by linarith
            rw [this]
      nlinarith
    -- third equation times (2c - 1)
    have h3' : 2 * (1 - u) * (1 - c) = -r - 2 * (r * q / 4) * ((1 - c) * (1 + 2 * c)) := by
      linarith
    have hq0 : q ≠ 0 := by linarith
    have h5 : (1 - u) * (4 * (1 - c) * q + 4) = 0 := by
      have hm' : r * q / 4 * (2 * c - 1) = -(1 - u) := by linarith
      have hr : r * (2 * c - 1) * q = -4 * (1 - u) := by linarith
      have key : 2 * (1 - u) * (1 - c) * (2 * c - 1) * q =
          -(r * (2 * c - 1) * q) - 2 * (r * q / 4 * (2 * c - 1)) * ((1 - c) * (1 + 2 * c)) * q := by
        have := congrArg (fun x => x * ((2 * c - 1) * q)) h3'
        beta_reduce at this
        linarith
      rw [hr, hm'] at key
      nlinarith
    have hu : u = 1 := by
      rcases mul_eq_zero.1 h5 with h | h
      · linarith
      · nlinarith
    subst hu
    have hc : c = 1 / 2 := by linarith
    subst hc
    -- (2): 1 = m ; (3): 0 = -r - 2 m → r = -2m = -2 → m = r q / 4 = -q/2 ≠ 1
    have hm1 : r * q / 4 = 1 := by nlinarith
    have hr2 : r = -2 := by nlinarith
    rw [hr2] at hm1
    linarith

/-! ### The strand with a kink and the field along it -/

/-- The strand with a kink of size `p`, in the unit box: it descends from `(1/2, 0, 1)` to
`(1/2, 0, 0)`. For `p = 0` it is a straight vertical strand; for `p = 1` its diagram, the
projection to the coordinates `x` and `z`, has one double point. The sign `e` is `1` for the
positive kink and `-1` for its mirror image in the plane `x = 1/2`. -/
noncomputable def kinkedStrand (e p t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + e * (p / 8) * ((1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)),
    -(p / 8) * ((1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t)),
    1 - t - p / 4 * ((1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t)))

/-- A field along the strand with a kink of size `p` that makes one full turn about it and is
the blackboard vector `(0, -1, 0)` at both ends; for `p = 0` it is horizontal and turns at
constant speed, right-handed for `e = 1`. -/
noncomputable def kinkedFrame (e p t : ℝ) : ℝ × ℝ × ℝ :=
  (-e * Real.sin (2 * Real.pi * t), -Real.cos (2 * Real.pi * t),
    2 * p * (1 - Real.cos (2 * Real.pi * t)))

/-- The strand with a kink is smooth in its size and its parameter jointly. -/
theorem kinkedStrand_contDiff_prod (e : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkedStrand e q.1 q.2 := by
  unfold kinkedStrand
  fun_prop

/-- The field along the strand with a kink is smooth in the size of the kink and the parameter
jointly. -/
theorem kinkedFrame_contDiff_prod (e : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkedFrame e q.1 q.2 := by
  unfold kinkedFrame
  fun_prop

/-- The strand with a kink is a smooth curve. -/
theorem kinkedStrand_contDiff (e p : ℝ) : ContDiff ℝ ∞ (kinkedStrand e p) := by
  unfold kinkedStrand
  fun_prop

/-- The field along the strand with a kink is smooth. -/
theorem kinkedFrame_contDiff (e p : ℝ) : ContDiff ℝ ∞ (kinkedFrame e p) := by
  unfold kinkedFrame
  fun_prop

/-- The velocity of the strand with a kink. -/
theorem kinkedStrand_hasDerivAt (e p t : ℝ) :
    HasDerivAt (kinkedStrand e p)
      (e * (p / 8) * (2 * Real.pi * (Real.sin (2 * Real.pi * t) *
          (2 * Real.cos (2 * Real.pi * t) - 1))),
        -(p / 8) * (2 * Real.pi * (Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t))),
        -1 - p / 4 * (2 * Real.pi * (Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)))) t := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := (Real.hasDerivAt_cos _).comp t hlin
  have hs : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := (Real.hasDerivAt_sin _).comp t hlin
  have h1c : HasDerivAt (fun t : ℝ => 1 - Real.cos (2 * Real.pi * t))
      (-(-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := hc.const_sub 1
  have hv : HasDerivAt
      (fun t : ℝ => (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t))
      (2 * Real.pi * (Real.sin (2 * Real.pi * t) * (2 * Real.cos (2 * Real.pi * t) - 1))) t :=
    (h1c.mul hc).congr_deriv (by ring)
  have hw : HasDerivAt
      (fun t : ℝ => (1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t))
      (2 * Real.pi * (Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t))) t :=
    (h1c.mul hs).congr_deriv (by ring)
  have hx : HasDerivAt (fun t : ℝ => 1 / 2 + e * (p / 8) *
      ((1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)))
      (e * (p / 8) * (2 * Real.pi * (Real.sin (2 * Real.pi * t) *
          (2 * Real.cos (2 * Real.pi * t) - 1)))) t :=
    (hv.const_mul (e * (p / 8))).const_add (1 / 2)
  have hy : HasDerivAt (fun t : ℝ => -(p / 8) *
      ((1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t)))
      (-(p / 8) * (2 * Real.pi * (Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)))) t :=
    hw.const_mul (-(p / 8))
  have hz : HasDerivAt (fun t : ℝ => 1 - t - p / 4 *
      ((1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t)))
      (-1 - p / 4 * (2 * Real.pi * (Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)))) t :=
    ((hasDerivAt_id t).const_sub 1).sub (hw.const_mul (p / 4))
  exact hx.prodMk (hy.prodMk hz)

/-- The velocity of the strand with a kink, as a derivative. -/
theorem deriv_kinkedStrand (e p t : ℝ) :
    deriv (kinkedStrand e p) t =
      (e * (p / 8) * (2 * Real.pi * (Real.sin (2 * Real.pi * t) *
          (2 * Real.cos (2 * Real.pi * t) - 1))),
        -(p / 8) * (2 * Real.pi * (Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t))),
        -1 - p / 4 * (2 * Real.pi * (Real.sin (2 * Real.pi * t) ^ 2 +
          (1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)))) :=
  (kinkedStrand_hasDerivAt e p t).deriv

/-- The velocity of the strand with a kink never vanishes. -/
theorem deriv_kinkedStrand_ne_zero (e p t : ℝ) : deriv (kinkedStrand e p) t ≠ 0 := by
  rw [deriv_kinkedStrand]
  intro h
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  simp only [Prod.snd_zero, Prod.fst_zero] at h2 h3
  linarith

/-- The strand with a kink is an injective curve. -/
theorem kinkedStrand_injective (e p : ℝ) {s t : ℝ} (h : kinkedStrand e p s = kinkedStrand e p t) :
    s = t := by
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  simp only [kinkedStrand] at h2 h3
  linarith

/-- The strand with a kink starts at the point `(1/2, 0, 1)`. -/
theorem kinkedStrand_zero (e p : ℝ) : kinkedStrand e p 0 = (1 / 2, 0, 1) := by
  simp [kinkedStrand]

/-- The strand with a kink ends at the point `(1/2, 0, 0)`. -/
theorem kinkedStrand_one (e p : ℝ) : kinkedStrand e p 1 = (1 / 2, 0, 0) := by
  simp [kinkedStrand]

/-- The field along the strand with a kink starts as the blackboard vector. -/
theorem kinkedFrame_zero (e p : ℝ) : kinkedFrame e p 0 = (0, -1, 0) := by
  simp [kinkedFrame]

/-- The field along the strand with a kink ends as the blackboard vector. -/
theorem kinkedFrame_one (e p : ℝ) : kinkedFrame e p 1 = (0, -1, 0) := by
  simp [kinkedFrame]

/-- For a kink of size at most one, the strand with a kink stays inside the open unit box
between its end points. -/
theorem kinkedStrand_mem_openBox {e p t : ℝ} (he : e * e = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : kinkedStrand e p t ∈ TangleB.openBox 1 1 := by
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hpi := Real.pi_pos
  set c := Real.cos (2 * Real.pi * t) with hc
  set σ := Real.sin (2 * Real.pi * t) with hσ
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hc2 : -1 ≤ c := Real.neg_one_le_cos _
  -- the two products
  have hv1 : (1 - c) * c ≤ 2 := by nlinarith
  have hv2 : -2 ≤ (1 - c) * c := by nlinarith
  have hw : ((1 - c) * σ) ^ 2 ≤ 27 / 16 := by
    have : ((1 - c) * σ) ^ 2 = (1 - c) ^ 2 * (1 - c ^ 2) := by
      rw [mul_pow]
      have : σ ^ 2 = 1 - c ^ 2 := by linarith
      rw [this]
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg (2 * c + 1)) (show (0 : ℝ) ≤ 4 * c ^ 2 - 12 * c + 11 by
      nlinarith [sq_nonneg (2 * c - 3)])]
  have hw1 : (1 - c) * σ < 3 / 2 := by nlinarith
  have hw2 : -(3 / 2) < (1 - c) * σ := by nlinarith
  have hpw1 : p * ((1 - c) * σ) ≤ 3 / 2 := by
    rcases le_total 0 ((1 - c) * σ) with h | h
    · nlinarith
    · nlinarith
  have hpw2 : -(3 / 2) ≤ p * ((1 - c) * σ) := by
    rcases le_total 0 ((1 - c) * σ) with h | h
    · nlinarith
    · nlinarith
  have hpv1 : p * ((1 - c) * c) ≤ 2 := by
    rcases le_total 0 ((1 - c) * c) with h | h
    · nlinarith
    · nlinarith
  have hpv2 : -2 ≤ p * ((1 - c) * c) := by
    rcases le_total 0 ((1 - c) * c) with h | h
    · nlinarith
    · nlinarith
  have hx : e * (p / 8) * ((1 - c) * c) ≤ 1 / 4 ∧ -(1 / 4) ≤ e * (p / 8) * ((1 - c) * c) := by
    rcases mul_self_eq_one_iff.1 he with rfl | rfl
    · constructor <;> linarith
    · constructor <;> linarith
  -- the sign of the sine
  have hsign : (t ≤ 1 / 2 → 0 ≤ (1 - c) * σ) ∧ (1 / 2 ≤ t → (1 - c) * σ ≤ 0) := by
    constructor
    · intro h
      have : 0 ≤ σ := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith)
      exact mul_nonneg (by linarith) this
    · intro h
      have : σ ≤ 0 := by
        have h1 : Real.sin (2 * Real.pi * t - 2 * Real.pi) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [ht.2]) (by nlinarith)
        rwa [Real.sin_sub_two_pi] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) this
  have hpsign : (t ≤ 1 / 2 → 0 ≤ p * ((1 - c) * σ)) ∧ (1 / 2 ≤ t → p * ((1 - c) * σ) ≤ 0) :=
    ⟨fun h => mul_nonneg hp0 (hsign.1 h), fun h =>
      mul_nonpos_of_nonneg_of_nonpos hp0 (hsign.2 h)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < 1 / 2 + e * (p / 8) * ((1 - c) * c)
    linarith [hx.2]
  · show 1 / 2 + e * (p / 8) * ((1 - c) * c) < 1
    linarith [hx.1]
  · show -1 < -(p / 8) * ((1 - c) * σ)
    linarith
  · show -(p / 8) * ((1 - c) * σ) < 1
    linarith
  · show 0 < 1 - t - p / 4 * ((1 - c) * σ)
    rcases le_total t (1 / 2) with h | h
    · linarith
    · linarith [hpsign.2 h, ht.2]
  · show 1 - t - p / 4 * ((1 - c) * σ) < 1
    rcases le_total t (1 / 2) with h | h
    · linarith [hpsign.1 h, ht.1]
    · linarith

/-! ### The field is nowhere tangent -/

/-- The field along the strand with a kink is nowhere a multiple of the velocity. -/
theorem kinkedFrame_ne_smul_deriv {e : ℝ} (he : e * e = 1) (p t r : ℝ) :
    kinkedFrame e p t ≠ r • deriv (kinkedStrand e p) t := by
  rw [deriv_kinkedStrand]
  intro h
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp only [kinkedFrame, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact kinkedFrame_system_false he hsc Real.pi_pos Real.pi_le_four h1 h2 h3

/-- On the strand with a kink of size one, no vector of the segment from the field along it to
the blackboard vector is a multiple of the velocity. -/
theorem kinkedFrame_segment_ne_smul_deriv {e : ℝ} (he : e * e = 1) (t : ℝ) {u : ℝ} (hu : u ≤ 1)
    (r : ℝ) :
    kinkedFrame e 1 t + u • ((0, -1, 0) - kinkedFrame e 1 t) ≠ r • deriv (kinkedStrand e 1) t := by
  rw [deriv_kinkedStrand]
  intro h
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) h
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  simp only [kinkedFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk_add_mk] at h1 h2 h3
  exact kinkedSegment_system_false (e := e) (u := u) (r := r) (σ := Real.sin (2 * Real.pi * t))
    (c := Real.cos (2 * Real.pi * t)) (q := Real.pi) he hu hsc Real.two_le_pi (by linarith)
    (by linarith) (by linarith)

/-- The smooth step stays within a half of the identity on the unit interval. -/
theorem abs_smoothStep_sub_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |smoothStep t - t| < 1 / 2 := by
  rw [abs_lt]
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · have h1 := smoothStep_lt_half h
    have h2 := smoothStep_nonneg t
    constructor <;> linarith [ht.1]
  · have h1 : smoothStep t = 1 / 2 := smoothStep_eq_half_iff.2 h
    rw [h1, h]
    constructor <;> norm_num
  · have h1 := half_lt_smoothStep h
    have h2 := smoothStep_le_one t
    constructor <;> linarith [ht.2]

/-- On the straight strand, no vector of the segment from the frame that turns once, with the
smooth step as its angle, to the frame that turns once at constant speed is vertical. -/
theorem turningFrame_segment_ne_smul {e : ℝ} (he : e * e = 1) {n : ℤ} (hn : (n : ℝ) = e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    turningFrame n t + s • (kinkedFrame e 0 t - turningFrame n t) ≠
      r • deriv (kinkedStrand e 0) t := by
  rw [deriv_kinkedStrand]
  intro h
  have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) h
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h
  simp only [kinkedFrame, turningFrame, hn, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk,
    Prod.mk_add_mk, zero_div, mul_zero, neg_zero, zero_mul] at h1 h2
  set α := 2 * Real.pi * smoothStep t with hα
  set β := 2 * Real.pi * t with hβ
  have hpi := Real.pi_pos
  -- the two frames are never opposite
  have hcos : -1 < Real.cos (α - β) := by
    have habs : |α - β| < Real.pi := by
      have h0 := abs_smoothStep_sub_lt ht
      have : α - β = 2 * Real.pi * (smoothStep t - t) := by rw [hα, hβ]; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (α - β)) le_rfl habs
    rwa [Real.cos_pi, Real.cos_abs] at this
  have hsa : Real.sin (2 * Real.pi * e * smoothStep t) = e * Real.sin α ∧
      Real.cos (2 * Real.pi * e * smoothStep t) = Real.cos α := by
    rcases mul_self_eq_one_iff.1 he with rfl | rfl
    · simp [hα]
    · have : 2 * Real.pi * (-1) * smoothStep t = -α := by rw [hα]; ring
      rw [this, Real.sin_neg, Real.cos_neg]
      simp
  rw [hsa.1] at h1
  rw [hsa.2] at h2
  have e1 : (1 - s) * Real.sin α + s * Real.sin β = 0 := by
    have : e * ((1 - s) * Real.sin α + s * Real.sin β) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [h] at he
      norm_num at he
    · exact h
  have e2 : (1 - s) * Real.cos α + s * Real.cos β = 0 := by linarith
  have hsum : (1 - 2 * s) ^ 2 + 2 * (s * (1 - s)) * (1 + Real.cos (α - β)) = 0 := by
    have hA := Real.sin_sq_add_cos_sq α
    have hB := Real.sin_sq_add_cos_sq β
    rw [Real.cos_sub]
    have : ((1 - s) * Real.sin α + s * Real.sin β) ^ 2 +
        ((1 - s) * Real.cos α + s * Real.cos β) ^ 2 = 0 := by rw [e1, e2]; ring
    linear_combination this - (1 - s) ^ 2 * hA - s ^ 2 * hB
  have hs0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
  have hprod : 0 ≤ 2 * (s * (1 - s)) * (1 + Real.cos (α - β)) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : (1 - 2 * s) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - 2 * s)]
  have hs2 : s = 1 / 2 := by
    have := (pow_eq_zero_iff two_ne_zero).1 hsq
    linarith
  rw [hs2] at hsum
  nlinarith

end TangleB.Curve

namespace TangleB

/-! ### The strand with a kink as a tangle -/

/-- The sign `1` or `-1` of a kink has square one. -/
theorem Curve.kinkSign_mul_self (pos : Bool) :
    (if pos then (1 : ℝ) else -1) * (if pos then (1 : ℝ) else -1) = 1 := by
  cases pos <;> norm_num

/-- The tangle in the unit box formed by one strand with a kink of size
`Real.smoothTransition s`: for `s ≤ 0` the straight strand descending over the point `(1/2, 0)`,
for `s ≥ 1` the strand with a full kink, whose diagram has one double point; the kink is
positive for `pos = true` and negative otherwise. -/
noncomputable def kinkedTangle (pos : Bool) (s : ℝ) : TangleB 1 0 where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  arc := fun _ => Curve.kinkedStrand (if pos then 1 else -1) (Real.smoothTransition s)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.kinkedStrand_contDiff _ _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => Curve.deriv_kinkedStrand_ne_zero _ _ t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' _ _ _ _ h =>
    ⟨Subsingleton.elim i i', Curve.kinkedStrand_injective _ _ h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ _ ht => Curve.kinkedStrand_mem_openBox (Curve.kinkSign_mul_self pos)
    (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s) ht
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ => by
    rw [Curve.kinkedStrand_zero]
    exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩
  arc_one_mem := fun _ => by
    rw [Curve.kinkedStrand_one]
    exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩

end TangleB

namespace FramedTangleB

open TangleB.Curve

/-! ### The curl and the stages of the isotopy -/

/-- The strand with a kink of size `Real.smoothTransition s`, framed by a field that makes one
full turn about it: for `s ≤ 0` the straight strand with a horizontal framing that turns once at
constant speed, right-handed for `pos = true`. -/
noncomputable def kinkedStage (pos : Bool) (s : ℝ) : FramedTangleB 1 0 where
  toTangleB := TangleB.kinkedTangle pos s
  arcFrame := fun _ => kinkedFrame (if pos then 1 else -1) (Real.smoothTransition s)
  circleFrame := fun j => j.elim0
  arcFrame_not_tangent := fun _ t _ r => kinkedFrame_ne_smul_deriv (kinkSign_mul_self pos) _ t r
  arcFrame_zero := fun _ => kinkedFrame_zero _ _
  arcFrame_one := fun _ => kinkedFrame_one _ _
  arcFrame_contDiff := fun _ => kinkedFrame_contDiff _ _
  circleFrame_not_tangent := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  circleFrame_contDiff := fun j => j.elim0

/-- The curl: the strand with a full kink, in the blackboard framing. Its diagram has one double
point, at `(1/2, 1/2)`, reached at the parameters `1/4` and `3/4`; the branch through `1/4`
passes in front. For `pos = true` that branch runs from the upper right to the lower left, as
the front strand of a positive crossing does; for `pos = false` it runs from the upper left to
the lower right. -/
noncomputable def curl (pos : Bool) : FramedTangleB 1 0 where
  toTangleB := TangleB.kinkedTangle pos 1
  arcFrame := fun _ _ => (0, -1, 0)
  circleFrame := fun j => j.elim0
  arcFrame_not_tangent := fun _ t _ r => by
    show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠
      r • deriv (kinkedStrand (if pos then 1 else -1) (Real.smoothTransition 1)) t
    rw [Real.smoothTransition.one]
    have h := kinkedFrame_segment_ne_smul_deriv (kinkSign_mul_self pos) t (le_refl 1) r
    rwa [one_smul, add_sub_cancel] at h
  arcFrame_zero := fun _ => rfl
  arcFrame_one := fun _ => rfl
  arcFrame_contDiff := fun _ => contDiff_const
  circleFrame_not_tangent := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  circleFrame_contDiff := fun j => j.elim0

/-- The curl carries the blackboard framing. -/
theorem curl_isBlackboard (pos : Bool) : (curl pos).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The arc of the curl. -/
theorem curl_arc (pos : Bool) (i : Fin 1) :
    (curl pos).arc i = kinkedStrand (if pos then 1 else -1) 1 := by
  show kinkedStrand (if pos then 1 else -1) (Real.smoothTransition 1) = _
  rw [Real.smoothTransition.one]

/-- The strands with a kink of growing size, with the field that turns once about them, form a
smooth family of framed tangles with fixed end points. -/
theorem isSmoothFamily_kinkedStage (pos : Bool) :
    IsSmoothFamily (kinkedStage pos) ∧
      TangleB.HasFixedEnds fun s => (kinkedStage pos s).toTangleB := by
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Real.smoothTransition q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨⟨⟨fun _ => rfl, fun _ => rfl, fun _ => (kinkedStrand_contDiff_prod _).comp hρ,
    fun j => j.elim0⟩, fun _ => (kinkedFrame_contDiff_prod _).comp hρ, fun j => j.elim0⟩,
    fun s i => ⟨?_, ?_⟩⟩
  · show kinkedStrand _ _ 0 = kinkedStrand _ _ 0
    rw [kinkedStrand_zero, kinkedStrand_zero]
  · show kinkedStrand _ _ 1 = kinkedStrand _ _ 1
    rw [kinkedStrand_one, kinkedStrand_one]

/-- The straight strand whose framing turns once at constant speed is fixed-end isotopic to the
strand with a full kink whose framing still turns once about it: the kink grows. -/
theorem kinkedStage_zero_fixedEndIsotopic (pos : Bool) :
    (kinkedStage pos 0).FixedEndIsotopic (kinkedStage pos 1) :=
  ⟨kinkedStage pos, (isSmoothFamily_kinkedStage pos).1, (isSmoothFamily_kinkedStage pos).2,
    IsReparam.refl _, IsReparam.refl _⟩

/-- On the strand with a full kink, the framing that turns once about it can be turned into the
blackboard framing. -/
theorem kinkedStage_one_fixedEndIsotopic (pos : Bool) :
    (kinkedStage pos 1).FixedEndIsotopic (curl pos) := by
  refine fixedEndIsotopic_of_segment rfl (fun i t _ u hu r => ?_) (fun j => j.elim0)
  show kinkedFrame (if pos then 1 else -1) (Real.smoothTransition 1) t +
      u • (((0 : ℝ), (-1 : ℝ), (0 : ℝ)) - kinkedFrame (if pos then 1 else -1)
        (Real.smoothTransition 1) t) ≠
      r • deriv (kinkedStrand (if pos then 1 else -1) (Real.smoothTransition 1)) t
  rw [Real.smoothTransition.one]
  exact kinkedFrame_segment_ne_smul_deriv (kinkSign_mul_self pos) t hu.2 r

/-- The integer `1` or `-1` that counts the turns of the framing of a kink, as a real number. -/
theorem kinkTurns_cast (pos : Bool) :
    (((if pos then 1 else -1 : ℤ) : ℤ) : ℝ) = if pos then (1 : ℝ) else -1 := by
  cases pos <;> simp

/-- The straight strand with the turning frame that makes one full turn, right-handed for
`pos = true` and left-handed otherwise, as a framed tangle on the tangle `kinkedTangle pos 0`. -/
noncomputable def kinkedStart (pos : Bool) : FramedTangleB 1 0 where
  toTangleB := TangleB.kinkedTangle pos 0
  arcFrame := fun _ => turningFrame (if pos then 1 else -1)
  circleFrame := fun j => j.elim0
  arcFrame_not_tangent := fun _ t ht r => by
    show turningFrame (if pos then 1 else -1) t ≠
      r • deriv (kinkedStrand (if pos then 1 else -1) (Real.smoothTransition 0)) t
    rw [Real.smoothTransition.zero]
    have h := turningFrame_segment_ne_smul (kinkSign_mul_self pos) (kinkTurns_cast pos) ht
      (s := 0) ⟨le_rfl, zero_le_one⟩ r
    rwa [zero_smul, add_zero] at h
  arcFrame_zero := fun _ => turningFrame_zero _
  arcFrame_one := fun _ => turningFrame_one _
  arcFrame_contDiff := fun _ => turningFrame_contDiff _
  circleFrame_not_tangent := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  circleFrame_contDiff := fun j => j.elim0

/-- On the straight strand, the turning frame that makes one full turn is fixed-end isotopic to
the frame that turns once at constant speed. -/
theorem kinkedStart_fixedEndIsotopic (pos : Bool) :
    (kinkedStart pos).FixedEndIsotopic (kinkedStage pos 0) := by
  refine fixedEndIsotopic_of_segment rfl (fun i t ht u hu r => ?_) (fun j => j.elim0)
  show turningFrame (if pos then 1 else -1) t +
      u • (kinkedFrame (if pos then 1 else -1) (Real.smoothTransition 0) t -
        turningFrame (if pos then 1 else -1) t) ≠
      r • deriv (kinkedStrand (if pos then 1 else -1) (Real.smoothTransition 0)) t
  rw [Real.smoothTransition.zero]
  exact turningFrame_segment_ne_smul (kinkSign_mul_self pos) (kinkTurns_cast pos) ht hu r

/-- **The framed first Reidemeister move, with its handedness.** The strand with a positive
kink, in the blackboard framing, is fixed-end isotopic to the straight strand whose framing makes
one full right-handed turn, and the strand with a negative kink to the straight strand whose
framing makes one full left-handed turn: a kink of a ribbon can be pulled straight at the cost
of a full twist. Here `X` is any framed tangle whose arc is the straight strand descending over
`(1/2, 0)` in the unit box and whose framing is the turning frame with `1` or `-1` turns. -/
theorem curl_fixedEndIsotopic (pos : Bool) {X : FramedTangleB 1 0} (hw : X.width = 1)
    (hh : X.height = 1) (harc : ∀ t ∈ Icc (0 : ℝ) 1, X.arc 0 t = (1 / 2, 0, 1 - t))
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, X.arcFrame 0 t = turningFrame (if pos then 1 else -1) t) :
    (curl pos).FixedEndIsotopic X := by
  have hX : X.IsReparam (kinkedStart pos) := by
    refine isReparam_of_eqOn hw hh (fun i t ht => ?_) (fun j => j.elim0) (fun i t ht => ?_)
      (fun j => j.elim0)
    · rw [Subsingleton.elim i 0, harc t ht]
      show kinkedStrand (if pos then 1 else -1) (Real.smoothTransition 0) t = _
      rw [Real.smoothTransition.zero]
      simp [kinkedStrand]
    · rw [Subsingleton.elim i 0, hframe t ht]
      rfl
  exact (((hX.fixedEndIsotopic.trans (kinkedStart_fixedEndIsotopic pos)).trans
    (kinkedStage_zero_fixedEndIsotopic pos)).trans (kinkedStage_one_fixedEndIsotopic pos)).symm

/-! ### The double point of the curl -/

/-- The double point of the diagram of the curl: at the parameters `1/4` and `3/4` the curl
passes over the point `(1/2, 1/2)` of the diagram, in front of the plane of the diagram at `1/4`
and behind it at `3/4`. -/
theorem curl_arc_quarter (pos : Bool) :
    (curl pos).arc 0 (1 / 4) = (1 / 2, -(1 / 8), 1 / 2) ∧
      (curl pos).arc 0 (3 / 4) = (1 / 2, 1 / 8, 1 / 2) := by
  have h1 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have h3 : 2 * Real.pi * (3 / 4) = 2 * Real.pi - Real.pi / 2 := by ring
  rw [curl_arc]
  constructor
  · simp only [kinkedStrand, h1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num
  · simp only [kinkedStrand, h3, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> norm_num

/-- The velocities of the two branches of the curl at its double point: both descend; for
`pos = true` the branch in front moves to the left and the branch behind to the right, and for
`pos = false` the other way. -/
theorem deriv_curl_arc_quarter (pos : Bool) :
    deriv ((curl pos).arc 0) (1 / 4) =
        (-(if pos then 1 else -1) * (Real.pi / 4), -(Real.pi / 4), -1 - Real.pi / 2) ∧
      deriv ((curl pos).arc 0) (3 / 4) =
        ((if pos then 1 else -1) * (Real.pi / 4), -(Real.pi / 4), -1 - Real.pi / 2) := by
  have h1 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  have h3 : 2 * Real.pi * (3 / 4) = 2 * Real.pi - Real.pi / 2 := by ring
  rw [curl_arc]
  constructor
  · rw [deriv_kinkedStrand]
    simp only [h1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show _ * (1 / 8) * (2 * Real.pi * (1 * (2 * 0 - 1))) = _
      ring
    · show -(1 / 8) * (2 * Real.pi * (1 ^ 2 + (1 - 0) * 0)) = _
      ring
    · show -1 - 1 / 4 * (2 * Real.pi * (1 ^ 2 + (1 - 0) * 0)) = _
      ring
  · rw [deriv_kinkedStrand]
    simp only [h3, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show _ * (1 / 8) * (2 * Real.pi * (-1 * (2 * 0 - 1))) = _
      ring
    · show -(1 / 8) * (2 * Real.pi * ((-1) ^ 2 + (1 - 0) * 0)) = _
      ring
    · show -1 - 1 / 4 * (2 * Real.pi * ((-1) ^ 2 + (1 - 0) * 0)) = _
      ring

/-! ### The framing number under isotopy -/

variable {a c : ℕ}

/-- Framed tangles that are fixed-end isotopic have the same framing numbers, up to the numbering
of the arcs: the number of full turns of the framing around an arc does not change. -/
theorem FixedEndIsotopic.exists_perm_framingNumber_eq {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  obtain ⟨F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, -, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  exact exists_perm_framingNumber_eq_of_family hF hFν h₀ h₀' h₁ h₁'

/-- Framed tangles that are isotopic with free ends have the same framing numbers, up to the
numbering of the arcs. -/
theorem FreeEndIsotopic.exists_perm_framingNumber_eq {T T' : FramedTangleB a c}
    (h : T.FreeEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  obtain ⟨T₁, ⟨f, g, hfg, harc, -⟩, F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  exact FramedTangleB.exists_perm_framingNumber_eq hfg.1 hfg.2.1 hfg.2.2.2.2.2.2.1 harc hF hFν
    h₀ h₀' h₁ h₁'

/-- Isotopic framed tangles have the same framing numbers, up to the numbering of the arcs. -/
theorem IsotopicB.exists_perm_framingNumber_eq {T T' : FramedTangleB a c} (h : T.IsotopicB T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  obtain ⟨T₁, ⟨f, g, hfg, harc, -⟩, F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, -, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  exact FramedTangleB.exists_perm_framingNumber_eq hfg.1 hfg.2.1 hfg.2.2.2.2.2.2.1 harc hF hFν
    h₀ h₀' h₁ h₁'

/-- **The framing number of the curl.** The blackboard framing of the strand with a positive
kink makes one right-handed full turn about it, and that of the strand with a negative kink one
left-handed full turn: the framing numbers are `1` and `-1`. -/
theorem framingNumber_curl (pos : Bool) :
    (curl pos).framingNumber 0 = if pos then 1 else -1 := by
  have hiso : (kinkedStart pos).FixedEndIsotopic (curl pos) :=
    ((kinkedStart_fixedEndIsotopic pos).trans (kinkedStage_zero_fixedEndIsotopic pos)).trans
      (kinkedStage_one_fixedEndIsotopic pos)
  obtain ⟨σ, hσ⟩ := hiso.exists_perm_framingNumber_eq
  have e := hσ 0
  rw [Subsingleton.elim (σ 0) 0] at e
  have hstart : (kinkedStart pos).framingNumber 0 = ((if pos then 1 else -1 : ℤ) : ℝ) := by
    refine framingNumber_of_turningFrame (kinkedStart pos) 0 (x := 1 / 2) one_pos _
      (fun t _ => ?_) (fun t _ => rfl)
    show kinkedStrand (if pos then 1 else -1) (Real.smoothTransition 0) t = _
    rw [Real.smoothTransition.zero]
    simp [kinkedStrand, TangleB.Curve.strand]
  rw [e, hstart]
  exact kinkTurns_cast pos

end FramedTangleB
