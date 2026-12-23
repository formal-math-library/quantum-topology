/-
Closed plane curves which are star-shaped about a hole of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneAngle
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneFamily
import Canon.Lemmas.Skein.TwicePuncturedDisc.SignedPolar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Star-shaped loops about a hole of the twice-punctured disc

A closed plane curve which runs around a point with positive angular velocity has a smooth
angle function about this point.  If moreover one ray from the point meets the curve only once
in a period, the angle gains exactly `2π` in a period, so the curve is star-shaped about the
point.  For a curve in the interior of the twice-punctured disc which is star-shaped about the
centre of one of the two holes, the radial homotopy onto the circle of radius `5 / 4` about this
centre is an isotopy of vertically framed knots, as soon as its segments avoid the other hole.
Threading a polynomial along the band over the curve is therefore threading it along the loop
around the hole.

## Main results

* `Skein.TwicePuncturedDisc.exists_angle_of_periodic`: the angle of a closed curve gains an
  integer multiple of `2π` in a period.
* `Skein.TwicePuncturedDisc.exists_angle_of_ray`: the angle gains `2π` in a period if one ray
  meets the curve once.
* `Skein.TwicePuncturedDisc.radial_mem_interior_twicePuncturedDisc`: radial segments towards the
  loop around a hole stay in the interior of the twice-punctured disc.
* `Skein.TwicePuncturedDisc.thread_verticalBand_eq_of_radial`,
  `Skein.TwicePuncturedDisc.thread_verticalKnot_circle_eq_of_angle`: the radial retraction onto a
  circle and the reparametrisation of the circle do not change the threading.
* `Skein.TwicePuncturedDisc.thread_verticalBand_eq_thread_circle`: threading along a vertical
  band over a star-shaped loop about a hole is threading along the loop around the hole.
-/

open scoped Manifold ContDiff Topology
open Real Set Polynomial TopologicalSpace MeasureTheory

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The angle of a plane curve about the origin -/

/-- **The angle of a closed curve.**  A smooth closed plane curve `(X, Y)` of period `1` which
avoids the origin has a smooth angle function which gains the same integer multiple `2πk` of `2π`
in each period: `k` is the number of times the curve winds around the origin. -/
theorem exists_angle_of_periodic {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hXp : Function.Periodic X 1) (hYp : Function.Periodic Y 1)
    (hN : ∀ t, 0 < X t ^ 2 + Y t ^ 2) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∀ t, HasDerivAt φ ((X t * deriv Y t - Y t * deriv X t) / (X t ^ 2 + Y t ^ 2)) t) ∧
      (∀ t, φ (t + 1) = φ t + 2 * π * k) ∧
      ∀ t, X t = √(X t ^ 2 + Y t ^ 2) * cos (φ t) ∧ Y t = √(X t ^ 2 + Y t ^ 2) * sin (φ t) := by
  obtain ⟨φ, hφs, hφd, hpol⟩ := exists_angle hX hY hN
  have hρ : 0 < √(X 0 ^ 2 + Y 0 ^ 2) := Real.sqrt_pos.2 (hN 0)
  -- the gain of the angle in a period does not depend on the parameter
  have hdX : ∀ t, deriv X (t + 1) = deriv X t := fun t => by
    rw [← deriv_comp_add_const, show (fun s => X (s + 1)) = X from funext hXp]
  have hdY : ∀ t, deriv Y (t + 1) = deriv Y t := fun t => by
    rw [← deriv_comp_add_const, show (fun s => Y (s + 1)) = Y from funext hYp]
  have hgain : ∀ t, HasDerivAt (fun t => φ (t + 1) - φ t) 0 t := fun t => by
    have h := ((hφd (t + 1)).comp_add_const t 1).sub (hφd t)
    rw [hXp t, hYp t, hdX t, hdY t, sub_self] at h
    exact h
  have hconst : ∀ t, φ (t + 1) - φ t = φ (0 + 1) - φ 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hgain t).differentiableAt) (fun t => (hgain t).deriv) t 0
  -- the gain is a multiple of `2π`
  have hc : cos (φ (0 + 1)) = cos (φ 0) := by
    have h1 := (hpol (0 + 1)).1
    rw [hXp 0, hYp 0] at h1
    exact mul_left_cancel₀ hρ.ne' (h1.symm.trans (hpol 0).1)
  have hs : sin (φ (0 + 1)) = sin (φ 0) := by
    have h1 := (hpol (0 + 1)).2
    rw [hXp 0, hYp 0] at h1
    exact mul_left_cancel₀ hρ.ne' (h1.symm.trans (hpol 0).2)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨φ, k, hφs, hφd, fun t => by linarith [hconst t], hpol⟩

/-- **The angle of a closed curve which meets a ray once.**  Let `(X, Y)` be a smooth closed plane
curve of period `1` with positive angular velocity about the origin, and suppose that the ray from
the origin through the point of parameter `t₀` meets the curve only at the parameters `t₀ + k`
with `k` an integer.  Then the curve has a smooth increasing angle function which gains exactly
`2π` in each period. -/
theorem exists_angle_of_ray {X Y : ℝ → ℝ} {t₀ : ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hXp : Function.Periodic X 1) (hYp : Function.Periodic Y 1)
    (hN : ∀ t, 0 < X t ^ 2 + Y t ^ 2) (hstar : ∀ t, 0 < X t * deriv Y t - Y t * deriv X t)
    (hray : ∀ t, X t * Y t₀ = Y t * X t₀ → 0 < X t * X t₀ + Y t * Y t₀ → ∃ k : ℤ, t = t₀ + k) :
    ∃ φ φ' : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, HasDerivAt φ (φ' t) t) ∧ (∀ t, 0 < φ' t) ∧
      (∀ t, φ (t + 1) = φ t + 2 * π) ∧
      ∀ t, X t = √(X t ^ 2 + Y t ^ 2) * cos (φ t) ∧ Y t = √(X t ^ 2 + Y t ^ 2) * sin (φ t) := by
  obtain ⟨φ, k, hφs, hφd, hφk, hpol⟩ := exists_angle_of_periodic hX hY hXp hYp hN
  have hφpos : ∀ t, 0 < (X t * deriv Y t - Y t * deriv X t) / (X t ^ 2 + Y t ^ 2) := fun t =>
    div_pos (hstar t) (hN t)
  refine ⟨φ, _, hφs, hφd, hφpos, ?_, hpol⟩
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [(hφd t).deriv]
    exact hφpos t
  have hρ : ∀ t, 0 < √(X t ^ 2 + Y t ^ 2) := fun t => Real.sqrt_pos.2 (hN t)
  -- the angle gains at least `2π` in a period
  have hlt : φ t₀ < φ (t₀ + 1) := hmono (by linarith)
  have hk1 : (1 : ℝ) ≤ k := by
    have hk0 : (0 : ℝ) < k := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith [pi_pos, hφk t₀]
    exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast hk0 : (0 : ℤ) < k)
  -- the ray through the point of parameter `t₀` is met again when the angle has gained `2π`
  obtain ⟨s, hsmem, hsφ⟩ := intermediate_value_Icc (show t₀ ≤ t₀ + 1 by linarith)
    hφs.continuous.continuousOn
    (show φ t₀ + 2 * π ∈ Icc (φ t₀) (φ (t₀ + 1)) from
      ⟨by linarith [pi_pos], by nlinarith [pi_pos, hφk t₀]⟩)
  have hcs : cos (φ s) = cos (φ t₀) := by rw [hsφ, cos_add_two_pi]
  have hss : sin (φ s) = sin (φ t₀) := by rw [hsφ, sin_add_two_pi]
  obtain ⟨ρs, hρs, h1x, h1y⟩ : ∃ ρs : ℝ, 0 < ρs ∧ X s = ρs * cos (φ t₀) ∧
      Y s = ρs * sin (φ t₀) :=
    ⟨_, hρ s, by rw [← hcs]; exact (hpol s).1, by rw [← hss]; exact (hpol s).2⟩
  obtain ⟨ρ₀, hρ₀, h2x, h2y⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ X t₀ = ρ₀ * cos (φ t₀) ∧
      Y t₀ = ρ₀ * sin (φ t₀) := ⟨_, hρ t₀, (hpol t₀).1, (hpol t₀).2⟩
  have hsc := sin_sq_add_cos_sq (φ t₀)
  obtain ⟨m, hm⟩ := hray s (by rw [h1x, h1y, h2x, h2y]; ring) (by
    have e : X s * X t₀ + Y s * Y t₀ = ρs * ρ₀ := by
      rw [h1x, h1y, h2x, h2y]
      linear_combination ρs * ρ₀ * hsc
    rw [e]
    exact mul_pos hρs hρ₀)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, add_zero] at hm
    rw [hm] at hsφ
    linarith [pi_pos]
  have hm1 : m = 1 := by
    have h0 : (0 : ℝ) ≤ m := by linarith [hsmem.1]
    have h1 : (m : ℝ) ≤ 1 := by linarith [hsmem.2]
    have h0' : (0 : ℤ) ≤ m := by exact_mod_cast h0
    have h1' : m ≤ 1 := by exact_mod_cast h1
    omega
  rw [hm1, Int.cast_one] at hm
  rw [hm] at hsφ
  -- so the gain is exactly `2π`
  have hk' : (k : ℝ) = 1 := by
    have h2 : 2 * π * (k : ℝ) = 2 * π * 1 := by linarith [hφk t₀]
    exact mul_left_cancel₀ (by positivity) h2
  intro t
  rw [hφk t, hk', mul_one]

/-! ### Radial segments in the twice-punctured disc -/

/-- A point `(a, b)` of the interior of the twice-punctured disc satisfies `a² + b² < 16`,
`(a + 2)² + b² > 1` and `(a - 2)² + b² > 1`. -/
theorem sq_lt_of_mk_mem_interior_twicePuncturedDisc {a b : ℝ}
    (h : !₂[a, b] ∈ Opens.interior twicePuncturedDisc) :
    a ^ 2 + b ^ 2 < 16 ∧ 1 < (a + 2) ^ 2 + b ^ 2 ∧ 1 < (a - 2) ^ 2 + b ^ 2 := by
  have h' : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ interior twicePuncturedDisc := h
  have h0 : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈
      interior (Metric.closedBall (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 4) :=
    interior_mono (fun p hp => by
      rw [Metric.mem_closedBall, euclidean_two_zero, dist_zero_right]
      exact hp.1) h'
  have h1 : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈
      interior (Metric.ball (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
    interior_mono (fun p hp => by
      rw [mem_compl_iff, Metric.mem_ball, not_lt]
      exact hp.2.1) h'
  have h2 : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈
      interior (Metric.ball (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
    interior_mono (fun p hp => by
      rw [mem_compl_iff, Metric.mem_ball, not_lt]
      exact hp.2.2) h'
  rw [interior_closedBall _ (by norm_num), Metric.mem_ball, dist_euclidean_two,
    Real.sqrt_lt' (by norm_num)] at h0
  rw [interior_compl, closure_ball _ (by norm_num), mem_compl_iff, Metric.mem_closedBall, not_le,
    dist_euclidean_two, Real.lt_sqrt (by norm_num)] at h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Radial segments towards the loop around a hole.**  Let `(a, 0)` be the centre of one of the
two holes of the twice-punctured disc and let `(a + ρ c, ρ s)`, with `(c, s)` a unit vector, be a
point of the interior of the disc which is at distance at most `3` from `(a, 0)` or whose
direction `(c, s)` has `16 s² > 1`.  Then the segment from this point to the point of the same
direction on the circle of radius `5 / 4` about `(a, 0)` lies in the interior of the
twice-punctured disc. -/
theorem radial_mem_interior_twicePuncturedDisc {a ρ c s u : ℝ} (ha : a = 2 ∨ a = -2)
    (hcs : c ^ 2 + s ^ 2 = 1) (hρ : 0 < ρ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hmem : !₂[a + ρ * c, ρ * s] ∈ Opens.interior twicePuncturedDisc)
    (hfar : ρ ≤ 3 ∨ 1 < 16 * s ^ 2) :
    !₂[a + ((1 - u) * ρ + u * (5 / 4)) * c, ((1 - u) * ρ + u * (5 / 4)) * s] ∈
      Opens.interior twicePuncturedDisc := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using hmem
  obtain ⟨h16, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc hmem
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hc1 : c ≤ 1 := by linarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hc2 : -1 ≤ c := by linarith [sq_nonneg s, sq_nonneg (c + 1)]
  have hsq : ∀ τ : ℝ, (τ * c) ^ 2 + (τ * s) ^ 2 = τ ^ 2 := fun τ => by
    linear_combination τ ^ 2 * hcs
  have hρ1 : 1 < ρ := by
    have : 1 < ρ ^ 2 := by
      rcases ha with rfl | rfl <;> linarith [hsq ρ]
    nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (1 - u) * ρ + u * (5 / 4) := ⟨_, rfl⟩
  rw [← hσ]
  have hσc : σ * c = (1 - u) * (ρ * c) + u * (5 / 4) * c := by
    rw [hσ]
    ring
  have hconv : σ ^ 2 = (1 - u) * ρ ^ 2 + u * (5 / 4) ^ 2 - u * (1 - u) * (ρ - 5 / 4) ^ 2 := by
    rw [hσ]
    ring
  have hconv' := mul_nonneg (mul_nonneg hu0.le hu1) (sq_nonneg (ρ - 5 / 4))
  have hσ1 : 1 < σ := by
    have h : 0 < (1 - u) * (ρ - 1) + u * (1 / 4) :=
      convex_Ioi (0 : ℝ) (sub_pos.2 hρ1) (by norm_num) hu1 hu.1 (sub_add_cancel 1 u)
    linarith
  have hσsq : 1 < σ ^ 2 := by nlinarith
  have hσ3 : ρ ≤ 3 → 0 < (3 - σ) * (5 - σ) := fun h3 => by
    have e1 := mul_nonneg hu1 (sub_nonneg.2 h3)
    have e2 := mul_pos hu0 (show (0 : ℝ) < 7 / 4 by norm_num)
    exact mul_pos (by linarith) (by linarith)
  rcases ha with rfl | rfl
  · refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
    · have e1 := mul_nonneg hu1 (show 0 ≤ 12 - 4 * (ρ * c) - ρ ^ 2 by linarith [hsq ρ])
      have e2 := mul_pos hu0 (show 0 < 12 - 5 * c - 25 / 16 by linarith)
      linarith [hsq σ]
    · rcases hfar with hfar | hfar
      · linarith [hsq σ, hσ3 hfar, mul_nonneg (show 0 ≤ σ by linarith) (show 0 ≤ 1 + c by linarith)]
      · linarith [hsq σ, sq_nonneg (σ + 4 * c)]
    · linarith [hsq σ]
  · refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
    · have e1 := mul_nonneg hu1 (show 0 ≤ 12 + 4 * (ρ * c) - ρ ^ 2 by linarith [hsq ρ])
      have e2 := mul_pos hu0 (show 0 < 12 + 5 * c - 25 / 16 by linarith)
      linarith [hsq σ]
    · linarith [hsq σ]
    · rcases hfar with hfar | hfar
      · linarith [hsq σ, hσ3 hfar, mul_nonneg (show 0 ≤ σ by linarith) (show 0 ≤ 1 - c by linarith)]
      · linarith [hsq σ, sq_nonneg (σ - 4 * c)]

/-! ### Threading along star-shaped loops -/

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Radial retraction of a star-shaped loop onto a circle.**  Let
`t ↦ (a + ρ t cos φ t, ρ t sin φ t)` be a closed curve of period `1` with positive radius `ρ` and
increasing angle `φ` about the point `(a, 0)`, the angle gaining `2π` in a period, and let
`b > 0`.  If the radial segments from the curve to the circle of radius `b` about `(a, 0)` lie in
the interior of the twice-punctured disc, threading a polynomial along a vertical band over the
curve is threading it along the vertically framed knot at height `0` over the circle, run through
with the angle `φ`. -/
theorem thread_verticalBand_eq_of_radial {a b r : ℝ} {ρ φ φ' h : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h) (hρp : ∀ t, ρ (t + 1) = ρ t)
    (hφp : ∀ t, φ (t + 1) = φ t + 2 * π) (hhp : ∀ t, h (t + 1) = h t)
    (hφd : ∀ t, HasDerivAt φ (φ' t) t) (hφpos : ∀ t, 0 < φ' t) (hρpos : ∀ t, 0 < ρ t)
    (hb : 0 < b) (hr : 0 < r)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      !₂[a + ((1 - u) * ρ t + u * b) * cos (φ t), ((1 - u) * ρ t + u * b) * sin (φ t)] ∈
        Opens.interior twicePuncturedDisc) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc !₂[a + ρ t * cos (φ t), ρ t * sin (φ t)]) h r) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand (fun t => toDisc !₂[a + b * cos (φ t), b * sin (φ t)])
          (fun _ => 0) (1 / 4) := by
  have hσpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < (1 - u) * ρ t + u * b := fun u hu t =>
    convex_Ioi (0 : ℝ) (hρpos t) hb (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  have hσs : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * ρ q.2 + q.1 * b :=
    ((contDiff_const.sub contDiff_fst).mul (hρ.comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_const)
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[a + ((1 - q.1) * ρ q.2 + q.1 * b) * cos (φ q.2),
        ((1 - q.1) * ρ q.2 + q.1 * b) * sin (φ q.2)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using contDiff_const.add (hσs.mul (contDiff_cos.comp (hφ.comp contDiff_snd)))
    · simpa using hσs.mul (contDiff_sin.comp (hφ.comp contDiff_snd))
  have hρd : ∀ t, HasDerivAt ρ (deriv ρ t) t := fun t =>
    ((hρ.differentiable (by simp)) t).hasDerivAt
  have hd : ∀ u t : ℝ, HasDerivAt (fun t => (!₂[a + ((1 - u) * ρ t + u * b) * cos (φ t),
        ((1 - u) * ρ t + u * b) * sin (φ t)] : EuclideanSpace ℝ (Fin 2)))
      !₂[(1 - u) * deriv ρ t * cos (φ t) - ((1 - u) * ρ t + u * b) * (sin (φ t) * φ' t),
        (1 - u) * deriv ρ t * sin (φ t) + ((1 - u) * ρ t + u * b) * (cos (φ t) * φ' t)] t := by
    intro u t
    have hσd : HasDerivAt (fun t => (1 - u) * ρ t + u * b) ((1 - u) * deriv ρ t) t :=
      ((hρd t).const_mul (1 - u)).add_const (u * b)
    have h1 : HasDerivAt (fun t => a + ((1 - u) * ρ t + u * b) * cos (φ t))
        ((1 - u) * deriv ρ t * cos (φ t) + ((1 - u) * ρ t + u * b) * (-sin (φ t) * φ' t)) t :=
      (hσd.mul (hφd t).cos).const_add a
    have h2 : HasDerivAt (fun t => ((1 - u) * ρ t + u * b) * sin (φ t))
        ((1 - u) * deriv ρ t * sin (φ t) + ((1 - u) * ρ t + u * b) * (cos (φ t) * φ' t)) t :=
      hσd.mul (hφd t).sin
    have h1' : (1 - u) * deriv ρ t * cos (φ t) + ((1 - u) * ρ t + u * b) * (-sin (φ t) * φ' t) =
        (1 - u) * deriv ρ t * cos (φ t) - ((1 - u) * ρ t + u * b) * (sin (φ t) * φ' t) := by ring
    rw [h1'] at h1
    exact hasDerivAt_euclidean_two h1 h2
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      (!₂[a + ((1 - u) * ρ t + u * b) * cos (φ t), ((1 - u) * ρ t + u * b) * sin (φ t)] :
        EuclideanSpace ℝ (Fin 2)) = !₂[a + ((1 - u) * ρ t' + u * b) * cos (φ t'),
          ((1 - u) * ρ t' + u * b) * sin (φ t')] → ∃ k : ℤ, t' = t + k := by
    intro u hu t t' heq
    obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 heq
    rcases signedPolar_eq_imp (r := fun t => (1 - u) * ρ t + u * b) (φ := φ) (φ' := φ')
        (fun t => by simp only [hρp t]) hφp hφd hφpos
        (fun s s' _ => (add_pos (hσpos u hu s) (hσpos u hu s')).ne')
        (t := t) (t' := t') (by linarith) e2 with hk | ⟨h0, -⟩
    · exact hk
    · exact absurd h0 (hσpos u hu t).ne'
  have key := thread_verticalBand_eq_of_planeFamily (thickenedOrientation orientation) A
    (c := fun _ : Fin 1 => fun q : ℝ × ℝ => !₂[a + ((1 - q.1) * ρ q.2 + q.1 * b) * cos (φ q.2),
      ((1 - q.1) * ρ q.2 + q.1 * b) * sin (φ q.2)])
    (c' := fun _ u t => !₂[(1 - u) * deriv ρ t * cos (φ t) -
        ((1 - u) * ρ t + u * b) * (sin (φ t) * φ' t),
      (1 - u) * deriv ρ t * sin (φ t) + ((1 - u) * ρ t + u * b) * (cos (φ t) * φ' t)])
    (h := fun _ q => (1 - q.1) * h q.2) (r := fun _ u => (1 - u) * r + u * (1 / 4))
    (fun _ => hc) (fun _ => (contDiff_const.sub contDiff_fst).mul (hh.comp contDiff_snd))
    (fun _ => ((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const))
    (fun _ u t => by simp only [hρp t, hφp t, cos_add_two_pi, sin_add_two_pi])
    (fun _ u t => by simp only [hhp t])
    (fun u hu _ =>
      convex_Ioi (0 : ℝ) hr (by norm_num) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u))
    (fun u hu _ t => hmem u hu t)
    (fun u _ _ t => hd u t)
    (fun u hu _ t => signedPolar_velocity_ne_zero (hφpos t) fun h0 =>
      absurd h0 (hσpos u hu t).ne')
    (fun u hu i j t t' heq => Or.inl ⟨Subsingleton.elim i j, hsep u hu t t' heq⟩) (fun _ => p)
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  exact key

/-- **Reparametrising a circle.**  Threading a polynomial along the vertically framed knot at
height `0` over a circle in the interior of the twice-punctured disc does not depend on the
increasing angle function, gaining `2π` in a period, with which the circle is run through. -/
theorem thread_verticalKnot_circle_eq_of_angle {a b : ℝ} {φ φ' : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφp : ∀ t, φ (t + 1) = φ t + 2 * π) (hφd : ∀ t, HasDerivAt φ (φ' t) t)
    (hφpos : ∀ t, 0 < φ' t) (hb : b ≠ 0)
    (hmem : ∀ θ : ℝ, !₂[a + b * cos θ, b * sin θ] ∈ Opens.interior twicePuncturedDisc)
    (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc !₂[a + b * cos (φ t), b * sin (φ t)])
          (fun _ => 0) (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand (fun t => toDisc !₂[a + b * cos (angle t), b * sin (angle t)])
          (fun _ => 0) (1 / 4) := by
  have hφs : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * φ q.2 + q.1 * (2 * π * q.2) :=
    ((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.mul contDiff_snd))
  have hd : ∀ u t : ℝ, HasDerivAt (fun t => (1 - u) * φ t + u * (2 * π * t))
      ((1 - u) * φ' t + u * (2 * π)) t := by
    intro u t
    have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact ((hφd t).const_mul (1 - u)).add (h1.const_mul u)
  have key := thread_verticalKnot_eq_of_signedPolar_path A (x := fun _ => a) (y := fun _ => 0)
    (r := fun _ => b) (r' := fun _ => 0) (φ := fun q => (1 - q.1) * φ q.2 + q.1 * (2 * π * q.2))
    (φ' := fun q => (1 - q.1) * φ' q.2 + q.1 * (2 * π)) (h := fun _ => 0)
    contDiff_const contDiff_const contDiff_const hφs contDiff_const (fun _ _ => rfl)
    (fun u t => by
      simp only [hφp t]
      ring)
    (fun _ _ => rfl) (fun _ t => hasDerivAt_const t b) hd
    (fun u hu t =>
      convex_Ioi (0 : ℝ) (hφpos t) two_pi_pos (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u))
    (fun _ _ _ h0 => absurd h0 hb) (fun _ _ _ _ _ h0 => hb (by linarith))
    (fun _ _ _ _ h0 => absurd h0 hb) (fun _ _ _ => by simpa using hmem _) p
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  exact key

/-- **Threading along a star-shaped loop about a hole.**  Let `(x, y)` be a smooth closed curve
of period `1` in the interior of the twice-punctured disc, and `(a, 0)` with `a = ±2` the centre
of one of the two holes.  Suppose that the curve has positive angular velocity about `(a, 0)`,
that the ray from `(a, 0)` through the point of parameter `t₀` meets the curve only at the
parameters `t₀ + k` with `k` an integer, and that every point of the curve is at distance at most
`3` from `(a, 0)` or has a direction `(c, s)` from `(a, 0)` with `16 s² > 1`.  Then threading a
polynomial along a vertical band over the curve, with any smooth heights of period `1`, is
threading it along the loop around the hole: the vertically framed knot at height `0` over the
circle of radius `5 / 4` about `(a, 0)`. -/
theorem thread_verticalBand_eq_thread_circle {a : ℝ} (ha : a = 2 ∨ a = -2) {x y h : ℝ → ℝ}
    {r t₀ : ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hh : ContDiff ℝ ∞ h)
    (hxp : Function.Periodic x 1) (hyp : Function.Periodic y 1) (hhp : Function.Periodic h 1)
    (hr : 0 < r) (hmem : ∀ t, !₂[x t, y t] ∈ Opens.interior twicePuncturedDisc)
    (hstar : ∀ t, 0 < (x t - a) * deriv y t - y t * deriv x t)
    (hray : ∀ t, (x t - a) * y t₀ = y t * (x t₀ - a) →
      0 < (x t - a) * (x t₀ - a) + y t * y t₀ → ∃ k : ℤ, t = t₀ + k)
    (hfar : ∀ t, (x t - a) ^ 2 + y t ^ 2 ≤ 9 ∨ (x t - a) ^ 2 + y t ^ 2 < 16 * y t ^ 2)
    (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc !₂[x t, y t]) h r) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand
          (fun t => toDisc !₂[a + 5 / 4 * cos (angle t), 5 / 4 * sin (angle t)])
            (fun _ => 0) (1 / 4) := by
  -- the curve in polar form about the centre of the hole
  have hN1 : ∀ t, 1 < (x t - a) ^ 2 + y t ^ 2 := fun t => by
    obtain ⟨-, h1, h2⟩ := sq_lt_of_mk_mem_interior_twicePuncturedDisc (hmem t)
    rcases ha with rfl | rfl <;> linarith
  have hN : ∀ t, 0 < (x t - a) ^ 2 + y t ^ 2 := fun t => by linarith [hN1 t]
  obtain ⟨φ, φ', hφs, hφd, hφpos, hφp, hpol⟩ := exists_angle_of_ray (X := fun t => x t - a)
    (Y := y) (t₀ := t₀) (hx.sub contDiff_const) hy (fun t => by simp only [hxp t]) hyp hN
    (fun t => by
      simp only [deriv_sub_const]
      exact hstar t) hray
  obtain ⟨ρ, hρs, hρp, hρ1, hρsq, hxρ, hyρ⟩ : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
      (∀ t, ρ (t + 1) = ρ t) ∧ (∀ t, 1 < ρ t) ∧ (∀ t, ρ t ^ 2 = (x t - a) ^ 2 + y t ^ 2) ∧
      (∀ t, x t = a + ρ t * cos (φ t)) ∧ ∀ t, y t = ρ t * sin (φ t) := by
    refine ⟨fun t => √((x t - a) ^ 2 + y t ^ 2), ?_, fun t => ?_, fun t => ?_, fun t => ?_,
      fun t => ?_, fun t => ?_⟩
    · exact (((hx.sub contDiff_const).pow 2).add (hy.pow 2)).sqrt fun t => (hN t).ne'
    · simp only [hxp t, hyp t]
    · rw [Real.lt_sqrt (by norm_num)]
      linarith [hN1 t]
    · exact Real.sq_sqrt (hN t).le
    · linarith [(hpol t).1]
    · exact (hpol t).2
  have hρ0 : ∀ t, 0 < ρ t := fun t => by linarith [hρ1 t]
  have hfar' : ∀ t, ρ t ≤ 3 ∨ 1 < 16 * sin (φ t) ^ 2 := by
    intro t
    rcases hfar t with hf | hf
    · left
      rw [← hρsq t] at hf
      nlinarith [hρ0 t]
    · right
      rw [← hρsq t, hyρ t] at hf
      by_contra hcon
      rw [not_lt] at hcon
      have := mul_le_mul_of_nonneg_left hcon (sq_nonneg (ρ t))
      linarith
  have e : (fun t => toDisc (!₂[x t, y t] : EuclideanSpace ℝ (Fin 2))) =
      fun t => toDisc !₂[a + ρ t * cos (φ t), ρ t * sin (φ t)] := funext fun t => by
    rw [← hxρ t, ← hyρ t]
  rw [e]
  refine (thread_verticalBand_eq_of_radial A hρs hφs hh hρp hφp hhp hφd hφpos hρ0
    (show (0 : ℝ) < 5 / 4 by norm_num) hr (fun u hu t => ?_) p).trans
    (thread_verticalKnot_circle_eq_of_angle A hφs hφp hφd hφpos (by norm_num) (fun θ => ?_) p)
  · refine radial_mem_interior_twicePuncturedDisc ha (cos_sq_add_sin_sq (φ t)) (hρ0 t) hu ?_
      (hfar' t)
    rw [← hxρ t, ← hyρ t]
    exact hmem t
  · rcases ha with rfl | rfl
    · exact circle_two_mem_interior_twicePuncturedDisc θ
    · exact circle_neg_two_mem_interior_twicePuncturedDisc θ

end Skein.TwicePuncturedDisc
