/-
The finger at a nondegenerate cusp of a smooth family of plane curves.
-/
import Canon.Lemmas.Reidemeister.Smooth.LocalCusp
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve

/-!
# The finger at a cusp

Near a nondegenerate cusp of a smooth family of plane curves `c u`, and for the times `u` near
the time of the cusp, the arc of `c u` in a small window of the parameter is a finger pointing
against the acceleration `v₂` at the cusp: in the linear coordinates `ξ x = ⟪v₂, x⟫` and
`η x = planeDet v₂ x` of the plane its first coordinate is strictly convex, with one minimum, the
tip of the finger, so that the two sides of the finger are graphs over the first coordinate.  The
tip is run through in opposite directions before and after the time of the cusp, and on one side
of this time the finger has a kink: exactly one double point.

## Main results

* `Reidemeister.Smooth.exists_forall_tip_sign`: the direction in which the tip is run through.
* `Reidemeister.Smooth.exists_cusp_finger`: the finger at a cusp.
-/

open scoped Topology ContDiff
open Set Filter
open Diagram (planeDet)

namespace Reidemeister.Smooth

variable {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- A property which holds near a point of the plane of the time and the parameter holds on a
square about it. -/
theorem exists_forall_abs_lt_of_eventually {e t₀ : ℝ} {P : ℝ × ℝ → Prop}
    (hP : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ), P p) :
    ∃ r > 0, ∀ u t, |u - e| < r → |t - t₀| < r → P (u, t) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨r, hr, fun u t hu ht => h ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt hu ht

/-- The joint derivative of the velocity of a smooth family of curves, in terms of the time
derivative of the velocity and the acceleration. -/
theorem hasFDerivAt_deriv_family (hc : ContDiff ℝ ∞ (Function.uncurry c)) (e t₀ : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun p : ℝ × ℝ => deriv (c p.1) p.2) L (e, t₀) ∧
      ∀ a b : ℝ, L (a, b) =
        a • deriv (fun u => deriv (c u) t₀) e + b • iteratedDeriv 2 (c e) t₀ := by
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (c p.1) p.2 := contDiff_deriv_snd hc
  refine ⟨_, hasFDerivAt_moving (γ := fun u t => deriv (c u) t) hV (e, t₀), fun a b => ?_⟩
  rw [fderiv_moving_apply' (γ := fun u t => deriv (c u) t) hV, iteratedDeriv_succ,
    iteratedDeriv_one]
  rfl

/-- **The direction of the tip.**  Let the velocity of `c e` vanish at `t₀`, let `v₂` be the
acceleration of `c e` there and `w` the time derivative of the velocity, and let
`S = planeDet w v₂` be nonzero.  Then near `(e, t₀)`, at every point `(u, t)` with `u ≠ e` at
which the velocity of `c u` is orthogonal to `v₂`, the determinant of `v₂` and the velocity has
the sign of `-S * (u - e)`. -/
theorem exists_forall_tip_sign (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ}
    (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0) :
    ∃ r > 0, ∀ u t, |u - e| < r → |t - t₀| < r → u ≠ e →
      inner ℝ (iteratedDeriv 2 (c e) t₀) (deriv (c u) t) = 0 →
      planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) * (u - e) *
        planeDet (iteratedDeriv 2 (c e) t₀) (deriv (c u) t) < 0 := by
  obtain ⟨L, hL, hLab⟩ := hasFDerivAt_deriv_family hc e t₀
  set v₂ := iteratedDeriv 2 (c e) t₀ with hv₂
  set w := deriv (fun u => deriv (c u) t₀) e with hw
  set S := planeDet w v₂ with hS
  have hv₂0 : v₂ ≠ 0 := by
    intro h
    apply hnd
    rw [hS, h]
    simp [planeDet]
  set N : ℝ := inner ℝ v₂ v₂ with hN
  have hNpos : 0 < N := real_inner_self_pos.2 hv₂0
  set m : ℝ := inner ℝ v₂ w with hm
  -- the two scalar functions and their derivatives
  have hg : HasFDerivAt (fun p : ℝ × ℝ => inner ℝ v₂ (deriv (c p.1) p.2))
      ((innerSL ℝ v₂).comp L) (e, t₀) := (innerSL ℝ v₂).hasFDerivAt.comp _ hL
  have hf : HasFDerivAt (fun p : ℝ × ℝ => planeDetL v₂ (deriv (c p.1) p.2))
      ((planeDetL v₂).comp L) (e, t₀) := (planeDetL v₂).hasFDerivAt.comp _ hL
  have hgL : ∀ a b : ℝ, (innerSL ℝ v₂).comp L (a, b) = a * m + b * N := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, hLab, innerSL_apply_apply, inner_add_right,
      inner_smul_right, inner_smul_right]
  have hfL : ∀ a b : ℝ, (planeDetL v₂).comp L (a, b) = -(S * a) := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, hLab, map_add, map_smul, map_smul, planeDetL_apply,
      planeDetL_apply, hS]
    simp only [planeDet, smul_eq_mul]
    ring
  -- the constants
  set K : ℝ := 2 * (|m| + 1) / N with hK
  have hKpos : 0 < K := by positivity
  set κ : ℝ := min (min 1 (N / 2)) (|S| / (2 * (1 + K))) with hκ
  have hSabs : 0 < |S| := abs_pos.2 hnd
  have hκpos : 0 < κ := by
    rw [hκ]
    refine lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hκN : κ ≤ N / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκS : κ * (2 * (1 + K)) ≤ |S| := by
    have h1 : κ ≤ |S| / (2 * (1 + K)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have hev := (hg.isLittleO.def hκpos).and (hf.isLittleO.def hκpos)
  obtain ⟨r, hr, hball⟩ := exists_forall_abs_lt_of_eventually hev
  refine ⟨r, hr, fun u t hu ht hue hzero => ?_⟩
  obtain ⟨h1, h2⟩ := hball u t hu ht
  have hnorm : ‖((u - e, t - t₀) : ℝ × ℝ)‖ ≤ |u - e| + |t - t₀| := by
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hg0 : inner ℝ v₂ (deriv (c e) t₀) = 0 := by rw [h0, inner_zero_right]
  have hf0 : planeDetL v₂ (deriv (c e) t₀) = 0 := by rw [h0, map_zero]
  simp only [hg0, hf0, sub_zero, Prod.mk_sub_mk, hgL, hfL] at h1 h2
  rw [Real.norm_eq_abs] at h1 h2
  rw [hzero] at h1
  rw [planeDetL_apply] at h2
  have h1' : |(u - e) * m + (t - t₀) * N| ≤ κ * (|u - e| + |t - t₀|) := by
    have h3 : |0 - ((u - e) * m + (t - t₀) * N)| ≤ κ * (|u - e| + |t - t₀|) :=
      h1.trans (mul_le_mul_of_nonneg_left hnorm hκpos.le)
    rwa [zero_sub, abs_neg] at h3
  have h2' : |planeDet v₂ (deriv (c u) t) + S * (u - e)| ≤ κ * (|u - e| + |t - t₀|) := by
    have h3 : |planeDet v₂ (deriv (c u) t) - -(S * (u - e))| ≤ κ * (|u - e| + |t - t₀|) :=
      h2.trans (mul_le_mul_of_nonneg_left hnorm hκpos.le)
    rwa [sub_neg_eq_add] at h3
  -- the parameter is close to `t₀` compared with the time
  have hue' : 0 < |u - e| := abs_pos.2 (sub_ne_zero.2 hue)
  have ht' : |t - t₀| ≤ K * |u - e| := by
    have h3 : |t - t₀| * N ≤ |u - e| * |m| + κ * (|u - e| + |t - t₀|) := by
      have h4 : |(t - t₀) * N| ≤ |(u - e) * m + (t - t₀) * N| + |(u - e) * m| := by
        have := abs_sub ((u - e) * m + (t - t₀) * N) ((u - e) * m)
        simpa using this
      rw [abs_mul, abs_mul, abs_of_pos hNpos] at h4
      linarith
    have h5 : |t - t₀| * (N / 2) ≤ |u - e| * (|m| + 1) := by
      have h6 : κ * |t - t₀| ≤ N / 2 * |t - t₀| :=
        mul_le_mul_of_nonneg_right hκN (abs_nonneg _)
      have h7 : κ * |u - e| ≤ 1 * |u - e| := mul_le_mul_of_nonneg_right hκ1 (abs_nonneg _)
      nlinarith
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hNpos]
    nlinarith
  -- the sign
  have h8 : |planeDet v₂ (deriv (c u) t) + S * (u - e)| ≤ κ * (1 + K) * |u - e| := by
    refine h2'.trans ?_
    have : κ * (|u - e| + |t - t₀|) ≤ κ * (|u - e| + K * |u - e|) :=
      mul_le_mul_of_nonneg_left (by linarith) hκpos.le
    linarith
  have h9 : κ * (1 + K) * |u - e| ≤ |S| / 2 * |u - e| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith
  have h11 : S * (u - e) * (planeDet v₂ (deriv (c u) t) + S * (u - e)) ≤
      |S * (u - e)| * (|S| / 2 * |u - e|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h8.trans h9) (abs_nonneg _)
  have h12 : |S * (u - e)| * (|S| / 2 * |u - e|) = (S * (u - e)) ^ 2 / 2 := by
    rw [abs_mul, ← sq_abs (S * (u - e)), abs_mul]
    ring
  have h13 : 0 < (S * (u - e)) ^ 2 := by
    have : S * (u - e) ≠ 0 := mul_ne_zero hnd (sub_ne_zero.2 hue)
    positivity
  nlinarith

/-- **The finger at a cusp.**  Let `c u` be a jointly smooth family of plane curves such that the
velocity of `c e` vanishes at `t₀`; let `v₂` be the acceleration and `v₃` the third derivative of
`c e` at `t₀`, `w` the time derivative of the velocity there, and suppose that
`S = planeDet w v₂` and `B = planeDet v₂ v₃` are nonzero.  Read the plane in the linear
coordinates `ξ x = ⟪v₂, x⟫` and `η x = planeDet v₂ x`.  Then in every small window
`[t₀ - ρ, t₀ + ρ]` and for all times `u` close to `e` the arc `c u` of the window is a finger
pointing in the direction `-v₂`:

* it stays within `ε` of the point of the cusp;
* its first coordinate `ξ` is strictly convex, with negative slope at the left end of the window
  and positive slope at the right end, so it has one minimum, the tip of the finger, and the two
  sides of the finger are graphs over the first coordinate;
* for `u ≠ e` the velocity vanishes nowhere, and at the tip the second coordinate `η` moves with
  the sign of `-S * (u - e)`: the tip is run through in opposite directions before and after `e`;
* if `S * B * (u - e) ≤ 0` the arc is injective;
* if `0 < S * B * (u - e)` the arc has exactly one double point, at parameters `a < b`, and the
  determinant of the velocities at `a` and at `b` has the sign of `-B`: the finger has a kink. -/
theorem exists_cusp_finger (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ}
    (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∀ ε > 0, ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∃ δ > 0, ∀ u, |u - e| < δ →
      (∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), dist (c u t) (c e t₀) < ε) ∧
      (∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        0 < inner ℝ (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 2 (c u) t)) ∧
      inner ℝ (iteratedDeriv 2 (c e) t₀) (deriv (c u) (t₀ - ρ)) < 0 ∧
      0 < inner ℝ (iteratedDeriv 2 (c e) t₀) (deriv (c u) (t₀ + ρ)) ∧
      (∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), deriv (c u) t = 0 → u = e ∧ t = t₀) ∧
      (u ≠ e → ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        inner ℝ (iteratedDeriv 2 (c e) t₀) (deriv (c u) t) = 0 →
        planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) * (u - e) *
          planeDet (iteratedDeriv 2 (c e) t₀) (deriv (c u) t) < 0) ∧
      (planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u - e) ≤ 0 →
        InjOn (c u) (Icc (t₀ - ρ) (t₀ + ρ))) ∧
      (0 < planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u - e) →
        ∃ a b, t₀ - ρ < a ∧ a < b ∧ b < t₀ + ρ ∧ c u a = c u b ∧
          planeDet (deriv (c u) a) (deriv (c u) b) *
            planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) < 0 ∧
          ∀ x ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ y ∈ Icc (t₀ - ρ) (t₀ + ρ), x < y → c u x = c u y →
            x = a ∧ y = b) := by
  intro ε hε ρ₀ hρ₀
  set v₂ := iteratedDeriv 2 (c e) t₀ with hv₂
  have hv₂0 : v₂ ≠ 0 := by
    intro h
    apply hcusp
    rw [h]
    simp [planeDet]
  have hcc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 := hc
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (c p.1) p.2 := contDiff_deriv_snd hcc
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun t => deriv (c p.1) t) p.2 :=
    contDiff_deriv_snd (c := fun u t => deriv (c u) t) hV
  -- the window is near the cusp, and the first coordinate is convex
  have hdist : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ), dist (c p.1 p.2) (c e t₀) < ε := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => dist (c p.1 p.2) (c e t₀)) (e, t₀) :=
      (hcc.continuous.dist continuous_const).continuousAt
    refine h1.eventually (gt_mem_nhds ?_)
    simpa using hε
  have hconv : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ), 0 < inner ℝ v₂ (iteratedDeriv 2 (c p.1) p.2) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => inner ℝ v₂ (iteratedDeriv 2 (c p.1) p.2))
        (e, t₀) := by
      have h2 : (fun p : ℝ × ℝ => inner ℝ v₂ (iteratedDeriv 2 (c p.1) p.2)) =
          fun p : ℝ × ℝ => inner ℝ v₂ (deriv (fun t => deriv (c p.1) t) p.2) := by
        funext p
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      exact (continuous_const.inner hA.continuous).continuousAt
    refine h1.eventually (lt_mem_nhds ?_)
    exact real_inner_self_pos.2 hv₂0
  obtain ⟨r₁, hr₁, hbox₁⟩ := exists_forall_abs_lt_of_eventually (hdist.and hconv)
  obtain ⟨r₂, hr₂, hbox₂⟩ := exists_forall_tip_sign hc h0 hnd
  -- the window
  obtain ⟨ρ, hρ, hρ', δ₁, hδ₁, H1, H2, H3⟩ :=
    exists_local_cusp_signed hc h0 hnd hcusp (min ρ₀ (min r₁ r₂ / 2)) (by positivity)
  have hρρ₀ : ρ ≤ ρ₀ := hρ'.trans (min_le_left _ _)
  have hρr : ρ < min r₁ r₂ := by
    have h1 : ρ ≤ min r₁ r₂ / 2 := hρ'.trans (min_le_right _ _)
    have h2 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    linarith
  have hwin : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), |t - t₀| < min r₁ r₂ := by
    intro t ht
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- the slopes at the ends of the window at the time of the cusp
  have hder : ∀ u t, HasDerivAt (fun t => inner ℝ v₂ (deriv (c u) t))
      (inner ℝ v₂ (iteratedDeriv 2 (c u) t)) t := by
    intro u t
    have h1 : HasDerivAt (fun t => deriv (c u) t) (iteratedDeriv 2 (c u) t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h2 : ContDiff ℝ ∞ fun t => deriv (c u) t :=
        hV.comp (contDiff_const.prodMk contDiff_id)
      exact (h2.differentiable (by simp) t).hasDerivAt
    exact (innerSL ℝ v₂).hasFDerivAt.comp_hasDerivAt t h1
  have hmono : StrictMonoOn (fun t => inner ℝ v₂ (deriv (c e) t)) (Icc (t₀ - ρ) (t₀ + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hder e t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hder e t).deriv]
    rw [interior_Icc] at ht
    exact (hbox₁ e t (by simpa using hr₁)
      ((hwin t ⟨ht.1.le, ht.2.le⟩).trans_le (min_le_left _ _))).2
  have hz : inner ℝ v₂ (deriv (c e) t₀) = 0 := by rw [h0, inner_zero_right]
  have hleft : inner ℝ v₂ (deriv (c e) (t₀ - ρ)) < 0 := by
    have := hmono ⟨le_refl _, by linarith⟩ ⟨by linarith, by linarith⟩
      (show t₀ - ρ < t₀ by linarith)
    simpa [hz] using this
  have hright : 0 < inner ℝ v₂ (deriv (c e) (t₀ + ρ)) := by
    have := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_refl _⟩
      (show t₀ < t₀ + ρ by linarith)
    simpa [hz] using this
  have hcontu : ∀ t, Continuous fun u => inner ℝ v₂ (deriv (c u) t) := fun t =>
    continuous_const.inner (hV.continuous.comp (continuous_id.prodMk continuous_const))
  have hevl : ∀ᶠ u in 𝓝 e, inner ℝ v₂ (deriv (c u) (t₀ - ρ)) < 0 :=
    (hcontu (t₀ - ρ)).continuousAt.eventually (gt_mem_nhds hleft)
  have hevr : ∀ᶠ u in 𝓝 e, 0 < inner ℝ v₂ (deriv (c u) (t₀ + ρ)) :=
    (hcontu (t₀ + ρ)).continuousAt.eventually (lt_mem_nhds hright)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 (hevl.and hevr)
  refine ⟨ρ, hρ, hρρ₀, min (min δ₁ δ₂) (min r₁ r₂), lt_min (lt_min hδ₁ hδ₂) (lt_min hr₁ hr₂),
    fun u hu => ?_⟩
  have hu₁ : |u - e| < δ₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ : |u - e| < δ₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hur₁ : |u - e| < r₁ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hur₂ : |u - e| < r₂ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hends := hball (show dist u e < δ₂ by rwa [Real.dist_eq])
  refine ⟨fun t ht => (hbox₁ u t hur₁ ((hwin t ht).trans_le (min_le_left _ _))).1,
    fun t ht => (hbox₁ u t hur₁ ((hwin t ht).trans_le (min_le_left _ _))).2, hends.1, hends.2,
    fun t ht => H1 u t hu₁ ht, fun hue t ht hzero =>
      hbox₂ u t hur₂ ((hwin t ht).trans_le (min_le_right _ _)) hue hzero, H2 u hu₁, H3 u hu₁⟩

end Reidemeister.Smooth
