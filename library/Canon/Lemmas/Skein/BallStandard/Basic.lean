/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.LocalDegree

/-!
# Slides of Euclidean space

* `Skein.BallStandard.E3`: Euclidean 3-space.
* `Skein.BallStandard.gauge`: the gauge `x₀^(2m) + x₁^(2m) + x₂^(2m)` on `ℝ³`, a smooth function
  whose sublevel sets are rounded cubes.
* `Skein.BallStandard.profile`: a smooth nondecreasing profile, equal to `r` up to `a` and to `1`
  from `b` on.
* `Skein.BallStandard.factor`: the scaling factor of the shrinking family at time `s` and at the
  point `x`.
* `Skein.BallStandard.cube_subset_closedBall`: a cube of `ℝ³` lies in a ball.
* `Skein.BallStandard.isCompact_cube`: a closed cube of `ℝ³` is compact.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology NNReal

noncomputable section

namespace Skein

namespace BallStandard

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Gauge

/-- The gauge `x₀^(2m) + x₁^(2m) + x₂^(2m)` on `ℝ³`, a smooth function whose sublevel sets are
rounded cubes. -/
def gauge (m : ℕ) (x : E3) : ℝ :=
  ∑ k : Fin 3, x k ^ (2 * m)

theorem contDiff_gauge (m : ℕ) : ContDiff ℝ ∞ (gauge m) := by
  unfold gauge
  fun_prop

theorem gauge_nonneg (m : ℕ) (x : E3) : 0 ≤ gauge m x :=
  Finset.sum_nonneg fun k _ => (even_two_mul m).pow_nonneg (x k)

theorem gauge_smul (m : ℕ) (t : ℝ) (x : E3) : gauge m (t • x) = t ^ (2 * m) * gauge m x := by
  unfold gauge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_pow]

/-- Euler's identity for the gauge, a homogeneous function of degree `2m`. -/
theorem fderiv_gauge_self (m : ℕ) (x : E3) : fderiv ℝ (gauge m) x x = 2 * m * gauge m x := by
  have hd : DifferentiableAt ℝ (gauge m) ((1 : ℝ) • x) :=
    (contDiff_gauge m).differentiable (by simp) _
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (gauge m ∘ fun t : ℝ => t • x) (fderiv ℝ (gauge m) ((1 : ℝ) • x) x) 1 :=
    HasFDerivAt.comp_hasDerivAt (1 : ℝ) hd.hasFDerivAt h1
  have h3 : HasDerivAt (fun t : ℝ => t ^ (2 * m) * gauge m x)
      ((2 * m : ℕ) * (1 : ℝ) ^ (2 * m - 1) * gauge m x) 1 :=
    (hasDerivAt_pow (2 * m) (1 : ℝ)).mul_const _
  have h4 : (gauge m ∘ fun t : ℝ => t • x) = fun t : ℝ => t ^ (2 * m) * gauge m x :=
    funext fun t => gauge_smul m t x
  rw [h4] at h2
  have h5 := h2.unique h3
  rw [one_smul] at h5
  rw [h5]
  push_cast
  ring

/-! ### The radial shrinking family -/

/-- A smooth nondecreasing profile, equal to `r` up to `a` and to `1` from `b` on. -/
def profile (a b r τ : ℝ) : ℝ :=
  r + (1 - r) * Real.smoothTransition ((τ - a) / (b - a))

theorem contDiff_profile (a b r : ℝ) : ContDiff ℝ ∞ (profile a b r) := by
  unfold profile
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => (τ - a) / (b - a) := by fun_prop
  exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp h1))

theorem monotone_profile {a b r : ℝ} (hab : a < b) (hr : r ≤ 1) : Monotone (profile a b r) := by
  intro τ τ' h
  unfold profile
  have h1 : (τ - a) / (b - a) ≤ (τ' - a) / (b - a) :=
    div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sub_nonneg.2 hab.le)
  have h2 := Real.smoothTransition.monotone h1
  nlinarith

theorem profile_of_ge {a b r τ : ℝ} (hab : a < b) (h : b ≤ τ) : profile a b r τ = 1 := by
  unfold profile
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub h le_rfl))]
  ring

theorem le_profile {a b r : ℝ} (hr : r ≤ 1) (τ : ℝ) : r ≤ profile a b r τ := by
  unfold profile
  have := Real.smoothTransition.nonneg ((τ - a) / (b - a))
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hr) this)

theorem profile_le_one {a b r : ℝ} (hr : r ≤ 1) (τ : ℝ) : profile a b r τ ≤ 1 := by
  unfold profile
  have := Real.smoothTransition.le_one ((τ - a) / (b - a))
  exact le_sub_iff_add_le'.1 (mul_le_of_le_one_right (sub_nonneg.2 hr) this)

/-- The scaling factor of the shrinking family at time `s` and at the point `x`. -/
def factor (m : ℕ) (a b r s : ℝ) (x : E3) : ℝ :=
  1 - s * (1 - profile a b r (gauge m x))

variable {m : ℕ} {a b r : ℝ}

theorem le_factor (hr : r ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : E3) :
    r ≤ factor m a b r s x := by
  unfold factor
  have h1 := le_profile (a := a) (b := b) hr (gauge m x)
  have h2 := profile_le_one (a := a) (b := b) hr (gauge m x)
  nlinarith [hs.1, hs.2]

theorem factor_mono (hab : a < b) (hr : r ≤ 1) {s : ℝ} (hs : 0 ≤ s) {x y : E3}
    (h : gauge m x ≤ gauge m y) : factor m a b r s x ≤ factor m a b r s y := by
  unfold factor
  have := monotone_profile hab hr h
  nlinarith

/-- The radial shrinking family: at time `s` the point `x` is multiplied by a factor between
`1` and the value of the profile at the gauge of `x`. -/
def shrink (m : ℕ) (a b r : ℝ) (p : ℝ × E3) : E3 :=
  factor m a b r p.1 p.2 • p.2

theorem contDiff_shrink (m : ℕ) (a b r : ℝ) : ContDiff ℝ ∞ (shrink m a b r) := by
  unfold shrink factor
  have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => profile a b r (gauge m p.2) :=
    (contDiff_profile a b r).comp ((contDiff_gauge m).comp contDiff_snd)
  exact (contDiff_const.sub (contDiff_fst.mul (contDiff_const.sub h1))).smul contDiff_snd

theorem shrink_zero (x : E3) : shrink m a b r (0, x) = x := by
  simp [shrink, factor]

theorem shrink_of_le_gauge (hab : a < b) (s : ℝ) {x : E3} (h : b ≤ gauge m x) :
    shrink m a b r (s, x) = x := by
  simp [shrink, factor, profile_of_ge hab h]

theorem injective_shrink (hab : a < b) (hr0 : 0 < r) (hr : r ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Injective fun x : E3 => shrink m a b r (s, x) := by
  intro x y h
  have h' : factor m a b r s x • x = factor m a b r s y • y := h
  have hx : 0 < factor m a b r s x := hr0.trans_le (le_factor hr hs x)
  have hy : 0 < factor m a b r s y := hr0.trans_le (le_factor hr hs y)
  have hg : factor m a b r s x ^ (2 * m) * gauge m x =
      factor m a b r s y ^ (2 * m) * gauge m y := by
    rw [← gauge_smul, ← gauge_smul, h']
  have key : ∀ x y : E3, 0 < factor m a b r s x → 0 < factor m a b r s y →
      factor m a b r s x ^ (2 * m) * gauge m x = factor m a b r s y ^ (2 * m) * gauge m y →
      ¬ factor m a b r s x < factor m a b r s y := by
    intro x y hx hy hg hlt
    have h1 : gauge m x < gauge m y := by
      by_contra hcon
      rw [not_lt] at hcon
      exact absurd (factor_mono hab hr hs.1 hcon) (not_le.2 hlt)
    have h2 : factor m a b r s x ^ (2 * m) ≤ factor m a b r s y ^ (2 * m) :=
      pow_le_pow_left₀ hx.le hlt.le _
    have h3 : 0 < factor m a b r s y ^ (2 * m) := pow_pos hy _
    have h4 := gauge_nonneg m x
    nlinarith
  have heq : factor m a b r s x = factor m a b r s y :=
    le_antisymm (not_lt.1 (key y x hy hx hg.symm)) (not_lt.1 (key x y hx hy hg))
  rw [heq] at h'
  exact smul_right_injective E3 hy.ne' h'

theorem injective_fderiv_shrink (hab : a < b) (hr0 : 0 < r) (hr : r ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (x : E3) :
    Injective (fderiv ℝ (fun y : E3 => shrink m a b r (s, y)) x) := by
  have hP : HasFDerivAt (profile a b r ∘ gauge m)
      (deriv (profile a b r) (gauge m x) • fderiv ℝ (gauge m) x) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := profile a b r) x
      ((contDiff_profile a b r).differentiable (by simp) (gauge m x)).hasDerivAt
      ((contDiff_gauge m).differentiable (by simp) x).hasFDerivAt
  set ℓ : E3 →L[ℝ] ℝ := s • (deriv (profile a b r) (gauge m x) • fderiv ℝ (gauge m) x) with hℓ
  have hF : HasFDerivAt (fun y : E3 => factor m a b r s y) ℓ x := by
    have h1 := ((hP.const_sub 1).const_mul s).const_sub 1
    refine h1.congr_fderiv ?_
    rw [hℓ]
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  have hD : HasFDerivAt (fun y : E3 => shrink m a b r (s, y))
      (factor m a b r s x • ContinuousLinearMap.id ℝ E3 + ℓ.smulRight x) x :=
    hF.smul (hasFDerivAt_id x)
  rw [hD.fderiv]
  have hℓx : 0 ≤ ℓ x := by
    rw [hℓ]
    simp only [_root_.smul_apply, smul_eq_mul, fderiv_gauge_self]
    have h1 : 0 ≤ deriv (profile a b r) (gauge m x) := (monotone_profile hab hr).deriv_nonneg
    have h2 := gauge_nonneg m x
    have h3 := hs.1
    positivity
  have hx : 0 < factor m a b r s x := hr0.trans_le (le_factor hr hs x)
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hw' : factor m a b r s x • w + ℓ w • x = 0 := by simpa using hw
  have h1 : ℓ (factor m a b r s x • w + ℓ w • x) = 0 := by rw [hw', map_zero]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ℓ w = 0 := by
    have h3 : ℓ w * (factor m a b r s x + ℓ x) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h (by positivity)
  rw [h2, zero_smul, add_zero] at hw'
  exact (smul_eq_zero.1 hw').resolve_left hx.ne'

/-! ### Rounded cubes between a cube and a neighbourhood of it -/

/-- A cube of `ℝ³` lies in a ball. -/
theorem cube_subset_closedBall (ρ : ℝ) :
    {x : E3 | ∀ k, |x k| ≤ ρ} ⊆ closedBall (0 : E3) (Real.sqrt 3 * ρ) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h1 : ∑ k : Fin 3, ‖x k‖ ^ 2 ≤ 3 * ρ ^ 2 := by
    have h2 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ‖x k‖ ^ 2 ≤ ρ ^ 2 := fun k _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
    simpa using Finset.sum_le_sum h2
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hx 0)
  have h3 : Real.sqrt (∑ k : Fin 3, ‖x k‖ ^ 2) ≤ Real.sqrt (3 * ρ ^ 2) := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hρ] at h3
  exact h3

/-- A closed cube of `ℝ³` is compact. -/
theorem isCompact_cube (ρ : ℝ) : IsCompact {x : E3 | ∀ k, |x k| ≤ ρ} := by
  refine (isCompact_closedBall (0 : E3) _).of_isClosed_subset ?_ (cube_subset_closedBall ρ)
  have : {x : E3 | ∀ k, |x k| ≤ ρ} = ⋂ k : Fin 3, {x : E3 | |x k| ≤ ρ} := by
    ext x
    simp
  rw [this]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const

end Gauge

end BallStandard

end Skein
