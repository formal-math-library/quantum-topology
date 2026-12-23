/-
Functions on the sphere that are polynomials in the affine coordinate.
-/
import Canon.Lemmas.FurtherTheory.SphereForms
import Canon.Lemmas.StatementNotions.EynardOrantin.Plane

/-!
# The functions `1 + s ^ n` and `s` on the sphere

For `n ≥ 2` the logarithm of `1 + s ^ n` is ramified of order `n` at `s = 0`, the zero of `s`.

## Main definitions

* `EynardOrantin.Parabola.x`, `EynardOrantin.Parabola.ℓ`: the functions.

## Main results

* `EynardOrantin.Parabola.chartCoeff_du`: the differential of `(log x) / 2`.
* `EynardOrantin.Parabola.pos_iff`: its zeros.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold OnePoint

namespace EynardOrantin.Parabola

open Canon.Models.RiemannSphereOnePoint FurtherTheory FurtherTheory.SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The function `1 + s ^ n`. -/
def x (n : ℕ) (p : OnePoint ℂ) : ℂ := p.elim 0 fun s => 1 + s ^ n

/-- The function `s`. -/
def ℓ (p : OnePoint ℂ) : ℂ := p.elim 0 id

/-- A function on the sphere is meromorphic if it is in the plane and after the inversion. -/
theorem meromorphicAt_of {f : OnePoint ℂ → ℂ} (h : ∀ a : ℂ, MeromorphicAt (fun s : ℂ => f s) a)
    (h' : MeromorphicAt (fun s : ℂ => f (s⁻¹ : ℂ)) 0) (p : OnePoint ℂ) :
    MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [extChartAt_infty]
    refine h'.congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact congrArg f (sphereInv_coe_of_ne hw).symm
  | coe a => exact h _

/-- The function `1 + s ^ n` is meromorphic. -/
theorem meromorphicAt_x (n : ℕ) (p : OnePoint ℂ) :
    MeromorphicAt (x n ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  refine meromorphicAt_of (fun a => ?_) ?_ p
  · show MeromorphicAt (fun s : ℂ => 1 + s ^ n) a
    fun_prop
  · show MeromorphicAt (fun s : ℂ => 1 + s⁻¹ ^ n) 0
    fun_prop

/-- The function `s` is meromorphic. -/
theorem meromorphicAt_ℓ (p : OnePoint ℂ) :
    MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  refine meromorphicAt_of (fun a => ?_) ?_ p
  · show MeromorphicAt (fun s : ℂ => s) a
    fun_prop
  · show MeromorphicAt (fun s : ℂ => s⁻¹) 0
    fun_prop

/-- At `s = 0` the function `1 + s` is regular and not zero. -/
theorem regular_x_one : AnalyticAt ℂ (x 1 ∘ (extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ)).symm)
    (extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ) (0 : ℂ)) ∧ x 1 (0 : ℂ) ≠ 0 := by
  refine ⟨?_, by simp [x]⟩
  show AnalyticAt ℂ (fun s : ℂ => 1 + s ^ 1) _
  fun_prop

/-- The derivative of `1 + s` is not zero there. -/
theorem deriv_x_one_ne_zero : deriv (x 1 ∘ (extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ)).symm)
    (extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ) (0 : ℂ)) ≠ 0 := by
  have h : x 1 ∘ (extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ)).symm = fun s : ℂ => 1 + s :=
    funext fun s => congrArg (1 + ·) (pow_one s)
  rw [h, ((hasDerivAt_id _).const_add 1).deriv]
  exact one_ne_zero

/-- A function that is injective in the plane is injective off infinity. -/
theorem injOn_of_injective {α : Type*} {f : OnePoint ℂ → α}
    (h : Function.Injective fun s : ℂ => f s) : InjOn f {∞}ᶜ := fun p hp q hq e => by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe s =>
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe t => exact congrArg _ (h e)

/-- The differential of `(log x) / 2` in the affine coordinate. -/
theorem chartCoeff_du (n : ℕ) (a : ℂ) : chartCoeff (fun p => dlog (x n) p / 2) (a : OnePoint ℂ) =
    fun z : ℂ => n * z ^ (n - 1) / (1 + z ^ n) / 2 := by
  funext z
  have h1 : deriv (fun s : ℂ => 1 + s ^ n) z = n * z ^ (n - 1) := by
    rw [deriv_const_add, deriv_pow_field]
  have h2 : dlog (x n) z =
    logDeriv (fun s : ℂ => 1 + s ^ n) (extChartAt 𝓘(ℂ) (z : OnePoint ℂ) z) := rfl
  rw [chartCoeff_coe, h2, extChartAt_coe, logDeriv_apply, h1]

/-- A function with a pole has no zero there. -/
theorem not_pos_of_tendsto {f h : ℂ → ℂ} {a c : ℂ} (hh : ContinuousAt h a) (hc : c ≠ 0)
    (H : Tendsto (fun z => h z * f z) (𝓝[≠] a) (𝓝 c)) : ¬ 0 < meromorphicOrderAt f a := fun h0 => by
  have h1 := (hh.tendsto.mono_left nhdsWithin_le_nhds).mul
    (tendsto_zero_of_meromorphicOrderAt_pos h0)
  rw [mul_zero] at h1
  exact hc (tendsto_nhds_unique H h1)

/-- The only zero of this differential is at `s = 0`, for `n ≥ 2`. -/
theorem pos_iff {n : ℕ} (hn : n ≠ 0) (p : OnePoint ℂ) :
    0 < meromorphicOrderAt (chartCoeff (fun p => dlog (x n) p / 2) p) (extChartAt 𝓘(ℂ) p p) ↔
      p = (0 : ℂ) ∧ 1 < n := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  induction p using OnePoint.rec with
  | infty =>
    refine iff_of_false ?_ (by simp)
    rw [extChartAt_infty]
    refine not_pos_of_tendsto continuousAt_id (c := -n / 2) (by simpa using hn') ?_
    have h1 : Tendsto (fun w : ℂ => -n / (w ^ n + 1) / 2) (𝓝[≠] 0) (𝓝 (-n / (0 ^ n + 1) / 2)) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact ContinuousAt.div_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hn])) _
    rw [zero_pow hn, zero_add, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    have h2 := chartCoeff_coe (fun p => dlog (x n) p / 2) 0 w⁻¹
    rw [chartCoeff_du] at h2
    rw [chartCoeff_infty _ hw, ← h2, id]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h3 : 1 + w⁻¹ ^ (k + 1) = (w ^ (k + 1) + 1) / w ^ (k + 1) := by
      rw [add_div, div_self (pow_ne_zero _ hw), inv_pow, one_div]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [h3, inv_pow]
    by_cases h4 : w ^ (k + 1) + 1 = 0
    · rw [h4]
      simp
    · have := pow_ne_zero k hw
      field_simp
      ring
  | coe a =>
    rw [chartCoeff_du, SphereForms.extChartAt_coe]
    by_cases h : 1 + a ^ n = 0
    · have ha : a ≠ 0 := fun e => by simp [e, hn] at h
      refine iff_of_false (not_pos_of_tendsto (h := fun z => 1 + z ^ n) (by fun_prop)
        (c := n * a ^ (n - 1) / 2) (by simp [hn', ha]) ?_) fun e => ha (OnePoint.coe_injective e.1)
      have h1 : Tendsto (fun z : ℂ => n * z ^ (n - 1) / 2) (𝓝[≠] a) (𝓝 (n * a ^ (n - 1) / 2)) :=
        (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      have h2 : HasDerivAt (fun z : ℂ => 1 + z ^ n) (n * a ^ (n - 1)) a :=
        (hasDerivAt_pow n a).const_add 1
      filter_upwards [h2.eventually_ne (c := 0) (by simp [hn', ha])] with z hz
      field_simp
    · have han : AnalyticAt ℂ (fun z : ℂ => n * z ^ (n - 1) / (1 + z ^ n) / 2) a :=
        (AnalyticAt.div (g := fun z : ℂ => 1 + z ^ n) (by fun_prop) (by fun_prop) h).div_const
      rw [meromorphicOrderAt_pos_iff han]
      have h1 : ((a : OnePoint ℂ) = (0 : ℂ)) ↔ a = 0 := OnePoint.coe_eq_coe
      rw [h1]
      simp only [div_eq_zero_iff, h, mul_eq_zero, hn', pow_eq_zero_iff', two_ne_zero, false_or,
        or_false]
      refine and_congr_right fun _ => ?_
      omega

/-- The local involution of `1 + s²`. -/
theorem isDeckInvolution :
    IsDeckInvolution (chartCoeff (fun p => dlog (x 2) p / 2) (0 : ℂ))
      (extChartAt 𝓘(ℂ) ((0 : ℂ) : OnePoint ℂ) (0 : ℂ)) Neg.neg := by
  rw [chartCoeff_du, extChartAt_coe]
  have h1 : AnalyticAt ℂ (fun z : ℂ => ((2 : ℕ) : ℂ) * z ^ (2 - 1) / (1 + z ^ 2) / 2) 0 :=
    (AnalyticAt.div (by fun_prop) (by fun_prop) (by simp)).div_const
  refine ⟨neg_zero, analyticAt_id.neg, by simp, Eventually.of_forall fun z => ?_, h1, by simp, ?_⟩
  · simp only [deriv_neg'', neg_sq]
    ring
  · have h2 : HasDerivAt (fun z : ℂ => ((2 : ℕ) : ℂ) * z ^ (2 - 1) / (1 + z ^ 2) / 2) 1 0 :=
      ((((hasDerivAt_pow 1 (0 : ℂ)).const_mul ((2 : ℕ) : ℂ)).div
        ((hasDerivAt_pow 2 (0 : ℂ)).const_add 1) (by simp)).div_const 2).congr_deriv (by simp)
    rw [h2.deriv]
    exact one_ne_zero

end EynardOrantin.Parabola

end
