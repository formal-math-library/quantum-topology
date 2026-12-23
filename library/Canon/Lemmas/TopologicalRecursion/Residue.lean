/-
Residues as limits of circle integrals.
-/
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions

/-!
# Residues

The residue of `g z / (z - a)` is `g a`, the residue of a higher pole alone is `0`, and residues
add when the functions are integrable on small circles.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Real Metric
open scoped Topology

/-- Small circles about `a` carry the integral `2πi v` of `f`, which is integrable there. -/
def HasCircleResidue (f : ℂ → ℂ) (a v : ℂ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, CircleIntegrable f a r ∧ circleIntegral f a r = 2 * π * Complex.I * v

/-- A residue is the only one. -/
theorem HasResidue.unique {f : ℂ → ℂ} {a v w : ℂ} (h : HasResidue f a v) (h' : HasResidue f a w) :
    v = w :=
  tendsto_nhds_unique h h'

/-- An integral that is eventually `2πi v` on small circles gives the residue `v`. -/
theorem HasCircleResidue.hasResidue {f : ℂ → ℂ} {a v : ℂ} (h : HasCircleResidue f a v) :
    HasResidue f a v := by
  refine (tendsto_congr' ?_).2 (tendsto_const_nhds (x := v))
  filter_upwards [h] with r hr
  rw [hr.2, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- Only the values near `a`, away from `a`, matter. -/
theorem HasCircleResidue.congr {f g : ℂ → ℂ} {a v : ℂ} (h : HasCircleResidue f a v)
    (he : ∀ᶠ z in 𝓝[≠] a, g z = f z) : HasCircleResidue g a v := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 he
  filter_upwards [h, Ioo_mem_nhdsGT hε] with r hr hrr
  have hs : Set.EqOn g f (sphere a r) := fun z hz => by
    refine hb ⟨?_, ?_⟩
    · rw [mem_ball, mem_sphere.1 hz]
      exact hrr.2
    · intro hza
      rw [hza, mem_sphere, dist_self] at hz
      exact hrr.1.ne hz
  refine ⟨?_, (circleIntegral.integral_congr hrr.1.le hs).trans hr.2⟩
  have h1 : (fun θ => g (circleMap a r θ)) = fun θ => f (circleMap a r θ) :=
    funext fun θ => hs (circleMap_mem_sphere a hrr.1.le θ)
  unfold CircleIntegrable
  rw [h1]
  exact hr.1

/-- Residues of two functions add. -/
theorem HasCircleResidue.add {f g : ℂ → ℂ} {a v w : ℂ} (h : HasCircleResidue f a v)
    (h' : HasCircleResidue g a w) : HasCircleResidue (fun z => f z + g z) a (v + w) := by
  filter_upwards [h, h'] with r hr hr'
  exact ⟨hr.1.add hr'.1, by rw [circleIntegral.integral_add hr.1 hr'.1, hr.2, hr'.2, mul_add]⟩

/-- A constant factor passes to the residue. -/
theorem HasCircleResidue.const_mul {f : ℂ → ℂ} {a v : ℂ} (c : ℂ) (h : HasCircleResidue f a v) :
    HasCircleResidue (fun z => c * f z) a (c * v) := by
  filter_upwards [h] with r hr
  exact ⟨hr.1.const_smul (a := c), by rw [circleIntegral.integral_const_mul, hr.2]; ring⟩

/-- An analytic function has residue `0`. -/
theorem hasCircleResidue_analytic {f : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ f a) :
    HasCircleResidue f a 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h.eventually_analyticAt
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hd : DifferentiableOn ℂ f (closedBall a r) := fun z hz =>
    (hb (lt_of_le_of_lt (mem_closedBall.1 hz) hr.2)).differentiableAt.differentiableWithinAt
  refine ⟨ContinuousOn.circleIntegrable hr.1.le
    (hd.continuousOn.mono sphere_subset_closedBall), ?_⟩
  rw [mul_zero]
  exact DiffContOnCl.circleIntegral_eq_zero hr.1.le (hd.diffContOnCl_ball subset_rfl)

/-- A pure pole has residue `1` when it is simple and `0` otherwise. -/
theorem hasCircleResidue_pow_inv (a : ℂ) (k : ℕ) :
    HasCircleResidue (fun z => ((z - a) ^ k)⁻¹) a (if k = 1 then 1 else 0) := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
  refine ⟨ContinuousOn.circleIntegrable hr.le (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_), ?_⟩
  · refine pow_ne_zero _ (sub_ne_zero.2 fun hza => ?_)
    rw [hza, mem_sphere, dist_self] at hz
    exact hr.ne hz
  · rcases eq_or_ne k 1 with rfl | hk
    · simpa using circleIntegral.integral_sub_center_inv a hr.ne'
    · rw [if_neg hk, mul_zero]
      simpa [zpow_neg] using circleIntegral.integral_sub_zpow_of_ne (n := -(k : ℤ))
        (by omega) a a r

/-- The residue of `g z / (z - a)` is `g a` for `g` analytic at `a`. -/
theorem hasCircleResidue_simplePole {f g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a)
    (he : ∀ᶠ z in 𝓝[≠] a, f z = g z / (z - a)) : HasCircleResidue f a (g a) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hg.eventually_analyticAt
  have key : HasCircleResidue (fun z => g z / (z - a)) a (g a) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hd : DifferentiableOn ℂ g (closedBall a r) := fun z hz =>
      (hb (lt_of_le_of_lt (mem_closedBall.1 hz) hr.2)).differentiableAt.differentiableWithinAt
    have hc : ContinuousOn (fun z => g z / (z - a)) (sphere a r) := by
      refine (hd.continuousOn.mono sphere_subset_closedBall).div (by fun_prop) fun z hz => ?_
      rw [sub_ne_zero]
      intro hza
      rw [hza, mem_sphere, dist_self] at hz
      exact hr.1.ne hz
    refine ⟨hc.circleIntegrable hr.1.le, ?_⟩
    have := (hd.diffContOnCl_ball subset_rfl).circleIntegral_sub_inv_smul (mem_ball_self hr.1)
    simpa [div_eq_inv_mul] using this
  exact key.congr he

end TopologicalRecursion
