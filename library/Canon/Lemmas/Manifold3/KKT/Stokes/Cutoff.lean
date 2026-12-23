/-
The cutoff near collisions inside clusters.
-/
import Canon.Lemmas.Jacobi.PointClusters.Tree
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The cutoff near collisions inside clusters

Points of space, the origin among them, are grouped into clusters.  The cutoff of scale `ε` is
zero when two points of one cluster are within `ε`, one when all such pairs are two apart in
units of `ε`, and its differential only sees pairs at distances between the two.

## Main definitions

* `Manifold3.KKT.pairVector`: the difference of two points.
* `Manifold3.KKT.cutoff`: the cutoff.

## Main results

* `Manifold3.KKT.lt_norm_of_cutoff_ne_zero`
* `Manifold3.KKT.abs_fderiv_cutoff_le`

This file contains lemmas and auxiliary definitions only.
-/

open Jacobi.PointClusters Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {ι : Type*} [DecidableEq ι] (cl : Option (Fin m) → ι)

/-- The position of a point, the origin included. -/
def position (a : Option (Fin m)) : (Fin m → E3) →L[ℝ] E3 :=
  a.elim 0 fun v => ContinuousLinearMap.proj v

theorem position_apply (a : Option (Fin m)) (x : Fin m → E3) : position a x = a.elim 0 x := by
  cases a <;> simp [position]

/-- The difference of the positions of two points. -/
def pairVector (c : Option (Fin m) × Option (Fin m)) : (Fin m → E3) →L[ℝ] E3 :=
  position c.1 - position c.2

theorem pairVector_apply (a b : Option (Fin m)) (x : Fin m → E3) :
    pairVector (a, b) x = a.elim 0 x - b.elim 0 x := by
  simp [pairVector, position_apply]

/-- The ordered pairs of different points of one cluster. -/
def clusterPairs : Finset (Option (Fin m) × Option (Fin m)) :=
  Finset.univ.filter fun c => c.1 ≠ c.2 ∧ cl c.1 = cl c.2

theorem mem_clusterPairs {a b : Option (Fin m)} :
    (a, b) ∈ clusterPairs cl ↔ a ≠ b ∧ cl a = cl b := by
  simp [clusterPairs]

/-- The factor of one pair: zero on the unit ball, one outside the ball of radius two. -/
def pairBump (d : E3) : ℝ := Real.smoothTransition ((‖d‖ ^ 2 - 1) / 3)

theorem contDiff_pairBump : ContDiff ℝ ∞ pairBump :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 3)

theorem pairBump_of_le {d : E3} (h : ‖d‖ ≤ 1) : pairBump d = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg d])

theorem pairBump_of_ge {d : E3} (h : 2 ≤ ‖d‖) : pairBump d = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith [norm_nonneg d])

theorem pairBump_nonneg (d : E3) : 0 ≤ pairBump d := Real.smoothTransition.nonneg _

theorem pairBump_le_one (d : E3) : pairBump d ≤ 1 := Real.smoothTransition.le_one _

theorem fderiv_pairBump_eq_zero {d : E3} (h : ‖d‖ < 1 ∨ 2 < ‖d‖) : fderiv ℝ pairBump d = 0 := by
  rcases h with h | h
  · rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact pairBump_of_le (le_of_lt hy)
  · rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ))]
    · simp
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact pairBump_of_ge (le_of_lt hy)

/-- The differential of the factor of a pair is bounded. -/
theorem exists_bound_fderiv_pairBump : ∃ C, 0 ≤ C ∧ ∀ d, ‖fderiv ℝ pairBump d‖ ≤ C := by
  have hsupp : HasCompactSupport (fderiv ℝ pairBump) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun d hd => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hd (fderiv_pairBump_eq_zero (Or.inr (not_le.1 h)))
  obtain ⟨C, hC⟩ := (contDiff_pairBump.continuous_fderiv (by simp)).bounded_above_of_compact_support
    hsupp
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The cutoff of scale `ε`. -/
def cutoff (ε : ℝ) (x : Fin m → E3) : ℝ :=
  ∏ c ∈ clusterPairs cl, pairBump (ε⁻¹ • pairVector c x)

theorem contDiff_cutoff (ε : ℝ) : ContDiff ℝ ∞ (cutoff cl ε) :=
  contDiff_prod fun c _ => contDiff_pairBump.comp ((pairVector c).contDiff.const_smul _)

theorem cutoff_nonneg (ε : ℝ) (x : Fin m → E3) : 0 ≤ cutoff cl ε x :=
  Finset.prod_nonneg fun _ _ => pairBump_nonneg _

theorem cutoff_le_one (ε : ℝ) (x : Fin m → E3) : cutoff cl ε x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => pairBump_nonneg _) fun _ _ => pairBump_le_one _

variable {cl}

theorem norm_inv_smul_pairVector {ε : ℝ} (hε : 0 < ε) (c : Option (Fin m) × Option (Fin m))
    (x : Fin m → E3) : ‖ε⁻¹ • pairVector c x‖ = ‖pairVector c x‖ / ε := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hε).le, inv_mul_eq_div]

/-- Where the cutoff is not zero the pairs are more than `ε` apart. -/
theorem lt_norm_of_cutoff_ne_zero {ε : ℝ} (hε : 0 < ε) {x : Fin m → E3} (h : cutoff cl ε x ≠ 0)
    {c : Option (Fin m) × Option (Fin m)} (hc : c ∈ clusterPairs cl) :
    ε < ‖pairVector c x‖ := by
  by_contra hle
  refine h (Finset.prod_eq_zero hc (pairBump_of_le ?_))
  rw [norm_inv_smul_pairVector hε, div_le_one hε]
  exact not_lt.1 hle

/-- Near a point with a pair closer than `ε` the cutoff is zero. -/
theorem cutoff_eventuallyEq_zero {ε : ℝ} (hε : 0 < ε) {x : Fin m → E3}
    {c : Option (Fin m) × Option (Fin m)} (hc : c ∈ clusterPairs cl)
    (h : ‖pairVector c x‖ < ε) : cutoff cl ε =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isOpen_lt (pairVector c).continuous.norm continuous_const).mem_nhds h] with y hy
  by_contra hne
  exact lt_asymm hy (lt_norm_of_cutoff_ne_zero hε hne hc)

/-- The cutoff is one when all pairs are two units apart. -/
theorem cutoff_eq_one {ε : ℝ} (hε : 0 < ε) {x : Fin m → E3}
    (h : ∀ c ∈ clusterPairs cl, 2 * ε ≤ ‖pairVector c x‖) : cutoff cl ε x = 1 :=
  Finset.prod_eq_one fun c hc => pairBump_of_ge (by
    rw [norm_inv_smul_pairVector hε, le_div_iff₀ hε]
    exact h c hc)

/-- As the scale tends to zero the cutoff tends to one at points distinct inside the clusters. -/
theorem tendsto_cutoff {x : Fin m → E3} (h : ∀ c ∈ clusterPairs cl, pairVector c x ≠ 0) :
    Tendsto (fun ε => cutoff cl ε x) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
  have hev : ∀ c ∈ clusterPairs cl, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε ≤ ‖pairVector c x‖ :=
    fun c hc => by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      exact (tendsto_id.const_mul (2 : ℝ)).eventually_le_const (by simpa using h c hc)
  filter_upwards [(clusterPairs cl).eventually_all.2 hev, self_mem_nhdsWithin] with ε hε hpos
  exact cutoff_eq_one hpos hε

/-- The differential of the cutoff along a vector only sees the pairs at distance between `ε` and
twice `ε`. -/
theorem abs_fderiv_cutoff_le : ∃ C, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ x v : Fin m → E3,
    |fderiv ℝ (cutoff cl ε) x v| ≤ ∑ c ∈ clusterPairs cl,
      if ε ≤ ‖pairVector c x‖ ∧ ‖pairVector c x‖ ≤ 2 * ε then C / ε * ‖pairVector c v‖ else 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_pairBump
  refine ⟨C, hC0, fun {ε} hε x v => ?_⟩
  have hd : HasFDerivAt (cutoff cl ε)
      (∑ c ∈ clusterPairs cl, (∏ c' ∈ (clusterPairs cl).erase c,
        pairBump (ε⁻¹ • pairVector c' x)) •
          (fderiv ℝ pairBump (ε⁻¹ • pairVector c x)).comp (ε⁻¹ • pairVector c)) x :=
    HasFDerivAt.finsetProd fun c _ =>
      ((contDiff_pairBump.differentiable (by simp)) _).hasFDerivAt.comp x
        ((ε⁻¹ • pairVector c).hasFDerivAt)
  rw [hd.fderiv, _root_.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ => pairBump_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (Finset.prod_le_one (fun _ _ => pairBump_nonneg _) fun _ _ => pairBump_le_one _)).trans ?_
  split_ifs with h
  · rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ pairBump _).le_opNorm_of_le le_rfl).trans ?_
    rw [_root_.smul_apply, norm_inv_smul_pairVector hε, div_mul_eq_mul_div,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hC _) (div_nonneg (norm_nonneg _) hε.le)
  · rw [fderiv_pairBump_eq_zero]
    · simp
    · rw [norm_inv_smul_pairVector hε, div_lt_one hε, lt_div_iff₀ hε]
      exact not_and_or.1 h |>.imp not_le.1 not_le.1

end Manifold3.KKT

end
