/-
The cap outside the unit ball.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.InitialData
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The cylindrical end of the cap

Outside the unit ball the cap is a symmetric space: the inversion in the sphere through a point,
followed by the reflection in the line through it, is an isometry with differential `-1` there.
So the curvature is parallel, and in dimension three it has `R = 1` and `|Ric|² = 1/2`.

* `Riemannian.StandardCap.exists_symmetry`: the symmetry.
* `Riemannian.StandardCap.covIter_rmComp_capCoord_one`, `derivSq_capCoord_eq_zero`: `∇Rm = 0`.
* `Riemannian.StandardCap.cylinder_end`: the curvature of the end in dimension three.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter EuclideanGeometry

set_option maxSynthPendingDepth 3

namespace Riemannian.StandardCap

variable {n : ℕ}

/-- The geodesic symmetry of the cylinder at the point `y`. -/
theorem exists_symmetry {y : Coord.Space n} (hy : 1 < ‖y‖) :
    ∃ τ : Coord.Space n → Coord.Space n, τ y = y ∧ ContDiffAt ℝ 3 τ y ∧
      PullsBackNear capCoord capCoord τ y ∧ ∀ v, fderiv ℝ τ y v = -v := by
  set R := (ℝ ∙ y).reflection
  set τ := fun z : Coord.Space n => R (inversion 0 ‖y‖ z)
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy; linarith
  have hd : ∀ z : Coord.Space n, z ≠ 0 → ∀ v,
      fderiv ℝ τ z v = (‖y‖ / ‖z‖) ^ 2 • R ((ℝ ∙ z)ᗮ.reflection v) := fun z hz v => by
    have h : HasFDerivAt τ _ z :=
      R.toContinuousLinearEquiv.hasFDerivAt.comp z (hasFDerivAt_inversion (R := ‖y‖) hz)
    rw [h.fderiv]
    simp [dist_zero_right]
  refine ⟨τ, ?_, ?_, ?_, fun v => ?_⟩
  · simp [τ, R, inversion, hy0, Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_span_singleton_self y)]
  · exact R.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
      (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy0)
  · have hopen : ∀ᶠ z : Coord.Space n in 𝓝 y, 1 < ‖z‖ ∧ ‖z‖ < ‖y‖ ^ 2 :=
      (continuous_norm.continuousAt.eventually_const_lt hy).and
        (continuous_norm.continuousAt.eventually_lt_const (lt_self_pow₀ hy one_lt_two))
    filter_upwards [hopen] with z hz u v
    have hz0 : 0 < ‖z‖ := one_pos.trans hz.1
    have hτ : ‖τ z‖ = ‖y‖ ^ 2 / ‖z‖ := by
      simpa [τ, dist_zero_right] using dist_inversion_center (0 : Coord.Space n) z ‖y‖
    have hτ1 : 1 ≤ ‖τ z‖ := hτ ▸ ((one_le_div hz0).2 hz.2.le)
    rw [hd z (norm_pos_iff.1 hz0), hd z (norm_pos_iff.1 hz0), capCoord_of_one_le hτ1,
      capCoord_of_one_le hz.1.le, hτ, real_inner_smul_left, real_inner_smul_right,
      LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    have : 0 < ‖y‖ := one_pos.trans hy
    field_simp
  · rw [hd y hy0, div_self (norm_ne_zero_iff.2 hy0), one_pow, one_smul,
      Submodule.reflection_orthogonal_apply, map_neg, Submodule.reflection_reflection]

/-- On the cylindrical end the curvature is parallel. -/
theorem covIter_rmComp_capCoord_one {y : Coord.Space n} (hy : 1 < ‖y‖) (a : Fin (4 + 1) → Fin n) :
    Coord.covIter capCoord 1 (Coord.rmComp capCoord) a y = 0 := by
  obtain ⟨τ, hτy, hτ, hp, hd⟩ := exists_symmetry hy
  have hg := isMetricOn_capCoord (E := Coord.Space n)
  have h := ((Coord.compPullsBack_rmComp hg hg (mem_univ y) (mem_univ _) hτ hp).covIter hg hg
    (mem_univ y) (mem_univ _) (hτ.of_le (by norm_num)) hp (Coord.contDiffOn_rmComp hg) 1)
    |>.self_of_nhds a
  have hj : ∀ l i, Coord.jac τ l i y = -if l = i then 1 else 0 := fun l i => by
    simp [Coord.jac, hd, Coord.vec, PiLp.single_apply]
  rw [hτy, Finset.sum_eq_single a (fun b _ hb => ?_) (fun ha => absurd (Finset.mem_univ a) ha)] at h
  · simp [hj] at h
    linarith
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 hb
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hj, hs]), zero_mul]

/-- On the cylindrical end `|∇Rm|²` and `|∇²Rm|²` vanish. -/
theorem derivSq_capCoord_eq_zero {y : Coord.Space n} (hy : 1 < ‖y‖) :
    Coord.derivSq capCoord 1 y = 0 ∧ Coord.derivSq capCoord 2 y = 0 := by
  have h2 : ∀ a, Coord.covIter capCoord 2 (Coord.rmComp capCoord) a y = 0 := fun a => by
    have hnear : ∀ b : Fin (4 + 1) → Fin n,
        Coord.covIter capCoord 1 (Coord.rmComp capCoord) b =ᶠ[𝓝 y] fun _ => 0 := fun b => by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hy] with z hz
      exact covIter_rmComp_capCoord_one hz b
    rw [Coord.covIter_succ 1, Coord.cov, Coord.pd_congr (hnear _)]
    simp [Coord.pd, covIter_rmComp_capCoord_one hy]
  constructor
  · simp [Coord.derivSq, Coord.compSq, Coord.compInner, covIter_rmComp_capCoord_one hy]
  · simp [Coord.derivSq, Coord.compSq, Coord.compInner, h2]

/-- **The end of the cap in dimension three** is the cylinder with `R = 1` and `|Ric|² = 1/2`. -/
theorem cylinder_end (y : Coord.Space 3) (hy : 1 < ‖y‖) :
    Coord.derivSq capCoord 1 y = 0 ∧ Coord.derivSq capCoord 2 y = 0 ∧
      Coord.scal capCoord y = 1 ∧
      2 * Coord.tensorInner capCoord (Coord.ric capCoord) (Coord.ric capCoord) y = 1 := by
  have hs : 1 < ‖y‖ ^ 2 := one_lt_pow₀ hy two_ne_zero
  refine ⟨(derivSq_capCoord_eq_zero hy).1, (derivSq_capCoord_eq_zero hy).2,
    by rw [scal_capCoord_of_one_le hy.le]; norm_num, ?_⟩
  have hsum : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Coord.tensorInner, ginv_capCoord, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ric_capCoord, rate_of_one_le hs.le,
    deriv_rate_of_one_lt hs, exp_logFactor_of_one_le hs.le, Fin.sum_univ_three]
  have hs0 : ‖y‖ ≠ 0 := (one_pos.trans hy).ne'
  simp
  field_simp
  ring_nf
  rw [show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring, hsum]
  ring

end Riemannian.StandardCap
