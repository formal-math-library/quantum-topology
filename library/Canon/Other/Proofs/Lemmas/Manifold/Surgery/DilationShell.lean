import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationGluing

/-!
# One period of the shell in the product of circle and sphere

The shell between the radii `2` and `2 exp (2π)`, the inner sphere included, meets every class of
the dilation once. Its south ray is the new core of zero surgery and the north pole of its inner
sphere is the image of the point at infinity.

## Main results

* `Canon.CircleSurgery.eq_of_shellProj_eq`
* `Canon.CircleSurgery.shellProj_notMem_middle`
* `Canon.CircleSurgery.exists_shellProj_south`
* `Canon.CircleSurgery.flatExterior_northPole`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric Real Function Canon.SphereThree

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Points of one period with one class are equal. -/
theorem eq_of_shellProj_eq {v w : EuclideanSpace ℝ (Fin 3)} (hv : 2 ≤ ‖v‖)
    (hv' : ‖v‖ < 2 * exp (2 * π)) (hw : 2 ≤ ‖w‖) (hw' : ‖w‖ < 2 * exp (2 * π))
    (h : shellProj v = shellProj w) : v = w := by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨k, rfl⟩ := (shellProj_eq_iff hv0 (norm_pos_iff.1 (by linarith))).1 h
  rw [norm_smul, norm_of_nonneg (exp_pos _).le] at hw hw'
  have h1 : exp ((k : ℝ) * (2 * π)) < exp (2 * π) := by
    by_contra hk
    nlinarith [mul_le_mul (not_lt.1 hk) hv zero_le_two (exp_pos _).le]
  have h2 : exp (-(2 * π)) < exp ((k : ℝ) * (2 * π)) := by
    by_contra hk
    have := mul_lt_mul' (not_lt.1 hk) hv' (norm_nonneg v) (exp_pos _)
    rw [mul_left_comm (exp (-(2 * π))), ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
    linarith
  have hlo : (-1 : ℝ) < k := by nlinarith [exp_lt_exp.1 h2, two_pi_pos]
  have hhi : (k : ℝ) < 1 := by nlinarith [exp_lt_exp.1 h1, two_pi_pos]
  obtain rfl : k = 0 := by
    norm_cast at hlo hhi
    omega
  simp

/-- The points of radius at most `3` are not in the middle part of the period. -/
theorem shellProj_notMem_middle {v : EuclideanSpace ℝ (Fin 3)} (hv : 2 ≤ ‖v‖) (hv' : ‖v‖ ≤ 3) :
    shellProj v ∉ shellProj '' {w | 3 < ‖w‖ ∧ ‖w‖ < 2 * exp (2 * π)} := by
  rintro ⟨w, ⟨hw, hw'⟩, e⟩
  have h3 : 3 < 2 * exp (2 * π) := hw.trans hw'
  rw [eq_of_shellProj_eq (by linarith) hw' hv (by linarith) e] at hw
  linarith

/-- A point of the south ray is a point of the new core of zero surgery. -/
theorem exists_shellProj_south {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (h : ‖v‖ + v 2 = 0) : ∃ t : ℝ, shellProj v = stereoProd 1 (t, 0) := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
  have h2 : v 2 = -‖v‖ := by linarith
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  set c := exp (π / 2) / 2 * ‖v‖
  have hc : 0 < c := by positivity
  refine ⟨log c / (2 * π), Eq.trans ?_ (rfl : dilationProj (polarPoint 1 _) = _)⟩
  show CircleProdSphere.quotientMap (shellEquiv v) = _
  refine congrArg CircleProdSphere.quotientMap ?_
  show shellEquiv v = polarVec 1 (log c / (2 * π), 0)
  rw [shellEquiv_apply, polarVec,
    show 2 * π * (log c / (2 * π)) = log c by field_simp, exp_log hc]
  ext i
  fin_cases i <;> simp [Link.zReflection, sphereVec, h0, h1, h2, c]

/-- The point at infinity is the north pole of the inner sphere of the period. -/
theorem flatExterior_northPole :
    flatExterior SphereThree.northPole =
      shellProj (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) := by
  have hz : SphereThree.northPole.zCoord = ((1 : ℝ) • (0 : ℂ)) := by
    simp [SphereThree.northPole, SphereThree.zCoord, SphereThree.mk', Complex.ext_iff]
  have hw : SphereThree.northPole.wCoord = ((1 : ℝ) : ℂ) * Circle.exp (2 * π * (1 / 4)) := by
    rw [Circle.coe_exp, show ((2 * π * (1 / 4) : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
    simp [SphereThree.northPole, SphereThree.wCoord, SphereThree.mk', Complex.ext_iff]
  rw [flatExterior_of_coords one_pos hz hw]
  simp only [inv_one, one_smul]
  refine (stereoProd_eq (-1) ((1 : ℝ) / 4, (0 : ℂ))).symm.trans ?_
  refine congrArg CircleProdSphere.quotientMap ?_
  show polarVec (-1) (1 / 4, 0) = shellEquiv (!₂[0, 0, 2] : E3)
  rw [shellEquiv_apply, polarVec, show 2 * π * (1 / 4) = π / 2 by ring]
  ext i
  fin_cases i <;> simp [Link.zReflection, sphereVec]

end Canon.CircleSurgery

end
