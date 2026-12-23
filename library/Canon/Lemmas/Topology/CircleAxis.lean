/-
Circle-valued maps on a ball without an axis.
-/
import Canon.Lemmas.Topology.CircleMapExtension

/-!
# Angles about an axis

## Main results

* `Circle.exists_eq_dir_mul_exp`: a map to the circle on a ball without an axis that turns once
  about the axis is the angle about the axis, up to a factor with a continuous logarithm.
-/

open Set Metric Filter Function Topology
open Jordan (dir)

noncomputable section

namespace Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Angles about an axis.**  A map to the circle on a ball without an axis that turns once about
the axis is the angle about the axis, up to a factor with a continuous logarithm. -/
theorem exists_eq_dir_mul_exp (ζ : E →L[ℝ] ℂ) (σ : ℂ →L[ℝ] E) (hζ : ∀ w, ζ (σ w) = w)
    (hσ : ∀ w, ‖σ w‖ ≤ ‖w‖) {g : E → Circle} {R r : ℝ} (hr : r ∈ Ioo 0 R)
    (hg : ContinuousOn g {y ∈ ball 0 R | ζ y ≠ 0}) (h1 : winding (fun w => g (σ w)) 0 r = 1) :
    ∃ f : E → ℝ, ContinuousOn f {y ∈ ball 0 R | ζ y ≠ 0} ∧
      ∀ y ∈ ball 0 R, ζ y ≠ 0 → g y = dir (ζ y) * exp (f y) := by
  classical
  let U : Set E := {y ∈ ball 0 R | ζ y ≠ 0}
  have hcirc (z : Circle) : σ ((r : ℂ) * z) ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    refine (hσ _).trans_lt ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hdir : ContinuousOn (fun y => dir (ζ y)) U :=
    Jordan.continuousOn_dir.comp ζ.continuous.continuousOn fun y hy => hy.2
  have hloop : ContinuousOn (fun w => g (σ w)) (sphere 0 r) := by
    refine hg.comp σ.continuous.continuousOn fun w hw => ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      exact (hσ w).trans_lt ((mem_sphere_zero_iff_norm.1 hw).trans_lt hr.2)
    · rw [hζ]
      exact ne_of_mem_sphere hw hr.1.ne'
  -- on the circle about the axis the quotient has a logarithm
  obtain ⟨φ, hφ⟩ := exists_eq_exp_comp_of_degree_eq_zero
    ((degree_zpow_mul_zpow ⟨_, continuous_loop hr.1.le hloop⟩ (.id _) 1 (-1)).trans
      ((congrArg₂ (fun a b => 1 * a + -1 * b) ((winding_eq_degree hr.1.le hloop).symm.trans h1)
        degree_id).trans (by norm_num)))
  have hmem (p : unitInterval × U) : (p.1 : ℝ) • (p.2 : E) +
      (1 - p.1 : ℝ) • σ ((r : ℂ) * dir (ζ p.2)) ∈ U := by
    refine ⟨(convex_ball (0 : E) R) p.2.2.1 (hcirc _) p.1.2.1 (sub_nonneg.2 p.1.2.2) (by ring), ?_⟩
    have h2 : 0 < (p.1 : ℝ) * ‖ζ p.2‖ + (1 - p.1) * r := by
      have h3 := norm_pos_iff.2 p.2.2.2
      rcases eq_or_lt_of_le p.1.2.2 with h4 | h4
      · rw [h4]
        simpa using h3
      · have := mul_pos (sub_pos.2 h4) hr.1
        have := mul_nonneg p.1.2.1 h3.le
        linarith
    have h3 : ζ ((p.1 : ℝ) • (p.2 : E) + (1 - p.1 : ℝ) • σ ((r : ℂ) * dir (ζ p.2))) =
        (((p.1 : ℝ) * ‖ζ p.2‖ + (1 - p.1) * r : ℝ) : ℂ) * dir (ζ p.2) := by
      rw [map_add, map_smul, map_smul, hζ, Complex.real_smul, Complex.real_smul]
      push_cast
      linear_combination (-(p.1 : ℝ) : ℂ) * Jordan.norm_mul_dir p.2.2.2
    rw [h3]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (Circle.coe_ne_zero _)
  have hdir' : Continuous fun y : U => dir (ζ y) := hdir.domRestrict
  let H : C(unitInterval × U, Circle) :=
    ⟨fun p => g ((p.1 : ℝ) • (p.2 : E) + (1 - p.1 : ℝ) • σ ((r : ℂ) * dir (ζ p.2))) *
        (dir (ζ p.2))⁻¹, by
      refine (hg.comp_continuous ?_ hmem).mul (hdir'.comp continuous_snd).inv
      have := hdir'.comp (continuous_snd (X := unitInterval))
      have h2 : Continuous fun p : unitInterval × U => ((dir (ζ p.2) : Circle) : ℂ) :=
        continuous_subtype_val.comp this
      fun_prop⟩
  have hH (y : U) : H (0, y) = exp ((φ.comp ⟨_, hdir'⟩) y) := by
    refine Eq.trans ?_ (hφ (dir (ζ y)))
    simp [H]
  let L := isCoveringMap_exp.liftHomotopy H (φ.comp ⟨_, hdir'⟩) hH
  have hL := isCoveringMap_exp.liftHomotopy_lifts H (φ.comp ⟨_, hdir'⟩) hH
  refine ⟨fun y => if h : y ∈ U then L (1, ⟨y, h⟩) else 0, ?_, fun y hy hy0 => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (L.continuous.comp (by fun_prop : Continuous fun y : U => ((1 : unitInterval), y))).congr
      fun y => ?_
    simp [y.2]
  · have h2 : exp (L (1, ⟨y, hy, hy0⟩)) = H (1, ⟨y, hy, hy0⟩) := congrFun hL _
    beta_reduce
    rw [dif_pos (show y ∈ U from ⟨hy, hy0⟩), h2]
    simp [H]

end Circle
