import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Euclidean space as the open half-space
-/

noncomputable section

namespace Canon

open Set Topology WithLp Function

variable {n : ℕ} [NeZero n]

/-- The homeomorphism of `ℝⁿ` onto the open half-space, exponentiating the first coordinate. -/
def euclideanToHalfSpace :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) where
  toFun x := ⟨toLp 2 (update (ofLp x) 0 (Real.exp (x 0))), by simp [Real.exp_nonneg]⟩
  invFun y := toLp 2 (update (ofLp y.val) 0 (Real.log (y.val 0)))
  source := univ
  target := {y | 0 < y.val 0}
  map_source' x _ := by simp [Real.exp_pos]
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    refine PiLp.ext fun i ↦ ?_
    by_cases h : i = 0
    · subst h; simp
    · simp [h]
  right_inv' y hy := by
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    by_cases h : i = 0
    · subst h; simp [Real.exp_log hy]
    · simp [h]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    exact (PiLp.continuous_toLp 2 _).comp ((PiLp.continuous_ofLp 2 _).update 0
      (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0)))
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    refine continuousOn_pi.2 fun i ↦ ?_
    by_cases h : i = 0
    · subst h
      simp only [update_self]
      exact ContinuousOn.log (((PiLp.continuous_apply 2 _ 0).comp
        continuous_subtype_val).continuousOn) fun y hy ↦ ne_of_gt hy
    · simp only [update_of_ne h]
      exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).continuousOn

@[simp]
theorem euclideanToHalfSpace_source :
    (euclideanToHalfSpace (n := n)).source = univ :=
  rfl

@[simp]
theorem euclideanToHalfSpace_target :
    (euclideanToHalfSpace (n := n)).target = {y | 0 < y.val 0} :=
  rfl

end Canon
