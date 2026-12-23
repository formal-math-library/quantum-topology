import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Path

/-!
# A based loop as a curve parametrised by the circle
-/

noncomputable section

open scoped Real unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The closed curve traced by a loop, with `exp (2πit)` at the time `t`. -/
def circleCurve' (p : Path x x) : C(Circle, X) where
  toFun z := AddCircle.liftIco (1 : ℝ) 0 p.extend
    ((AddCircle.homeomorphCircle one_ne_zero).symm z)
  continuous_toFun :=
    (AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn).comp
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous

theorem circleCurve_exp' (p : Path x x) (t : I) :
    p.circleCurve' (Circle.exp (2 * π * t)) = p t := by
  have h : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (Circle.exp (2 * π * t)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  show AddCircle.liftIco (1 : ℝ) 0 p.extend _ = _
  rw [h]
  rcases t.2.2.lt_or_eq with ht | ht
  · rw [AddCircle.liftIco_coe_apply ⟨t.2.1, by simpa using ht⟩]
    exact p.extend_apply t.2
  · rw [ht, AddCircle.coe_period, ← QuotientAddGroup.mk_zero,
      AddCircle.liftIco_coe_apply ⟨le_rfl, by simp⟩, p.extend_zero,
      show t = 1 from Subtype.ext ht, p.target]

theorem circleCurve_one' (p : Path x x) : p.circleCurve' 1 = x := by
  simpa using p.circleCurve_exp' 0

end Path

end
