/-
Maps into the circle that miss a point are null-homotopic.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible

/-!
# Maps into the circle that miss a point

A continuous map `γ : X → Circle` that misses a point `a` of the circle lifts through the
covering `Circle.exp`: the argument of `-γ x / a` is a continuous real function `θ` with
`γ x = a * exp (θ x - π)`.  Since the real line is contractible, `γ` is null-homotopic.

* `Circle.exists_continuous_lift_of_forall_ne`: the lift.
* `Circle.nullhomotopic_of_forall_ne`: the map is null-homotopic.
-/

open Topology

namespace Circle

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map into the circle that misses the point `a` has a continuous logarithm: a
continuous real function `θ` with `γ x = a * exp (i θ x)`. -/
theorem exists_continuous_lift_of_forall_ne (γ : C(X, Circle)) (a : Circle)
    (h : ∀ x, γ x ≠ a) :
    ∃ θ : C(X, ℝ), ∀ x, γ x = a * Circle.exp (θ x) := by
  -- `w x = -γ x / a` misses `-1`, so its argument is continuous
  let w : X → Circle := fun x => Circle.exp Real.pi * a⁻¹ * γ x
  have hw : Continuous w := by fun_prop
  have hwne : ∀ x, (w x : ℂ) ∈ Complex.slitPlane := by
    intro x
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => h x ?_, (w x).coe_ne_zero⟩
    have h1 : Circle.exp (Complex.arg (w x : ℂ)) = w x := Circle.exp_arg (w x)
    rw [harg] at h1
    have h2 : Circle.exp Real.pi * 1 = Circle.exp Real.pi * (a⁻¹ * γ x) := by
      rw [mul_one, ← mul_assoc]
      exact h1
    have h3 : 1 = a⁻¹ * γ x := mul_left_cancel h2
    calc γ x = a * (a⁻¹ * γ x) := by rw [mul_inv_cancel_left]
      _ = a := by rw [← h3, mul_one]
  have hθ : Continuous fun x => Complex.arg (w x : ℂ) - Real.pi := by
    refine Continuous.sub ?_ continuous_const
    rw [continuous_iff_continuousAt]
    intro x
    exact ContinuousAt.comp (f := fun x => (w x : ℂ)) (Complex.continuousAt_arg (hwne x))
      (continuous_subtype_val.comp hw).continuousAt
  refine ⟨⟨fun x => Complex.arg (w x : ℂ) - Real.pi, hθ⟩, fun x => ?_⟩
  change γ x = a * Circle.exp (Complex.arg (w x : ℂ) - Real.pi)
  have h1 : Circle.exp (Complex.arg (w x : ℂ)) = w x := Circle.exp_arg (w x)
  rw [sub_eq_add_neg, Circle.exp_add, h1, Circle.exp_neg]
  change γ x = a * (Circle.exp Real.pi * a⁻¹ * γ x * (Circle.exp Real.pi)⁻¹)
  rw [mul_comm (Circle.exp Real.pi * a⁻¹ * γ x), ← mul_assoc (Circle.exp Real.pi)⁻¹,
    ← mul_assoc (Circle.exp Real.pi)⁻¹, inv_mul_cancel, one_mul, mul_inv_cancel_left]

/-- A continuous map into the circle that misses a point is null-homotopic. -/
theorem nullhomotopic_of_forall_ne (γ : C(X, Circle)) (a : Circle) (h : ∀ x, γ x ≠ a) :
    γ.Nullhomotopic := by
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_forall_ne γ a h
  let e : C(ℝ, Circle) := ⟨fun s => a * Circle.exp s, by fun_prop⟩
  have h1 : (ContinuousMap.id ℝ).Nullhomotopic := id_nullhomotopic ℝ
  have h2 : ((ContinuousMap.id ℝ).comp θ).Nullhomotopic := h1.comp_left θ
  have h3 := h2.comp_right e
  have e' : e.comp ((ContinuousMap.id ℝ).comp θ) = γ := by
    ext x
    exact congrArg Subtype.val (hθ x).symm
  rwa [e'] at h3

end Circle
