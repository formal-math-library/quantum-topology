/-
Continuous endomorphisms of the circle.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Continuous endomorphisms of the circle are powers

A continuous multiplicative map of the circle lifts to an additive, hence linear, map of the line,
and periods force the slope to be an integer.

## Main results

* `Circle.exists_forall_eq_zpow`: the map is a power.
* `Circle.zpow_left_injective`: different powers are different maps.
-/

open Function

noncomputable section

namespace Circle

/-- **A continuous multiplicative map of the circle is a power.** -/
theorem exists_forall_eq_zpow {f : Circle → Circle} (hf : Continuous f)
    (h : ∀ x y, f (x * y) = f x * f y) : ∃ k : ℤ, ∀ z, f z = z ^ k := by
  have h1 : f 1 = 1 := mul_left_cancel (a := f 1) (by rw [← h, one_mul, mul_one])
  let g : C(ℝ, Circle) := ⟨fun t => f (Circle.exp t), hf.comp Circle.exp.continuous⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g
    (a₀ := (0 : ℝ)) (e₀ := (0 : ℝ)) (by simp [g, h1])
  have hF' : ∀ t, Circle.exp (F t) = f (Circle.exp t) := congrFun hF
  have hadd : ∀ s t, F (s + t) = F s + F t := fun s => congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (F.continuous.comp (continuous_const.add continuous_id))
      (continuous_const.add F.continuous)
      (funext fun t => by simp [Circle.exp_add, hF', h]) (0 : ℝ) (by simp [hF0]))
  have hlin : ∀ t, F t = t * F 1 := fun t => by
    have := map_real_smul (AddMonoidHom.mk' F hadd) F.continuous t 1
    simpa using this
  obtain ⟨k, hk⟩ : ∃ k : ℤ, F (2 * Real.pi) = k * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (show Circle.exp (F (2 * Real.pi)) = 1 by
      rw [hF', Circle.exp_two_pi, h1])
    exact ⟨k, hk⟩
  have hF1 : F 1 = k := by
    rw [hlin, mul_comm (k : ℝ)] at hk
    exact mul_left_cancel₀ Real.two_pi_pos.ne' hk
  refine ⟨k, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [← hF', hlin, hF1, mul_comm, Circle.exp_intCast_mul]

/-- **Different powers are different maps.** -/
theorem zpow_left_injective : Injective fun (k : ℤ) (z : Circle) => z ^ k := fun a b hab => by
  have h : (fun t : ℝ => (a : ℝ) * t) = fun t : ℝ => (b : ℝ) * t :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => by
        show Circle.exp ((a : ℝ) * t) = Circle.exp ((b : ℝ) * t)
        rw [Circle.exp_intCast_mul, Circle.exp_intCast_mul]
        exact congrFun hab _)
      (0 : ℝ) (by simp)
  simpa using congrFun h 1

end Circle

end
