import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible

/-!
# Powers on the circle

The maps `z ↦ z ^ n` of the circle are pairwise non-homotopic.
-/

open scoped unitInterval
open Topology

namespace Circle

/-- A map `z ↦ z ^ n` homotopic to a constant has exponent zero. -/
theorem eq_zero_of_nullhomotopic_zpow' {n : ℤ} {f : C(Circle, Circle)} (hf : ∀ z, f z = z ^ n)
    (h : f.Nullhomotopic) : n = 0 := by
  obtain ⟨c, h⟩ := h
  obtain ⟨H⟩ := h.symm
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = c := ⟨_, Circle.exp_arg c⟩
  let G := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap (ContinuousMap.const Circle a)
    (fun z => by simp [ha])
  let g : C(Circle, ℝ) := ⟨fun z => G (1, z), by fun_prop⟩
  have hg : ∀ z, Circle.exp (g z) = z ^ n := fun z => by
    have e := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap
      (ContinuousMap.const Circle a) (fun z => by simp [ha])) (1, z)
    simpa [g, G, hf] using e
  obtain ⟨m, hm⟩ : ∃ m : ℤ, g 1 = 0 + m * (2 * Real.pi) :=
    Circle.exp_eq_exp.1 (by simp [hg])
  have key : (fun t : ℝ => g (Circle.exp t) - g 1) = fun t : ℝ => (n : ℝ) * t := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => ?_)
      0 (by simp)
    simp only [Function.comp_apply]
    rw [sub_eq_add_neg, Circle.exp_add, hg, hm, ← Circle.exp_zsmul]
    simp
  have h2 := congr_fun key (2 * Real.pi)
  simp at h2
  exact_mod_cast h2

/-- Homotopic power maps of the circle have equal exponents. -/
theorem eq_of_homotopic_zpow' {m n : ℤ} {f g : C(Circle, Circle)} (hf : ∀ z, f z = z ^ m)
    (hg : ∀ z, g z = z ^ n) (h : f.Homotopic g) : m = n := by
  obtain ⟨H⟩ := h
  have : (⟨fun z => f z * (g z)⁻¹, by fun_prop⟩ : C(Circle, Circle)).Homotopic
      (ContinuousMap.const Circle 1) := by
    refine ⟨⟨⟨fun p => H p * (g p.2)⁻¹, by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩ <;> simp
  have := eq_zero_of_nullhomotopic_zpow' (n := m - n) (fun z => by simp [hf, hg, zpow_sub])
    ⟨1, this⟩
  omega

end Circle
