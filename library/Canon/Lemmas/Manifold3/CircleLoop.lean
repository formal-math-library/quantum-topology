/-
Based loops that wind once around a circle are essential.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Based loops winding once around a circle are not null-homotopic

Let `ρ : X → Circle` be a continuous map.  A loop of `X` whose image under `ρ` is the standard
loop `t ↦ exp (2 π t)` of the circle is not homotopic, relative to its end points, to a constant
loop.  The proof lifts paths along the covering map `Circle.exp : ℝ → Circle`.

This detects compressible surfaces in the form that speaks of fundamental groups: the meridian
of a torus that bounds a disc in a solid torus is such a loop.  The free form of the statement,
for maps of the circle, is `Circle.not_nullhomotopic_of_comp_eq_id` in
`Canon.Lemmas.Surface.Circle`.

## Main statements

* `Path.not_homotopic_refl_of_circle_exp`: the based form, for paths.
-/

open Topology unitInterval

/-- A loop `p` of `X` at `x` is not homotopic, relative to its end points, to the constant loop
as soon as some continuous map `ρ : X → Circle` carries it to the standard loop
`t ↦ exp (2 π t)` of the circle. -/
theorem Path.not_homotopic_refl_of_circle_exp {X : Type*} [TopologicalSpace X] {x : X}
    (p : Path x x) (ρ : C(X, Circle)) (h : ∀ t : I, ρ (p t) = Circle.exp (2 * Real.pi * t)) :
    ¬ p.Homotopic (Path.refl x) := by
  intro hp
  have cov := Circle.isCoveringMap_exp
  have hmap : (p.map ρ.continuous).Homotopic ((Path.refl x).map ρ.continuous) := hp.map _
  have hrel : ContinuousMap.HomotopicRel (p.map ρ.continuous).toContinuousMap
      ((Path.refl x).map ρ.continuous).toContinuousMap {0, 1} := hmap
  have hx : ρ x = Circle.exp 0 := by
    have := h 0
    simpa using this
  have h₀ : (p.map ρ.continuous).toContinuousMap 0 = Circle.exp 0 := by
    simpa using hx
  have h₁ : ((Path.refl x).map ρ.continuous).toContinuousMap 0 = Circle.exp 0 := by
    simpa using hx
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 h₀ h₁
  let Γ₀ : C(I, ℝ) := ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
  have e₀ : Γ₀ = cov.liftPath (p.map ρ.continuous).toContinuousMap 0 h₀ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨funext fun t => ?_, by simp [Γ₀]⟩
    simp [Γ₀, h t]
  have e₁ : ContinuousMap.const I (0 : ℝ) =
      cov.liftPath ((Path.refl x).map ρ.continuous).toContinuousMap 0 h₁ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨funext fun t => ?_, by simp⟩
    simp [hx]
  rw [← e₀, ← e₁] at key
  have h2 : 2 * Real.pi * ((1 : I) : ℝ) = 0 := key
  have h3 : ((1 : I) : ℝ) = 1 := rfl
  rw [h3, mul_one] at h2
  have hpi := Real.pi_pos
  exact hpi.not_ge ((le_mul_of_one_le_left hpi.le one_le_two).trans_eq h2)
