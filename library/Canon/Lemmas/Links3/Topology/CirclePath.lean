import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Closed paths as maps of the circle

A closed path `[0, 1] → X` is a map of the circle to `X`, run once around counterclockwise.
-/

namespace Published3

open Set
open scoped unitInterval Real

variable {X : Type*} [TopologicalSpace X]

/-- The closed path that runs once around the circle, followed by the map `f`. -/
noncomputable def circlePath (f : C(Circle, X)) : C(I, X) :=
  f.comp ⟨fun t : I => Circle.exp (2 * π * t), by fun_prop⟩

theorem circlePath_apply (f : C(Circle, X)) (t : I) : circlePath f t = f (Circle.exp (2 * π * t)) :=
  rfl

/-- Every closed path is a map of the circle. -/
theorem exists_circlePath_eq {γ : C(I, X)} (h : γ 0 = γ 1) : ∃ f, circlePath f = γ := by
  let g : ℝ → X := fun x => γ (projIcc 0 1 zero_le_one x)
  have hg : Continuous g := γ.continuous.comp continuous_projIcc
  have h01 : g 0 = g 1 := by simpa [g] using h
  refine ⟨⟨fun z => AddCircle.liftIco 1 0 g ((AddCircle.homeomorphCircle one_ne_zero).symm z),
    (AddCircle.liftIco_zero_continuous h01 hg.continuousOn).comp (Homeomorph.continuous _)⟩, ?_⟩
  ext t
  have h1 : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * π * t)) =
      ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  simp only [circlePath_apply, ContinuousMap.coe_mk, h1]
  rcases eq_or_lt_of_le t.2.2 with ht | ht
  · have h2 : ((t : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [ht, AddCircle.coe_period, AddCircle.coe_zero]
    rw [h2, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, one_pos⟩, h01, ← ht]
    simp [g]
  · rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1, ht⟩]
    simp [g]

/-- Every point of the circle is passed once. -/
theorem exists_exp_eq (z : Circle) : ∃ t : I, t < 1 ∧ Circle.exp (2 * π * t) = z := by
  obtain ⟨a, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).surjective z
  have h1 : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico 0 (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]
    trivial
  obtain ⟨x, hx, rfl⟩ := h1
  rw [zero_add] at hx
  refine ⟨⟨x, hx.1, hx.2.le⟩, hx.2, ?_⟩
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

end Published3
