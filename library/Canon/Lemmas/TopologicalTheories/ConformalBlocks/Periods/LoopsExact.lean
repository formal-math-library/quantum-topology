/-
Exact one-forms: their periods and their products with closed forms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsClassForm

/-!
# Exact forms

The periods of the differential of a function are its increments, so they are a coboundary: an
exact form has no periods on classes.

## Main results

* `FarTopology.ConformalBlocks.IsPrimitiveOn.periodMap_eq_zero`: no periods.
-/

open AlgebraicTopology BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} {θ η : CovectorField S.carrier} {F : S.carrier → ℂ}

/-- An exact form is closed. -/
theorem IsPrimitiveOn.isClosedField (h : IsPrimitiveOn θ univ F) : IsClosedField θ :=
  fun x => ⟨univ, F, mem_univ x, h⟩

/-- The period cochain of the differential of a function is its coboundary. -/
theorem IsPrimitiveOn.periodCocycle_mem_coboundaries (h : IsPrimitiveOn θ univ F) :
    (h.isClosedField.periodCocycle : singularCochain S.carrier ℂ 1) ∈
      singularCoboundariesB ℤ S.carrier ℂ 1 := by
  refine mem_singularCoboundaries_succ_iff.2
    ⟨fun σ => F (SingularSimplex.toMap σ (stdSimplex.vertex 0)), funext fun σ => ?_⟩
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two]
  simp only [SingularSimplex.toMap_δ_vertex]
  change _ = (h.isClosedField.periods.toFun (SingularSimplex.vertexPath σ 0 1)).toAdd
  rw [h.isClosedField.toAdd_periods_eq_sub h _ fun _ => mem_univ _]
  simp [Fin.succAbove]
  ring

/-- **An exact form has no periods.** -/
theorem IsPrimitiveOn.periodMap_eq_zero (h : IsPrimitiveOn θ univ F)
    (a : singularCohomologyB ℤ S.carrier ℤ 1) : h.isClosedField.periodMap a = 0 := by
  obtain ⟨z, hz, ha⟩ := exists_isPoincareDual_cycleClass a
  rw [h.isClosedField.periodMap_apply hz ha]
  exact linearCombination_eq_zero_of_mem_coboundaries h.periodCocycle_mem_coboundaries hz

end FarTopology.ConformalBlocks

end
