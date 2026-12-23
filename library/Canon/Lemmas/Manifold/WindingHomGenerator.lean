/-
The winding number of the loop of the identity of the circle.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Manifold.Period
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The class of the identity of the circle on its generator

The generator of the first homology of the circle is the class of the loop `t ↦ exp (2 π i t)`,
so the class of the identity of the circle as a circle-valued map has the value one on it.

## Main results

* `AlgebraicTopology.IsWindingHom.apply_circleGenerator`: the value.
-/

open CategoryTheory Simplicial Opposite SingularHomology

noncomputable section

namespace AlgebraicTopology

/-- **The identity of the circle winds once along the generator.** -/
theorem IsWindingHom.apply_circleGenerator {α : integralH1 Circle →+ ℤ}
    (h : IsWindingHom (fun v : Circle => (v : ℂ)) α) : α integralH1.circleGenerator = 1 := by
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => s 1, (continuous_apply 1).comp continuous_subtype_val⟩
  let σ : C(stdSimplex ℝ (Fin 2), Circle) := ⟨fun s => Circle.exp (2 * Real.pi * θ s), by fun_prop⟩
  have hgen : integralH1.circleGenerator = cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ) := by
    refine ((integralH1.chainClass_circleSimplex (ContinuousMap.id Circle)).trans
      (by rw [integralH1.map_id]; rfl)).symm.trans ?_
    unfold Knot.IsZeroSurgeryOfLift.chainClass
    congr 1
    rw [LinearEquiv.symm_apply_eq, singularChainComplexB.ofSimplex_eq_singularSimplexChain,
      singularChainLinearEquivFinsupp_singularSimplexChain]
    congr 1
  have h1 := h.2.2 σ θ (by simp [σ, θ]) fun s => by
    show ((Circle.exp (2 * Real.pi * θ s) : Circle) : ℂ) = _
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  rw [← hgen] at h1
  have : (α integralH1.circleGenerator : ℝ) = 1 := h1.trans (by simp [θ])
  exact_mod_cast this
end AlgebraicTopology

end
