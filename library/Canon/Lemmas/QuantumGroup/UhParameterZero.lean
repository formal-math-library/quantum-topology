/-
The ribbon element of `U_h(𝔤)` at the parameter zero.
-/
import Canon.QuantumGroup.UhCartan
import Canon.QuantumGroup.UhHopf
import Canon.Hadic.Core
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixOpExplicit
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.Completion

/-!
# The quantum group `U_h(𝔤)` at the parameter zero

At the parameter `t = 0` the quantum group `U_h(𝔤)` at `q = e^{t h}` is not deformed: `q = 1`,
the universal R-matrix `R = D Θ⁻¹` is `1` (`QuantumGroup.UhB.rMatrixOp_zero`), the elements
`K_γ = e^{t h H_γ}` are `1`, and so is the ribbon element `∑ S(α) K_γ β`.

## Main results

* `QuantumGroup.UhB.rootK_zero_parameter`: `K_γ = 1`.
* `QuantumGroup.UhB.ribbonElement_rMatrixOp_zero`: the ribbon element is `1`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  {R : Type*} [CommSemiring R] [Algebra R k]

/-- At the parameter `0` the elements `K_γ = e^{t h H_γ}` are `1`. -/
theorem rootK_zero_parameter (γ : I →₀ R) : ((rootK k C 0 γ : (UhB k C 0)ˣ) : UhB k C 0) = 1 := by
  rw [rootK]
  simp [cartanArg, exp_subst_zero]

/-- At the parameter `0` the ribbon element `∑ S(α) K_γ β` of the universal R-matrix
`R = ∑ α ⊗ β` is `1`. -/
theorem ribbonElement_rMatrixOp_zero [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (w : List I) (γ : I →₀ R) :
    Hadic.ribbonFormula k (antipode k C 0) (rMatrixOp k C 0 hC w)
      ((rootK k C 0 γ : (UhB k C 0)ˣ) : UhB k C 0) = 1 := by
  rw [rMatrixOp_zero, rootK_zero_parameter, ← Hadic.tmul_one_one, Hadic.ribbonFormula,
    Hadic.completionLinearLift_lift_tmul]
  simp [antipode_one]

end UhB

end QuantumGroup
