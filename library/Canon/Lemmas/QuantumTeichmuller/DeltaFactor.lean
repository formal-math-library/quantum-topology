import Canon.QuantumTeichmuller.PartitionFunction

/-!
# Integrals against the delta factor of a tetrahedron

The delta factor `δ(x₀ + x₂ - x₁)` is the image of Lebesgue measure of `ℝ³` under the embedding
onto the hyperplane `x₁ = x₀ + x₂`, so integrals against it are integrals over `ℝ³`.

## Main results

* `QuantumTeichmuller.integral_deltaFactor`, `QuantumTeichmuller.integrable_deltaFactor_iff`
* `QuantumTeichmuller.tetrahedralWeight_eq_integral`
-/

noncomputable section

open MeasureTheory

namespace QuantumTeichmuller

/-- The parametrisation of the hyperplane `x₁ = x₀ + x₂` is a closed embedding. -/
theorem isClosedEmbedding_deltaFactorMap :
    Topology.IsClosedEmbedding fun y : Fin 3 → ℝ => ![y 0, y 0 + y 1, y 1, y 2] := by
  let E : (Fin 3 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    { toFun := fun y => ![y 0, y 0 + y 1, y 1, y 2]
      map_add' := fun y z => by funext i; fin_cases i <;> simp; ring
      map_smul' := fun r y => by funext i; fin_cases i <;> simp; ring }
  refine LinearMap.isClosedEmbedding_of_injective (f := E) (LinearMap.ker_eq_bot.2 fun y z h => ?_)
  funext i
  fin_cases i
  · simpa [E] using congrFun h 0
  · simpa [E] using congrFun h 2
  · simpa [E] using congrFun h 3

/-- The integral against the delta factor, with `x₁` integrated out. -/
theorem integral_deltaFactor (f : (Fin 4 → ℝ) → ℂ) :
    ∫ x, f x ∂deltaFactor = ∫ y : Fin 3 → ℝ, f ![y 0, y 0 + y 1, y 1, y 2] :=
  isClosedEmbedding_deltaFactorMap.measurableEmbedding.integral_map f

/-- Integrability against the delta factor. -/
theorem integrable_deltaFactor_iff (f : (Fin 4 → ℝ) → ℂ) :
    Integrable f deltaFactor ↔
      Integrable fun y : Fin 3 → ℝ => f ![y 0, y 0 + y 1, y 1, y 2] :=
  isClosedEmbedding_deltaFactorMap.measurableEmbedding.integrable_map_iff

/-- The weight as an integral over `x₀`, `x₂`, `x₃`. -/
theorem tetrahedralWeight_eq_integral (b : ℂ) (ε : ℤˣ) (α₁ α₃ : ℝ) (φ : (Fin 4 → ℝ) → ℂ) :
    tetrahedralWeight b ε α₁ α₃ φ = ∫ y : Fin 3 → ℝ,
      tetrahedralFactor b ε α₁ α₃ ![y 0, y 0 + y 1, y 1, y 2] * φ ![y 0, y 0 + y 1, y 1, y 2] :=
  integral_deltaFactor _

end QuantumTeichmuller

end
