/-
The divided powers in the definition of the quantum semi-invariants matter.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.PlaneVacuum
import Canon.QuantumGroup.QuantumQuiver.Reduction

/-!
# Invariants of the small quantum group of the right degree that are no semi-invariants

For an arrow from a line to a plane, `θ = (2, -1)` and `ξ = (1, q²)`, the image under quantum
Frobenius of the square of the first coordinate has the degree of `θ` and is fixed by the small
quantum group, but `E^(ℓ)` takes it outside the moment ideal.

## Main results

* `ShortProofs.QuiverReductionTests.frobenius_square_not_semiInvariant`: the example.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReductionTests

variable {q : ℂˣ} {ℓ : ℕ}

/-- **The divided powers matter**: the image of `x₀²` has the degree of `θ = (2, -1)` and is
invariant under the small quantum group, but is no semi-invariant of weight `θ`. -/
theorem frobenius_square_not_semiInvariant (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    let hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow ![1, 2] q
    let a := frobeniusEmbedding oneArrow ![1, 2] hℓ hℓ1 hq
      (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (0 : Fin 2) ^ 2)
    a ∈ DetLocalizedQuantumQuiverAlgebra.degreePart oneArrow ![1, 2] q
        (fun v => (ℓ : ℤ) * (1 : ℕ) * (![2, -1] : Fin 2 → ℤ) v * (![1, 2] : Fin 2 → ℕ) v) ∧
      a ∈ QuantumGlModuleAlgebra.smallInvariantLifts (Q := oneArrow) q ![1, q ^ 2] ∧
      a ∉ QuantumGlModuleAlgebra.semiInvariants hρ hℓ hℓ1 hq ![1, q ^ 2] ![2, -1] 1 := by
  intro hρ a
  obtain ⟨⟨c, hc⟩, hu, hne⟩ := frobenius_square hℓ hℓ1 hq
  refine ⟨?_, fun v => ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩, fun h => ?_⟩
  · simp only [a]
    rw [hc]
    refine Submodule.smul_mem _ c (Submodule.subset_span
      ⟨List.replicate (ℓ * 2) (.inl ⟨.inl 0, ((0 : Fin 1), (0 : Fin 2))⟩), fun v => ?_, ?_⟩)
    · fin_cases v <;> simp [vertexDegree]
    · rw [List.map_replicate, List.prod_replicate]
      rfl
  · rw [(hu v).1 μ, sub_self]
    exact Submodule.zero_mem _
  · rw [((hu v).2 p).1]
    exact Submodule.zero_mem _
  · rw [((hu v).2 p).2]
    exact Submodule.zero_mem _
  · exact hne ((h.2 (1 : Fin 2)).2 ⟨0, Nat.one_pos⟩ ℓ (by omega)).1

end ShortProofs.QuiverReductionTests

end
