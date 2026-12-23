/-
The lowering operators in the definition of the quantum semi-invariants matter.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.PlaneVacuumLower
import Canon.QuantumGroup.QuantumQuiver.Reduction

/-!
# Invariants of the raising operators that are no semi-invariants

For an arrow from a line to a plane, `θ = (2, -1)` and `ξ = (1, q²)`, the image under quantum
Frobenius of the square of the second coordinate has the degree of `θ`, is fixed by the small
quantum group and killed by all `E^(n)`, but `F^(ℓ)` takes it outside the moment ideal.

## Main results

* `ShortProofs.QuiverReductionTests.frobenius_square_lower_not_semiInvariant`: the example.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReductionTests

variable {q : ℂˣ} {ℓ : ℕ}

/-- **Invariance under the raising operators alone is weaker**: the image of `x₁²` has the degree
of `θ = (2, -1)`, is invariant under the small quantum group and killed by every `E^(n)` with
`n ≠ 0`, but is no semi-invariant of weight `θ`. -/
theorem frobenius_square_lower_not_semiInvariant (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    let hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow ![1, 2] q
    let a := frobeniusEmbedding oneArrow ![1, 2] hℓ hℓ1 hq
      (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (1 : Fin 2) ^ 2)
    a ∈ DetLocalizedQuantumQuiverAlgebra.degreePart oneArrow ![1, 2] q
        (fun v => (ℓ : ℤ) * (1 : ℕ) * (![2, -1] : Fin 2 → ℤ) v * (![1, 2] : Fin 2 → ℕ) v) ∧
      a ∈ QuantumGlModuleAlgebra.smallInvariantLifts (Q := oneArrow) q ![1, q ^ 2] ∧
      (∀ v p n, n ≠ 0 → ((DetLocalizedQuantumQuiverAlgebra.action oneArrow ![1, 2] q).atVertex
          v).act (RestrictedUq.E (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum ℂ q p n) a = 0) ∧
      a ∉ QuantumGlModuleAlgebra.semiInvariants hρ hℓ hℓ1 hq ![1, q ^ 2] ![2, -1] 1 := by
  intro hρ a
  obtain ⟨⟨c, hc⟩, hu, hne⟩ := frobenius_square_lower hℓ hℓ1 hq
  refine ⟨?_, fun v => ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩, fun v p n hn => ((hu v).2 p).1 n hn,
    fun h => ?_⟩
  · simp only [a]
    rw [hc]
    refine Submodule.smul_mem _ c (Submodule.subset_span
      ⟨List.replicate (ℓ * 2) (.inl ⟨.inl 0, ((0 : Fin 1), (1 : Fin 2))⟩), fun v => ?_, ?_⟩)
    · fin_cases v <;> simp [vertexDegree]
    · rw [List.map_replicate, List.prod_replicate]
      rfl
  · rw [(hu v).1 μ, sub_self]
    exact Submodule.zero_mem _
  · rw [((hu v).2 p).1 1 one_ne_zero]
    exact Submodule.zero_mem _
  · rw [((hu v).2 p).2]
    exact Submodule.zero_mem _
  · exact hne ((h.2 (1 : Fin 2)).2 ⟨0, Nat.one_pos⟩ ℓ (by omega)).2

end ShortProofs.QuiverReductionTests

end
