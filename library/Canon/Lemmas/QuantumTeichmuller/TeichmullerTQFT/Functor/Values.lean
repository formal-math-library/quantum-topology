/-
The Teichmüller TQFTs are the assignments with given values on admissible triangulations.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Gauge
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Moves
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Uniqueness
import Canon.QuantumTeichmuller.TeichmullerTQFT

/-!
# Values of the Teichmüller TQFT

## Main results

* `QuantumTeichmuller.isTeichmullerTQFT_iff_eq_leveledPartitionFunction`: an assignment is a
  Teichmüller TQFT if and only if its values on admissible triangulations are the `F_ℏ(X, ℓ)`.
-/

noncomputable section

open Complex
open scoped Real SchwartzMap ComplexConjugate

namespace QuantumTeichmuller

open OrderedTriangulation

/-- The phase of the level `ℓ`, for `b + b⁻¹ = Q`. -/
def levelPhase (Q ℓ : ℝ) : ℂ :=
  exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I)

variable {b : ℂ} {Q : ℝ}

theorem levelPhase_ne_zero (ℓ : ℝ) : levelPhase Q ℓ ≠ 0 :=
  exp_ne_zero _

theorem levelPhase_add (ℓ ℓ' : ℝ) : levelPhase Q (ℓ + ℓ') = levelPhase Q ℓ * levelPhase Q ℓ' := by
  rw [levelPhase, levelPhase, levelPhase, ← exp_add]
  congr 1
  push_cast
  ring

theorem levelPhase_neg (ℓ : ℝ) : levelPhase Q (-ℓ) = conj (levelPhase Q ℓ) := by
  rw [levelPhase, levelPhase, ← exp_conj, map_mul, conj_I, conj_ofReal]
  push_cast
  ring_nf

theorem leveledPartitionFunction_eq (hb : b + b⁻¹ = (Q : ℂ)) {X : OrderedTriangulation}
    (α : X.Shape) (ℓ : ℝ) (φ : (X.BoundaryFace → ℝ) → ℂ) :
    leveledPartitionFunction b α ℓ φ = levelPhase Q ℓ * α.partitionFunction b φ := by
  rw [leveledPartitionFunction, levelPhase, hb]
  congr 2
  push_cast
  ring

/-- **The Teichmüller TQFTs** are the assignments with the value `F_ℏ` on every admissible leveled
shaped triangulation. -/
theorem isTeichmullerTQFT_iff_eq_leveledPartitionFunction (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} :
    IsTeichmullerTQFT b G ↔ ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
      ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ := by
  simp only [leveledPartitionFunction_eq hb]
  refine ⟨fun hG => ?_, fun hG => ?_⟩
  · exact fun X α ℓ hX φ => eq_partitionFunction_of_axioms hQ hb (levelPhase Q)
      levelPhase_ne_zero levelPhase_add G
      (fun X α ℓ hc h0 φ => ((hG.1 X α ℓ hc h0).2 φ).trans (leveledPartitionFunction_eq hb α ℓ φ))
      (fun X Y α β ℓ B hX hY h => hG.2.2.1 X Y α β ℓ ℓ B hX hY (Or.inl ⟨rfl, h⟩))
      hG.2.2.2.1 hG.2.2.2.2.1 X α ℓ hX φ
  refine ⟨fun X α ℓ _ h0 => ?_, fun X α β ℓ ℓ' hX h => ?_,
    fun X Y α β ℓ ℓ' B hX hY hmove φ ψ hψ => ?_, fun X Y α β ℓ ℓ' hX hY φ ψ χ hχ => ?_,
    fun X Y α β ℓ e h hX hY φ ψ hψ => ?_, fun X α ℓ hX φ ψ hψ => ?_⟩
  · have hX := isAdmissible_of_partner_eq h0
    exact ⟨α.isConvergent_of_isNondegenerate hQ hb hX.isNondegenerate,
      fun φ => (hG X α ℓ hX φ).trans (leveledPartitionFunction_eq hb α ℓ φ).symm⟩
  · ext φ
    rw [hG X β ℓ' hX, hG X α ℓ hX]
    exact (Shape.damped_eq_of_isBasedGaugeEquivalent hQ hb h hX.isNondegenerate φ).symm
  · rw [hG Y β ℓ' hY, hG X α ℓ hX]
    rcases hmove with ⟨rfl, e, h⟩ | h
    · rw [Shape.partitionFunction_of_isIsomorphism h hY.isNondegenerate.1 ψ]
      simp only [hψ, Equiv.symm_apply_apply]
    · rw [levelPhase, levelPhase, Shape.damped_eq_of_isThreeTwoMove hQ hb h hX.isNondegenerate
        hY.isNondegenerate φ, ← funext hψ]
  · rw [hG _ _ _ (hX.disjointUnion hY), hG X α ℓ hX, hG Y β ℓ' hY,
      Shape.partitionFunction_disjointUnion_of_isNondegenerate hQ hb hX.isNondegenerate
        hY.isNondegenerate α β φ ψ χ hχ, levelPhase_add]
    ring
  · simp only [hG X α ℓ hX, hG Y β ℓ hY]
    exact (h.tendsto_partitionFunction_of_isNondegenerate hQ hb hX.isNondegenerate
      hY.isNondegenerate φ ψ hψ).const_mul _
  · rw [hG _ _ _ (isAdmissible_reverse_iff.2 hX), hG X α ℓ hX, map_mul, levelPhase_neg,
      Shape.partitionFunction_reverse_of_isNondegenerate hQ hb hX.isNondegenerate α φ ψ hψ]

end QuantumTeichmuller

end
