/-
Invariance of the partition functions of admissible triangulations up to phases.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Vanishing
import Canon.Lemmas.StatementNotions.PartitionDistribution.Gauge
import Canon.Lemmas.StatementNotions.PartitionDistribution.ThreeTwoMove
import Canon.QuantumTeichmuller.TeichmullerTQFT.Proofs

/-!
# Invariance of the partition functions of admissible triangulations

## Main results

* `StatementNotions.partitionFunction_pachner_gauge`: the partition function of an admissible shaped
  triangulation is a tempered distribution, and gauge transformations and shaped 2-3 moves change it
  by phases
-/

noncomputable section

open Complex QuantumTeichmuller
open scoped Real SchwartzMap

namespace StatementNotions

/-- **Shaped 2-3 and gauge invariance of the partition function.**  Let `0 < ℏ` and `0 < re b`
with `(b + b⁻¹) ^ (-2) = ℏ`.  The partition function of an admissible shaped triangulation is a
tempered distribution in the variables of the boundary faces.  A leveled gauge transformation or
shaped 2-3 move between admissible triangulations, from level `ℓ` to level `ℓ'`, multiplies it by
`exp (iπ(ℓ - ℓ') / (4ℏ))`.

`QuantumTeichmuller.partitionFunction_pachner_gauge` is the same theorem for the values of the
partition function.

Route: the source's theorem of convergence is `exists_isPartitionDistribution`: in the directions
without decay the integrand only oscillates, nondegenerately as `X` is admissible
(`IsAdmissibleTriangulation.eq_zero`), and its integral is that over a slice.  Gauge invariance is
`IsPartitionDistribution.smul_eq_smul`, by an imaginary translation of the face variables, and the
charged pentagon relation is `IsPartitionDistribution.mul_apply_eq_mul_apply`, by the integral
five-term identity of the quantum dilogarithm at each of the ten edges.  Both use that the limit does
not depend on the damping (`IsPartitionDistribution.tendsto`). -/
theorem partitionFunction_pachner_gauge (ħ : ℝ) (_ : 0 < ħ) (b : ℂ) (hb : 0 < b.re)
    (hbħ : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) :
    (∀ (X : OrderedTriangulation) (α : X.Shape), IsAdmissibleTriangulation X →
      ∃! Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, IsPartitionDistribution b α Z) ∧
    (∀ (X : OrderedTriangulation) (α β : X.Shape) (ℓ ℓ' : ℝ)
      (Z W : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ),
      IsAdmissibleTriangulation X → α.IsBasedGaugeEquivalent β ℓ ℓ' →
      IsPartitionDistribution b α Z → IsPartitionDistribution b β W →
      W = exp ((π * (ℓ - ℓ') / (4 * ħ) : ℝ) * I) • Z) ∧
    ∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape)
      (B : X.BoundaryFace ≃ Y.BoundaryFace) (ℓ ℓ' : ℝ) (Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ)
      (W : 𝓢(Y.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ),
      IsAdmissibleTriangulation X → IsAdmissibleTriangulation Y →
      β.IsThreeTwoMove α ℓ' ℓ B.symm →
      IsPartitionDistribution b α Z → IsPartitionDistribution b β W →
      ∀ (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)),
        (∀ x, ψ x = φ fun s => x (B.symm s)) →
          W φ = exp ((π * (ℓ - ℓ') / (4 * ħ) : ℝ) * I) * Z ψ := by
  obtain ⟨Q, hQ, hbQ⟩ := exists_pos_eq_add_inv hb hbħ
  have hk : ∀ s t : ℝ, exp (((π * Q ^ 2 / 4 * (t - s) : ℝ) : ℂ) * I) =
      (exp (((π * Q ^ 2 / 4 * s : ℝ) : ℂ) * I))⁻¹ * exp (((π * Q ^ 2 / 4 * t : ℝ) : ℂ) * I) :=
    fun s t => by
      rw [← exp_neg, ← exp_add]
      congr 1
      push_cast
      ring
  have hphase : ∀ ℓ ℓ' : ℝ, π * (ℓ - ℓ') / (4 * ħ) = π * Q ^ 2 / 4 * (ℓ - ℓ') := fun ℓ ℓ' => by
    have h : (Q ^ 2)⁻¹ = ħ := by
      rw [hbQ] at hbħ
      exact_mod_cast hbħ
    rw [← h]
    field_simp
  refine ⟨fun X α hX => ?_, fun X α β ℓ ℓ' Z W hX h hZ hW => ?_,
    fun X Y α β B ℓ ℓ' Z W hX hY h hZ hW φ ψ hψ => ?_⟩
  · obtain ⟨Z, hZ⟩ := exists_isPartitionDistribution hQ hbQ (fun _ => hX.eq_zero) α
    exact ⟨Z, hZ, fun W hW => ContinuousLinearMap.ext fun φ =>
      tendsto_nhds_unique (hW.2 φ) (hZ.2 φ)⟩
  · rw [hphase, hk, mul_smul, hZ.smul_eq_smul hQ hbQ (fun _ => hX.eq_zero) hW h,
      inv_smul_smul₀ (exp_ne_zero _)]
  · rw [hphase, hk, mul_assoc, ← hW.mul_apply_eq_mul_apply hQ hbQ (fun _ => hY.eq_zero)
      (fun _ => hX.eq_zero) hZ h hψ, inv_mul_cancel_left₀ (exp_ne_zero _)]

end StatementNotions

end
