/-
The partition functions of admissible triangulations form a functor.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Damping
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Operations
import Canon.Lemmas.StatementNotions.PartitionDistribution.Gauge
import Canon.Lemmas.StatementNotions.PartitionDistribution.Gluing
import Canon.Lemmas.StatementNotions.PartitionDistribution.Operations
import Canon.Lemmas.StatementNotions.PartitionDistribution.ThreeTwoMove
import Canon.StatementNotions.TeichmullerFunctor

/-!
# Existence of the functor of the Teichmüller TQFT

The partition functions of admissible triangulations, times the phases of the levels, form a functor
with the properties of the Teichmüller TQFT.

## Main results

* `StatementNotions.exists_isTeichmullerFunctor`
-/

noncomputable section

open Complex QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real SchwartzMap ComplexConjugate

namespace StatementNotions

/-- **Existence of the functor**: its values on admissible triangulations are the partition
functions times the phases of the levels. -/
theorem exists_isTeichmullerFunctor {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    ∃ G, IsTeichmullerFunctor b G ∧
      ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ) (Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ),
        IsAdmissibleTriangulation X → IsPartitionDistribution b α Z →
        G X α ℓ = exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) • Z := by
  classical
  set k : ℝ → ℂ := fun ℓ => exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) with hk
  have hadd : ∀ ℓ ℓ', k (ℓ + ℓ') = k ℓ * k ℓ' := fun ℓ ℓ' => by
    simp only [hk, ← exp_add]
    congr 1
    push_cast
    ring
  have hF : ∀ {X : OrderedTriangulation} (α : X.Shape) (ℓ : ℝ) (φ : (X.BoundaryFace → ℝ) → ℂ),
      leveledPartitionFunction b α ℓ φ = k ℓ * α.partitionFunction b φ := fun α ℓ φ => by
    simp only [leveledPartitionFunction, hk, hb]
    congr 2
    push_cast
    ring
  have hZ : ∀ (X : OrderedTriangulation) (α : X.Shape), ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
      IsAdmissibleTriangulation X → IsPartitionDistribution b α Z := fun X α => by
    by_cases hX : IsAdmissibleTriangulation X
    · exact (exists_isPartitionDistribution hQ hb (fun w => hX.eq_zero) α).imp fun Z hZ _ => hZ
    · exact ⟨0, fun h => absurd h hX⟩
  choose Z hZ using hZ
  refine ⟨fun X α ℓ => k ℓ • Z X α, ⟨fun X α ℓ _ hX φ => ?_, fun X α β ℓ ℓ' hX h => ?_,
    fun X Y α β ℓ e B hX hY h φ ψ hψ => ?_, fun X Y α β ℓ ℓ' B hX hY h φ ψ hψ => ?_,
    fun X Y α β ℓ ℓ' hX hY φ ψ χ hχ => ?_, fun X Y α β ℓ e h hX hY φ ψ hψ => ?_,
    fun X α ℓ hX φ ψ hψ => ?_⟩, fun X α ℓ Z' hX h => by rw [h.eq (hZ X α hX)]⟩
  · have := hZ X α (isAdmissibleTriangulation_of_forall_boundary hX)
    rw [smul_apply, smul_eq_mul, this.apply_eq, hF]
  · exact ((hZ X α hX).smul_eq_smul hQ hb (fun w => hX.eq_zero) (hZ X β hX) h).symm
  · simp only [smul_apply]
    rw [(hZ X α hX).apply_of_isIsomorphism (hZ Y β hY) h hψ]
  · exact ((hZ X α hX).mul_apply_eq_mul_apply hQ hb (fun w => hX.eq_zero)
      (fun w => hY.eq_zero) (hZ Y β hY) h hψ).symm
  · simp only [smul_apply, smul_eq_mul]
    rw [(hZ X α hX).apply_disjointUnion hQ hb (hZ Y β hY) (hZ _ _ (hX.disjointUnion hY)) hχ, hadd]
    ring
  · exact ((hZ X α hX).tendsto_of_isGluing h hQ hb (fun w => hY.eq_zero) (hZ Y β hY)
      hψ).const_mul _
  · simp only [smul_apply, smul_eq_mul]
    rw [(hZ X α hX).apply_reverse (hZ X.reverse α.reverse hX.reverse) hψ, map_mul]
    congr 1
    simp only [hk, ← exp_conj, map_mul, conj_I, conj_ofReal]
    push_cast
    ring_nf

end StatementNotions

end
