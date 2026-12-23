import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Moves
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Rigid
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Gauge
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Moves
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate

/-!
# Partition values under 3-2 moves and gauge transformations

## Main results

* `OrderedTriangulation.Shape.IsThreeTwoMove.hasPartitionValue_iff`
* `OrderedTriangulation.Shape.IsBasedGaugeEquivalent.norm_eq`
-/

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped Real SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

variable {X Y : OrderedTriangulation} {b z : ℂ} {Q : ℝ}

/-- The test function of a closed triangulation. -/
theorem exists_schwartzMap_eq_one (hX : X.IsClosed) :
    ∃ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), ∀ y, φ y = 1 := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  have hone : HasCompactSupport fun _ : X.BoundaryFace → ℝ => (1 : ℂ) :=
    (Set.subsingleton_of_subsingleton.finite.isCompact : IsCompact (closure _))
  exact ⟨hone.toSchwartzMap contDiff_const, fun _ => rfl⟩

/-- The partition value of a closed rigid triangulation is its partition function. -/
theorem Shape.hasPartitionValue_iff (hX : X.IsRigid) (hc : X.IsClosed) (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape} {φ : 𝓢(X.BoundaryFace → ℝ, ℂ)} (hφ : ∀ y, φ y = 1) :
    α.HasPartitionValue b z ↔ α.partitionFunction b φ = z := by
  have h := Shape.isConvergent_of_isNondegenerate hQ hb hX.isNondegenerate α
  obtain ⟨hi, w, hw⟩ := h.2.1 φ
  have e : α.partitionFunction b φ = w := hw.limUnder_eq
  simp only [hφ, mul_one] at hi hw
  refine ⟨fun hz => e.trans (tendsto_nhds_unique hw hz.2.2.2.1), fun hz => ?_⟩
  rw [← hz, e]
  exact ⟨hc, h.1, hi, hw, h.2.2⟩

/-- A 3-2 move multiplies the partition value by the phase of the level. -/
theorem Shape.IsThreeTwoMove.hasPartitionValue_iff {α : X.Shape} {β : Y.Shape} {ℓ : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β 0 ℓ B) (hX : X.IsRigid)
    (hc : X.IsClosed) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    α.HasPartitionValue b (exp ((π * Q ^ 2 / 4 * ℓ : ℝ) * I) * z) ↔ β.HasPartitionValue b z := by
  have hY : Y.IsClosed := fun s hs => hc _ (B.symm ⟨s, hs⟩).2
  obtain ⟨φ, hφ⟩ := exists_schwartzMap_eq_one hc
  obtain ⟨ψ, hψ⟩ := exists_schwartzMap_eq_one hY
  have key := Shape.damped_eq_of_isThreeTwoMove hQ hb h hX.isNondegenerate
    (h.isRigid_iff.1 hX).isNondegenerate φ
  have e : (fun y : Y.BoundaryFace → ℝ => φ fun s => y (B s)) = ψ := funext fun y => by rw [hφ, hψ]
  rw [e, mul_zero, ofReal_zero, zero_mul, exp_zero, one_mul] at key
  rw [Shape.hasPartitionValue_iff hX hc hQ hb hφ,
    Shape.hasPartitionValue_iff (h.isRigid_iff.1 hX) hY hQ hb hψ, key]
  exact mul_right_inj' (exp_ne_zero _)

/-- Gauge equivalent shapes have partition values of the same modulus. -/
theorem Shape.IsBasedGaugeEquivalent.norm_eq {α β : X.Shape} {ℓ ℓ' : ℝ} {w : ℂ}
    (h : α.IsBasedGaugeEquivalent β ℓ ℓ') (hX : X.IsRigid) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hz : α.HasPartitionValue b z) (hw : β.HasPartitionValue b w) : ‖z‖ = ‖w‖ := by
  obtain ⟨φ, hφ⟩ := exists_schwartzMap_eq_one hz.1
  have key := congrArg norm
    (Shape.damped_eq_of_isBasedGaugeEquivalent hQ hb h hX.isNondegenerate φ)
  rwa [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul, one_mul,
    (Shape.hasPartitionValue_iff hX hz.1 hQ hb hφ).1 hz,
    (Shape.hasPartitionValue_iff hX hz.1 hQ hb hφ).1 hw] at key

end QuantumTeichmuller.OrderedTriangulation

end
