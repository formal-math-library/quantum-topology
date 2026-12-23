/-
The Hall conductance depends on the terms, the state and the charges alone.
-/
import Canon.Lemmas.FurtherTheory.GappedResponse
import Canon.Lemmas.FurtherTheory.HallConductance.HalfPlanes
import Canon.Lemmas.FurtherTheory.HallConductance.UniqueGap
import Canon.Lemmas.FurtherTheory.TailFilter

/-!
# The Hall conductance has one value

For bounded charges the double series of the Kubo formula converges absolutely, at every pair of
regions that agree with half planes far from their boundary lines.  The sum is the same for all such
pairs, for all dynamics of the terms, all gaps of the state and all time averages at them.

## Main results

* `Quantum.Lattice.hasSum_hallConductance`: the series converges to the Hall conductance.
* `Quantum.Lattice.hallConductance_eq_of_bddAbove`: independence of all choices.
-/

open FurtherTheory LatticeDynamics

namespace Quantum.Lattice

variable {d : (Fin 2 → ℤ) → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ}
  {γ γ' : ℝ} {W W' : ℝ → ℝ}

/-- Terms of bounded diameter have a range. -/
theorem exists_range_of_regime (h : hallConductance.Regime ι Φ ψ γ W) :
    ∃ R : ℕ, ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, (x i - y i).natAbs ≤ R := by
  obtain ⟨D, hD⟩ := h.2.2.1
  refine ⟨⌈D⌉₊, fun X hX x hx y hy i => Nat.cast_le (α := ℝ).1 ?_⟩
  calc ((x i - y i).natAbs : ℝ) = dist (x i) (y i) := by
        rw [Int.dist_eq', Nat.cast_natAbs]
    _ ≤ dist x y := dist_le_pi_dist x y i
    _ ≤ D := (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy).trans
        (hD (Set.mem_image_of_mem _ hX))
    _ ≤ ⌈D⌉₊ := Nat.le_ceil D

/-- **Convergence to the Hall conductance.**  For bounded charges the series of the Kubo formula
converges absolutely for every two regions that agree with the half planes `0 ≤ x 0` and `0 ≤ x 1`
far from their boundary lines, and its sum is the Hall conductance at any corner. -/
theorem hasSum_hallConductance (hτ : IsDynamics ι Φ τ) (hψ : HasBulkGap ι Φ ψ γ)
    (h : hallConductance.Regime ι Φ ψ γ W) {Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}}
    (hQ : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra Q Z) (ι Z (Φ Z)))
    (hb : BddAbove (Set.range fun j => ‖Q j‖)) (c : Fin 2 → ℤ) {w : ℕ} {S₁ S₂ : Set (Fin 2 → ℤ)}
    (h₁ : IsCut w 0 S₁) (h₂ : IsCut w 1 S₂) :
    HasSum (kuboSummand hτ ψ W Q S₁ S₂) (hallConductance hτ hψ h Q hQ c) := by
  obtain ⟨R, hR⟩ := exists_range_of_regime h
  obtain ⟨M, hM⟩ := h.2.1
  obtain ⟨q, hq⟩ := hb
  rw [mem_upperBounds, Set.forall_mem_range] at hM hq
  have hv := mul_variance_le (fun X hX x hx y hy => supGeometry_dist_le (hR X hX x hx y hy)) 0 hM
    hτ hψ h.1
  have hW := (isTailFilter_iff hψ.pos).1 h.2.2.2
  have hc (k : Fin 2) : IsCut (max w (max (c 0).natAbs (c 1).natAbs)) k {x | c k ≤ x k} := by
    refine isCut_halfPlane ?_ k
    fin_cases k <;> simp
  have hm {k : Fin 2} {S : Set (Fin 2 → ℤ)} (hS : IsCut w k S) :
      IsCut (max w (max (c 0).natAbs (c 1).natAbs)) k S := fun x hx =>
    hS x ((le_max_left _ _).trans_lt hx)
  have := (summable_kuboSummand_of_isCut hR hM hτ hq hψ.isGroundState hψ.pos hv
    ⟨hW.1, hW.2.1, hW.2.2⟩ hQ zero_ne_one h₁ h₂).hasSum
  rwa [tsum_kuboSummand_eq_of_isCut hR hM hτ hq hψ.isGroundState hψ.pos hv
    ⟨hW.1, hW.2.1, hW.2.2⟩ hQ zero_ne_one (hm h₁) (hc 0) (hm h₂) (hc 1)] at this

/-- **Independence of all choices.**  For bounded charges the Hall conductance is the same for every
dynamics of the terms, every gap of the state, every time average at the gap and every corner of the
half planes. -/
theorem hallConductance_eq_of_bddAbove (hτ : IsDynamics ι Φ τ) (hτ' : IsDynamics ι Φ τ')
    (hψ : HasBulkGap ι Φ ψ γ) (hψ' : HasBulkGap ι Φ ψ γ') (h : hallConductance.Regime ι Φ ψ γ W)
    (h' : hallConductance.Regime ι Φ ψ γ' W') {Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}}
    (hQ : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra Q Z) (ι Z (Φ Z)))
    (hb : BddAbove (Set.range fun j => ‖Q j‖)) (c c' : Fin 2 → ℤ) :
    hallConductance hτ hψ h Q hQ c = hallConductance hτ' hψ' h' Q hQ c' := by
  obtain ⟨R, hR⟩ := exists_range_of_regime h
  obtain ⟨M, hM⟩ := h.2.1
  rw [mem_upperBounds, Set.forall_mem_range] at hM
  have hR' := fun X hX x hx y hy => supGeometry_dist_le (hR X hX x hx y hy)
  have hW := (isTailFilter_iff hψ.pos).1 h.2.2.2
  have hW' := (isTailFilter_iff hψ'.pos).1 h'.2.2.2
  have h0 (k : Fin 2) : IsCut 0 k {x | 0 ≤ x k} := isCut_halfPlane (a := 0) le_rfl k
  refine (hasSum_hallConductance hτ hψ h hQ hb c (h0 0) (h0 1)).unique ?_
  have hv {γ : ℝ} (hψ : HasBulkGap ι Φ ψ γ) := mul_variance_le hR' 0 hM hτ hψ h.1
  have he := funext (kuboSummand_eq_of_gap (supGeometry (Fin 2)) 0 R hM hR' hψ.isGroundState hψ.pos
    (hv hψ) (hv hψ') ⟨hW.1, hW.2.1, hW.2.2⟩ ⟨hW'.1, hW'.2.1, hW'.2.2⟩ hτ hτ' Q {x | 0 ≤ x 0}
    {x | 0 ≤ x 1})
  rw [he]
  exact hasSum_hallConductance hτ' hψ' h' hQ hb c' (h0 0) (h0 1)

end Quantum.Lattice
