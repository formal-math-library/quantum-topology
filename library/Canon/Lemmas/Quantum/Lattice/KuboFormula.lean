/-
The Hall conductance in infinite volume as the double series of the Kubo formula.
-/
import Canon.Lemmas.FurtherTheory.TailFilter
import Canon.Quantum.Lattice.KuboHall

/-!
# The Hall conductance by the Kubo formula

The functions `W` against which the Hall conductance averages in time are the integrable ones that
decay faster than every inverse power and have the transform `i / ω` outside the gap, and its value
is the double series of the Kubo formula (`Quantum.Lattice.hallConductance_eq_iff`).
-/

open Asymptotics Filter MeasureTheory

namespace Quantum.Lattice

/-- **The Hall conductance is defined by the Kubo formula.**  For a unique ground state with a gap
`γ` it is defined for exactly the integrable functions `W` that decay faster than every inverse
power and have the transform `i / ω` for `γ ≤ |ω|`, and its value is
`i ∑ ψ ([J (i [Φ Z, Q_{Z ∩ Λ¹}]), J (i [Φ Z', Q_{Z' ∩ Λ²}])])`, the sum over all pairs `(Z, Z')`,
with `J a = ∫ W t • τ t a dt` and the half planes `Λ¹` and `Λ²` at the corner `c`. -/
theorem hallConductance_eq_iff {A : Type*} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}
    (hτ : IsDynamics ι Φ τ) (hψ : IsGappedGroundState ι Φ ψ γ)
    (hb : BddAbove (Set.range fun Z => ‖Φ Z‖))
    (hr : BddAbove ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) ''
      {Z | Φ Z ≠ 0})) (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j})
    (hQ : ∀ Z : Finset (Fin 2 → ℤ), Commute (∑ j ∈ Z, ι {j} (Q j)) (ι Z (Φ Z)))
    (c : Fin 2 → ℤ) (W : ℝ → ℝ) (σ : ℂ) :
    (∃ h : hallConductance.Regime ι Φ ψ γ W,
        hallConductance hτ hψ.hasBulkGap h Q hQ c = σ) ↔
      (Integrable W ∧ (∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) ∧
        ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) ∧
      ∑' Z : Finset (Fin 2 → ℤ) × Finset (Fin 2 → ℤ), Complex.I * ψ
        ⁅∫ t, (W t : ℂ) • τ t (Complex.I • ⁅ι Z.1 (Φ Z.1), ∑ j ∈ Z.1 with c 0 ≤ j 0, ι {j} (Q j)⁆),
          ∫ t, (W t : ℂ) • τ t (Complex.I •
            ⁅ι Z.2 (Φ Z.2), ∑ j ∈ Z.2 with c 1 ≤ j 1, ι {j} (Q j)⁆)⁆ = σ := by
  rw [← FurtherTheory.isTailFilter_iff hψ.pos]
  have key : ∀ h : hallConductance.Regime ι Φ ψ γ W,
      hallConductance hτ hψ.hasBulkGap h Q hQ c =
        ∑' Z : Finset (Fin 2 → ℤ) × Finset (Fin 2 → ℤ), Complex.I * ψ
          ⁅∫ t, (W t : ℂ) • τ t (Complex.I •
              ⁅ι Z.1 (Φ Z.1), ∑ j ∈ Z.1 with c 0 ≤ j 0, ι {j} (Q j)⁆),
            ∫ t, (W t : ℂ) • τ t (Complex.I •
              ⁅ι Z.2 (Φ Z.2), ∑ j ∈ Z.2 with c 1 ≤ j 1, ι {j} (Q j)⁆)⁆ := fun h => by
    refine tsum_congr fun Z => ?_
    simp only [kuboSummand, filteredEvolution, boundaryCurrent, regionCharge, Ring.lie_def,
      Set.mem_ofPred_eq]
  refine ⟨fun ⟨h, e⟩ => ⟨h.2.2.2, (key h).symm.trans e⟩, fun ⟨h, e⟩ => ?_⟩
  have hR : hallConductance.Regime ι Φ ψ γ W := ⟨hψ.unique, hb, hr, h⟩
  exact ⟨hR, (key hR).trans e⟩

end Quantum.Lattice
