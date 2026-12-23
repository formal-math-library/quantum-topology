/-
The Hall conductance of commuting projections with a unique gapped ground state is zero.
-/
import Canon.Lemmas.Quantum.CommutingProjector.CrossingPairs
import Canon.Lemmas.Quantum.CommutingProjector.Kubo
import Canon.Lemmas.Quantum.CommutingProjector.Vanishing

/-!
# The Kubo sum vanishes

For commuting conserving projections in the plane with a unique gapped ground state, the double
series of the Kubo formula has only finitely many terms that are not zero, and its sum is zero.

* `Quantum.CommutingProjector.IsConservingSystem.kubo_eq_zero`: absolute convergence and value
  zero.
-/

open Finset CommutingProjector MeasureTheory Filter Topology ComplexOrder
open Quantum.Lattice (VolumeOp volumeHamiltonian localRange IsGroundState)
open LatticeDynamics (smearedEvolution)

namespace Quantum.CommutingProjector

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {q : ∀ j : V, VolumeOp d {j}} {c₁ c₂ : V → ℤ} {r : ℕ} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ} {W₀ : ℝ → ℝ}

namespace IsConservingSystem

variable (h : IsConservingSystem ι Φ q c₁ c₂ r)
include h

/-- **The Kubo sum is zero.** With a unique ground state `ψ`, gapped by `γ`, the series
of the `i ψ [J¹ Z, J² W]` of the averaged currents converges absolutely to zero. -/
theorem kubo_eq_zero (hd : ∀ x, 1 ≤ d x) (hψ : IsGroundState ι Φ ψ)
    (huniq : ∀ ω : A →ₗ[ℂ] ℂ, IsGroundState ι Φ ω → ω = ψ) (hγ : 0 < γ)
    (hgap : ∀ (X : Finset V) (a : VolumeOp d X), ∃ b,
      Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
        atTop (𝓝 b) ∧
      γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
    (hW : Integrable W₀)
    (hfourier : ∀ ν : ℝ, γ ≤ |ν| →
      (∫ t, (W₀ t : ℂ) * Complex.exp (Complex.I * t * ν)) = Complex.I / ν)
    (J₁ J₂ : Finset V → A)
    (hJ₁ : ∀ Z, ∀ᶠ Λ in atTop,
      J₁ Z = smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) (current ι Φ q c₁ Z))
    (hJ₂ : ∀ Z, ∀ᶠ Λ in atTop,
      J₂ Z = smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) (current ι Φ q c₂ Z)) :
    (Summable fun p : Finset V × Finset V =>
        ‖Complex.I * ψ (J₁ p.1 * J₂ p.2 - J₂ p.2 * J₁ p.1)‖) ∧
      HasSum (fun p : Finset V × Finset V =>
        Complex.I * ψ (J₁ p.1 * J₂ p.2 - J₂ p.2 * J₁ p.1)) 0 := by
  classical
  set X := h.box (5 * r) with hX
  have hzero : ∀ Z W, ¬ (Z ⊆ X ∧ W ⊆ X) →
      Complex.I * ψ (J₁ Z * J₂ W - J₂ W * J₁ Z) = 0 := fun Z W hne => by
    obtain ⟨Λ, h1⟩ := (hJ₁ Z).exists
    obtain ⟨Λ', h2⟩ := (hJ₂ W).exists
    rw [h1, h2, sub_eq_zero.2 (h.commute_smearedEvolution_current Λ Λ' hW hne).eq, map_zero,
      mul_zero]
  obtain ⟨hsum, hhas⟩ := h.hasSum_of_eq_zero
    (F := fun p => Complex.I * ψ (J₁ p.1 * J₂ p.2 - J₂ p.2 * J₁ p.1)) hzero
  refine ⟨hsum, ?_⟩
  suffices hz : ∑ p ∈ X.powerset ×ˢ X.powerset,
      Complex.I * ψ (J₁ p.1 * J₂ p.2 - J₂ p.2 * J₁ p.1) = 0 by rwa [hz] at hhas
  obtain ⟨N, -, hN⟩ := h.exists_kubo_eq_pairResponse hψ hγ hgap hW hfourier X
  obtain ⟨Λ, h1, h2, hNΛ, hM⟩ := (((eventually_all_finset X.powerset).2 fun Z _ => hJ₁ Z).and
    (((eventually_all_finset X.powerset).2 fun Z _ => hJ₂ Z).and
      ((eventually_ge_atTop N).and
        (eventually_ge_atTop (h.box (((5 * r : ℕ) : ℤ) + r)))))).exists
  have hcast : h.box ((5 * r : ℕ) : ℤ) = X := by rw [hX]; push_cast; rfl
  have hvan := h.apply_pairResponse_eq_zero hd huniq (5 * r) (fun Λ' _ Z _ W _ hne =>
    h.commute_current_adCalc Λ' invSq fun hp => ?_) hM
  · rw [hcast] at hvan
    rw [sum_product, ← hvan, ← hN Λ hNΛ, mul_sum]
    exact sum_congr rfl fun Z hZ => by
      rw [mul_sum]; exact sum_congr rfl fun W hW => by rw [h1 Z hZ, h2 W hW]
  · simp only [mem_powerset, hcast, X] at hne
    exact hne.elim (fun hn => hn hp.1) fun hn => hn hp.2

end IsConservingSystem

end Quantum.CommutingProjector
