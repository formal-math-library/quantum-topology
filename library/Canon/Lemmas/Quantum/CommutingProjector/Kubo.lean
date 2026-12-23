/-
The Kubo response of a gapped ground state in currents.
-/
import Canon.Lemmas.Quantum.CommutingProjector.FluxCurrents
import Canon.Lemmas.Quantum.CommutingProjector.GroundLimit
import Canon.Lemmas.Quantum.CommutingProjector.Response

/-!
# The Kubo response in currents

For commuting projections with a gapped ground state `ψ` in infinite volume, the commutator of
two local observables averaged in time against a filter with Fourier transform `i / ω` outside
the gap has the same expectation as the commutator in which one of them is acted on by `j ↦ j⁻²`.
So the Kubo sum over the pairs of currents in a finite set is the value of `pairResponse`.

* `Quantum.CommutingProjector.IsConservingSystem.exists_apply_commutator_smearedEvolution_eq`:
  the two commutators.
* `Quantum.CommutingProjector.IsConservingSystem.exists_kubo_eq_pairResponse`: the sums.
-/

open Finset CommutingProjector MeasureTheory Filter Topology ComplexOrder
open Quantum.Lattice (VolumeOp volumeHamiltonian localRange IsGroundState)
open LatticeDynamics (smearedEvolution)

namespace Quantum.CommutingProjector

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {q : ∀ j : V, VolumeOp d {j}} {c₁ c₂ : V → ℤ} {r : ℕ} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ} {W₀ : ℝ → ℝ}

namespace IsConservingSystem

variable (h : IsConservingSystem ι Φ q c₁ c₂ r) (hψ : IsGroundState ι Φ ψ) (hγ : 0 < γ)
  (hgap : ∀ (X : Finset V) (a : VolumeOp d X), ∃ b,
    Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 b) ∧
      γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
  (hW : Integrable W₀)
  (hfourier : ∀ ν : ℝ, γ ≤ |ν| →
    (∫ t, (W₀ t : ℂ) * Complex.exp (Complex.I * t * ν)) = Complex.I / ν)
include h hψ hγ hgap hW hfourier

/-- In a large volume two observables of `X` averaged in time have the commutator expectation of
the first with the `j⁻²` action on the second. -/
theorem exists_apply_commutator_smearedEvolution_eq (X : Finset V) :
    ∃ N, X ⊆ N ∧ ∀ Λ : Finset V, N ⊆ Λ → ∀ a ∈ localRange ι X, ∀ b ∈ localRange ι X,
      ψ (smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) a *
            smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) b -
          smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) b *
            smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) a) =
        ψ (a * adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq b -
          adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq b * a) := by
  obtain ⟨N₁, hN₁⟩ := h.range X
  set N := X ∪ N₁
  obtain ⟨N₂, hN₂⟩ := h.range N
  refine ⟨N ∪ N₂, (subset_union_left (s₂ := N₁)).trans subset_union_left,
    fun Λ hΛ a ha b hb => ?_⟩
  have hNΛ : N ⊆ Λ := subset_union_left.trans hΛ
  have hmono := h.quasiLocal.monotone_localRange
  set S := ι Λ (volumeHamiltonian Φ Λ)
  -- the limiting commutator of an observable of `N` is that of the volume
  have hlim : ∀ (z : VolumeOp d N) (c : A),
      Tendsto (fun Λ' => ι Λ' (volumeHamiltonian Φ Λ') * ι N z - ι N z * ι Λ' (volumeHamiltonian Φ Λ'))
        atTop (𝓝 c) → c = S * ι N z - ι N z * S := fun z c hc =>
    tendsto_nhds_unique hc (tendsto_const_nhds.congr' ((eventually_ge_atTop N₂).mono fun Λ' hΛ' =>
      h.quasiLocal.commutator_volumeHamiltonian_eq hN₂ (subset_union_right.trans hΛ) hΛ' z))
  have hM : ∀ z ∈ localRange ι N, 0 ≤ ψ (star z * (S * z - z * S)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc, hpos⟩ := hψ.nonneg N z
    rw [hlim z c hc] at hpos
    exact hpos
  have hgapM : ∀ z ∈ localRange ι N,
      γ * ((ψ (star z * z)).re - ‖ψ z‖ ^ 2) ≤ (ψ (star z * (S * z - z * S))).re := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc, hpos⟩ := hgap N z
    rw [hlim z c hc] at hpos
    exact hpos
  -- the Hamiltonian of `Λ` is that of `N` and terms away from `X`
  set R := ∑ Y ∈ Λ.powerset \ N.powerset, ι Y (Φ Y)
  have hSR : S = ι N (volumeHamiltonian Φ N) + R := by
    simp only [S, R, h.quasiLocal.apply_volumeHamiltonian]
    rw [add_comm, sum_sdiff (powerset_mono.2 hNΛ)]
  have hcR : Commute (ι N (volumeHamiltonian Φ N)) R := by
    rw [h.quasiLocal.apply_volumeHamiltonian]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => h.commute i j
  have haway : ∀ c ∈ localRange ι X, Commute c R := fun c hc => by
    refine Commute.sum_right _ _ _ fun Y hY => ?_
    by_cases hd : Disjoint Y X
    · exact h.quasiLocal.isLocalNet_localRange.commute hd.symm c hc _
        (Quantum.Lattice.apply_mem_localRange Y _)
    · rw [hN₁ Y hd fun hYN => (mem_sdiff.1 hY).2 (mem_powerset.2 (hYN.trans subset_union_right)),
        map_zero]
      exact Commute.zero_right _
  exact apply_commutator_smearedEvolution_adCalc hψ.isState hγ hM hgapM hW hfourier
    (h.aeval_fallPoly_volume Λ) hSR (h.aeval_fallPoly_volume N)
    (Quantum.Lattice.apply_mem_localRange N _) hcR (hmono subset_union_left ha)
    (hmono subset_union_left hb) (haway a ha) (haway b hb)

/-- **The Kubo sum in currents.** In a large volume the sum over pairs of terms in `X` of the
commutators of their currents averaged in time is the pair response. -/
theorem exists_kubo_eq_pairResponse (X : Finset V) :
    ∃ N, X ⊆ N ∧ ∀ Λ : Finset V, N ⊆ Λ →
      Complex.I * ∑ Z ∈ X.powerset, ∑ W ∈ X.powerset,
          ψ (smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) (current ι Φ q c₁ Z) *
                smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) (current ι Φ q c₂ W) -
              smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) (current ι Φ q c₂ W) *
                smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) (current ι Φ q c₁ Z)) =
        ψ (pairResponse ι Φ q c₁ c₂ X Λ) := by
  obtain ⟨N, hXN, hN⟩ :=
    exists_apply_commutator_smearedEvolution_eq h hψ hγ hgap hW hfourier X
  refine ⟨N, hXN, fun Λ hΛ => ?_⟩
  rw [pairResponse, map_smul, smul_eq_mul, map_sum]
  refine congrArg (Complex.I * ·) (sum_congr rfl fun Z hZ => ?_)
  rw [map_sum]
  exact sum_congr rfl fun W hW => hN Λ hΛ _
    (h.quasiLocal.monotone_localRange (mem_powerset.1 hZ) (h.current_mem c₁ Z)) _
    (h.quasiLocal.monotone_localRange (mem_powerset.1 hW) (h.current_mem c₂ W))

end IsConservingSystem

end Quantum.CommutingProjector
