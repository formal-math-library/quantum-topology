/-
The cuttable automorphism joining the ground states at the ends of a gapped path.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.CutFlow
import Canon.Lemmas.Quantum.Lattice.TwoDim.BulkFlowTerms
import Canon.Lemmas.Quantum.Lattice.TwoDim.BulkTransport
import Canon.Lemmas.Quantum.Lattice.Weights

/-!
# Gapped paths and cuttable automorphisms

Along an admissible path of interactions on `ℤ²` whose ground states have one gap and depend
smoothly on almost local elements, the spectral flow carries the first state to the last.  It is
the flow of an interaction with rapidly decaying terms, so it is cuttable, compatibly with every
symmetry of the path.

## Main results

* `SharedLemmas.Quantum.Lattice.IsAdmissibleFamily.exists_cuttableWith_transport`.
-/

open SharedLemmas Quantum.Lattice
open Set Filter Topology MeasureTheory LatticeDynamics Quantum.SpectralFlow

universe u

namespace SharedLemmas.Quantum.Lattice

variable {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- **The transport along a gapped path is cuttable, compatibly with the symmetries of the
path.** -/
theorem IsAdmissibleFamily.exists_cuttableWith_transport {R C : ℝ}
    {Φ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}
    (hΦ : IsAdmissibleFamily dist R C Φ) (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {γ : ℝ}
    {ω : ℝ → A →ₗ[ℂ] ℂ} (hω : ∀ s ∈ Icc (0 : ℝ) 1, IsGappedGroundState ι (Φ s) (ω s) γ)
    (x₀ : Fin 2 → ℤ) {η Cω : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ (a : A) (K : ℝ),
      (∀ N : ℕ, 1 ≤ N → ∃ b ∈ localRange ι ((supGeometry (Fin 2)).ball x₀ N),
        ‖a - b‖ ≤ K * Real.exp (-((N : ℝ) ^ η))) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ e : ℂ, HasDerivWithinAt (fun r => ω r a) e (Icc 0 1) s ∧
        ‖e‖ ≤ Cω * (‖a‖ + K)) :
    ∃ τ : A ≃⋆ₐ[ℂ] A, ω 1 = (ω 0).comp τ.toAlgEquiv.toLinearMap ∧
      ∀ B : Set (A ≃⋆ₐ[ℂ] A), (∀ f ∈ B, ∀ X a, f (ι X a) ∈ localRange ι X) →
        (∀ f ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, f (ι X (Φ s X)) = ι X (Φ s X)) →
        IsCuttableWith hι B τ := by
  obtain ⟨W, hodd, hW, htr, hdec⟩ :=
    exists_inverting_weight_decay (hω 0 (left_mem_Icc.2 zero_le_one)).pos
  obtain ⟨K, -, ηW, hηW, hdec⟩ := exists_exp_neg_le_of_log_two_add hdec
  set Λ : ℕ → Finset (Fin 2 → ℤ) := fun m => (supGeometry (Fin 2)).ball 0 m with hΛdef
  have hΛ : Monotone Λ := fun a b h => (supGeometry (Fin 2)).ball_mono 0 h
  have hΛ' : ∀ x, ∃ m, x ∈ Λ m := fun x =>
    ⟨(supGeometry (Fin 2)).dist 0 x, ((supGeometry (Fin 2)).mem_ball _ _ _).2 le_rfl⟩
  choose V _ _ _ _ _ hVprop using fun m => exists_flowPropagator hΦ (Λ m) hW
  have hV : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator
      (fun r => generator W (volumeHamiltonian (Φ r) (Λ m))
        (volumeHamiltonian (derivInteraction Φ r) (Λ m))) s (V m s) := fun m =>
    (hVprop m _ fun _ => rfl).1
  obtain ⟨-, α, hlim, -⟩ :=
    exists_limit_flow hΦ hι hΛ hΛ' hW hodd hηW hdec (fun _ _ => rfl) hV
  have h01 : ((0, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  refine ⟨α 0 1, LinearMap.ext fun a => hΦ.apply_eq_apply_limit_flow hι hΛ hΛ' hW hodd hηW hdec
    htr (fun _ _ => rfl) hV (fun a => (hlim a).tendsto_at h01) hω x₀ hη hreg a,
    fun B hBloc hBfix => ?_⟩
  obtain ⟨b, Ψ, hdom, hfix, hflow⟩ := exists_flowTerms hΦ hι hΛ hΛ' hW hodd hηW hdec
  choose U hU using fun S => (hdom 16).exists_isVolumePropagator S
  have hτ := hflow (fun _ _ => rfl) hV
    (fun a s hs t ht => (hlim a).tendsto_at (x := (s, t)) ⟨hs, ht⟩) hU
    0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
  have hB : ∀ f ∈ B, ∀ X r, f (Ψ X r) = Ψ X r := fun f hf =>
    hfix (f : A →⋆ₐ[ℂ] A) (hBloc f hf) (hBfix f hf)
  exact isCuttableWith_flow hι le_rfl (hdom 16) hU hτ hB

end SharedLemmas.Quantum.Lattice
