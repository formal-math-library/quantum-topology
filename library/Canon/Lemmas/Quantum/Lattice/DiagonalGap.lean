/-
Gapped ground states of diagonal interactions and their images under automorphisms.
-/
import Canon.Lemmas.Quantum.Lattice.DiagonalGround
import Canon.Quantum.Lattice.KuboHall

/-!
# Diagonal interactions with a gap

One-site terms have the all-zero product state as their gapped ground state. Gapped ground states
are carried along automorphisms that keep the local elements and map terms to terms, and do not
feel scalar terms.

## Main results

* `Quantum.Lattice.IsVacuum.isGappedGroundState_onSite`: one-site terms.
* `Quantum.Lattice.IsGappedGroundState.map`: transport.
* `Quantum.Lattice.IsGappedGroundState.add_scalar`: scalar terms change nothing.
-/

open Filter Topology
open scoped ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}

/-- One-site terms of weights at least `γ` have the all-zero state as their only ground state, with
gap `γ`. -/
theorem IsVacuum.isGappedGroundState_onSite (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hω : IsVacuum ι ω) {c : Finset V → ℝ} {γ : ℝ} (hγ : 0 < γ) (hc : ∀ p, γ ≤ c {p}) :
    IsGappedGroundState ι (fun Z => diagonalOp Z (siteEnergy n c Z)) ω γ := by
  suffices h : _ ∧ _ from ⟨h.1, hγ, fun φ hφ => hω.eq_of_isGroundState_onSite hι
    (fun p => hγ.trans_le (hc p)) hφ, h.2⟩
  refine hω.isGroundState_and_gap hι _ (fun _ => rfl) hγ id (fun _ => subset_rfl)
    (fun X Z hZ hd => ?_) fun X u _ hu => ?_
  · have h1 : Z.card = 1 := by
      by_contra h
      refine hZ (opMatrix_injective ?_)
      rw [opMatrix_diagonalOp]
      ext a b
      simp [siteEnergy, h, opMatrix]
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    simpa using hd
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    have hmem : ({(i : V)} : Finset V) ∈ (id X).powerset := by simp
    refine le_trans ?_ (Finset.single_le_sum (fun Z _ => ?_) (Finset.mem_univ ⟨_, hmem⟩))
    · simp only [siteEnergy, Finset.card_singleton, true_and]
      rw [if_pos, if_neg (by simp), sub_zero]
      · exact hc _
      · exact fun h => hi (congrFun h ⟨i, Finset.mem_singleton_self _⟩)
    · simp only [siteEnergy, ne_eq, not_true_eq_false, and_false, if_false, sub_zero]
      split_ifs with h
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h.1
        exact hp ▸ hγ.le.trans (hc p)
      · exact le_rfl

section Transport

variable {d : V → ℕ} {κ : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  {P Q : ∀ X : Finset V, VolumeOp d X}

/-- The gap is carried along, to a state that is again the only ground state. -/
theorem IsGappedGroundState.map {φ : A →ₗ[ℂ] ℂ} {γ : ℝ} (h : IsGappedGroundState κ P φ γ)
    (e : A ≃⋆ₐ[ℂ] A) (hQ : ∀ X, IsSelfAdjoint (Q X)) (he : ∀ Z, e (κ Z (P Z)) = κ Z (Q Z))
    (hloc : ∀ X a, ∃ Y b, e.symm (κ X a) = κ Y b)
    (hQu : ∀ ψ, IsGroundState κ Q ψ → ψ = φ.comp e.symm.toAlgEquiv.toLinearMap) :
    IsGappedGroundState κ Q (φ.comp e.symm.toAlgEquiv.toLinearMap) γ := by
  refine ⟨h.isGroundState.map e hQ he hloc, h.pos, hQu, fun X a b hb => ?_⟩
  obtain ⟨Y, a', ha⟩ := hloc X a
  obtain ⟨c, hc, -⟩ := h.isGroundState.nonneg Y a'
  have hbc : e c = b := by
    refine tendsto_nhds_unique ((StarAlgEquiv.isometry e).continuous.tendsto c |>.comp hc)
      (hb.congr fun Λ => ?_)
    have hH : e (κ Λ (volumeHamiltonian P Λ)) = κ Λ (volumeHamiltonian Q Λ) := by
      simp only [volumeHamiltonian, map_sum, h.isGroundState.isQuasiLocalAlgebra.apply_includeOp,
        he]
    rw [Function.comp_apply, map_sub, map_mul, map_mul, hH, ← ha, StarAlgEquiv.apply_symm_apply]
  have := h.le_apply Y a' c hc
  change γ * ((φ (e.symm (star (κ X a) * κ X a))).re - ‖φ (e.symm (κ X a))‖ ^ 2) ≤
    (φ (e.symm (star (κ X a) * b))).re
  rwa [map_mul e.symm, map_mul e.symm, map_star, ha, ← hbc, StarAlgEquiv.symm_apply_apply]

/-- So they change neither ground states nor gaps. -/
theorem IsGappedGroundState.add_scalar {φ : A →ₗ[ℂ] ℂ} {γ : ℝ}
    (h : IsGappedGroundState κ P φ γ) (c : Finset V → ℝ) :
    IsGappedGroundState κ (fun Z => P Z + (c Z : ℂ) • 1) φ γ :=
  ⟨h.isGroundState.add_scalar c, h.pos, fun ψ hψ => h.unique ψ (by
    convert hψ.add_scalar fun Z => -c Z using 1
    funext Z
    push_cast
    module),
  fun X a b hb => h.le_apply X a b (by
    simpa [commutator_add_scalar h.isGroundState.isQuasiLocalAlgebra] using hb)⟩

end Transport

end Quantum.Lattice
