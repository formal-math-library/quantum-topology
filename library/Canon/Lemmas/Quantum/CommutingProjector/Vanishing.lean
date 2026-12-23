/-
The flux response of a unique ground state of commuting projections vanishes.
-/
import Canon.Lemmas.Quantum.CommutingProjector.CrossingTerms
import Canon.Lemmas.Quantum.CommutingProjector.FluxBox
import Canon.Lemmas.Quantum.CommutingProjector.FluxCurrents
import Canon.Lemmas.Quantum.CommutingProjector.GroundLimit

/-!
# Vanishing of the pumped charge

For commuting conserving projections in the plane with a unique ground state `ψ`, the sum over
the pairs of currents near the origin has value zero in `ψ`: it is the charge that a flux ending
far below pumps through a large box, up to an error that tends to zero.

* `CommutingProjector.spectrum_subset_of_injective`: an injective homomorphism of a
  finite-dimensional algebra does not lose spectrum.
* `Quantum.CommutingProjector.IsConservingSystem.pairResponse_eq`: the volume does not matter.
* `Quantum.CommutingProjector.IsConservingSystem.apply_pairResponse_eq_zero`: the value is zero.
-/

open Finset CommutingProjector LatticeDynamics
open Quantum.Lattice (VolumeOp volumeHamiltonian localRange includeOp includeHom volumeNet)

namespace CommutingProjector

/-- An injective algebra homomorphism out of a finite-dimensional algebra does not lose
spectrum. -/
theorem spectrum_subset_of_injective {B A : Type*} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [Ring A] [Algebra ℂ A] {F : Type*} [FunLike F B A] [AlgHomClass F ℂ B A] (φ : F)
    (hφ : Function.Injective φ) (x : B) : spectrum ℂ x ⊆ spectrum ℂ (φ x) := by
  intro z hz hu
  refine hz ?_
  set y := algebraMap ℂ B z - x with hy
  have hu' : IsUnit (φ y) := by rwa [hy, map_sub, AlgHomClass.commutes]
  have hinj : Function.Injective (LinearMap.mulLeft ℂ y) := fun a b hab => hφ <|
    hu'.mul_left_cancel (by simpa only [LinearMap.mulLeft_apply, map_mul] using congrArg φ hab)
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hinj 1
  rw [LinearMap.mulLeft_apply] at ha
  exact ⟨⟨y, a, ha, hinj (by simp [← mul_assoc, ha])⟩, rfl⟩

end CommutingProjector

namespace Quantum.CommutingProjector

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {q : ∀ j : V, VolumeOp d {j}} {c₁ c₂ : V → ℤ} {r : ℕ}

namespace IsConservingSystem

variable (h : IsConservingSystem ι Φ q c₁ c₂ r)
include h

/-- The sum over the pairs in the square of size `n` does not depend on the volume once it
contains the square of size `n + r`, and lives there. -/
theorem pairResponse_eq (n : ℕ) {Λ : Finset V} (hΛ : h.box (n + r) ⊆ Λ) :
    pairResponse ι Φ q c₁ c₂ (h.box n) Λ = pairResponse ι Φ q c₁ c₂ (h.box n) (h.box (n + r)) ∧
      pairResponse ι Φ q c₁ c₂ (h.box n) Λ ∈ localRange ι (h.box (n + r)) := by
  set M := h.box (n + r)
  set N := h.box n
  have hNM : N ⊆ M := h.box_mono (by omega)
  have hN : ∀ Y : Finset V, ¬ Disjoint Y N → ¬ Y ⊆ M → Φ Y = 0 := fun Y hY hYM =>
    by_contra fun hne => hYM (h.subset_box_add hne hY)
  have key : ∀ W ∈ N.powerset,
      adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq (current ι Φ q c₂ W) =
        adCalc M.powerset.card (ι M (volumeHamiltonian Φ M)) invSq (current ι Φ q c₂ W) ∧
      adCalc M.powerset.card (ι M (volumeHamiltonian Φ M)) invSq (current ι Φ q c₂ W) ∈
        localRange ι M := by
    intro W hW
    have hWM := (mem_powerset.1 hW).trans hNM
    obtain ⟨a, ha⟩ := h.current_mem c₂ W
    change ι W a = current ι Φ q c₂ W at ha
    rw [← ha, h.quasiLocal.apply_volumeHamiltonian, h.quasiLocal.apply_volumeHamiltonian]
    exact ⟨h.quasiLocal.adCalc_sum_eq (fun X => (h.isStarProjection_term X).isIdempotentElem)
      h.commute (fun Y hY => hN Y fun hd => hY (hd.mono_right (mem_powerset.1 hW)))
      (powerset_mono.2 hΛ) a invSq, h.quasiLocal.adCalc_sum_mem hWM a _ _⟩
  have heq : pairResponse ι Φ q c₁ c₂ N Λ = pairResponse ι Φ q c₁ c₂ N M := by
    refine congr_arg (Complex.I • ·) (sum_congr rfl fun Z _ => sum_congr rfl fun W hW => ?_)
    rw [(key W hW).1]
  refine ⟨heq, ?_⟩
  rw [heq]
  refine SMulMemClass.smul_mem _ (sum_mem fun Z hZ => sum_mem fun W hW => ?_)
  have hZM : current ι Φ q c₁ Z ∈ localRange ι M :=
    h.quasiLocal.monotone_localRange ((mem_powerset.1 hZ).trans hNM) (h.current_mem c₁ Z)
  exact sub_mem (mul_mem hZM (key W hW).2) (mul_mem (key W hW).2 hZM)

/-- **No pumped charge.** With a unique ground state `ψ`, the sum over the pairs of currents in a
square about the origin has value zero in `ψ`, if outside it the currents through the two lines
commute. -/
theorem apply_pairResponse_eq_zero (hd : ∀ x, 1 ≤ d x) {ψ : A →ₗ[ℂ] ℂ}
    (huniq : ∀ ω : A →ₗ[ℂ] ℂ, Lattice.IsGroundState ι Φ ω → ω = ψ) (n₀ : ℕ)
    (hfar : ∀ Λ : Finset V, h.box (n₀ + r) ⊆ Λ → ∀ Z ∈ Λ.powerset, ∀ W ∈ Λ.powerset,
      Z ∉ (h.box n₀).powerset ∨ W ∉ (h.box n₀).powerset → Commute (current ι Φ q c₁ Z)
        (adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq (current ι Φ q c₂ W)))
    {Λ₀ : Finset V} (hΛ₀ : h.box (n₀ + r) ⊆ Λ₀) :
    ψ (pairResponse ι Φ q c₁ c₂ (h.box n₀) Λ₀) = 0 := by
  classical
  set X := h.box n₀
  set M := h.box (n₀ + r)
  set C := pairResponse ι Φ q c₁ c₂ X M
  rw [(h.pairResponse_eq n₀ hΛ₀).1]
  obtain ⟨x, hx⟩ : ∃ x, ι M x = C := (h.pairResponse_eq n₀ (le_refl M)).2
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) (norm_nonneg _))
  obtain ⟨Y, hMY, hY⟩ :=
    h.quasiLocal.exists_finset_forall_norm_sub_lt h.range
      (fun Z => (h.isStarProjection Z).isSelfAdjoint) huniq M x hε
  obtain ⟨n, hn⟩ := h.exists_subset_box Y
  -- the height of the hole and the box
  set m : ℤ := (n : ℤ) + n₀ + r with hm
  set K : ℤ := m + r + 1 with hK
  set L : ℤ := K + 5 * r + 1 with hL
  set Λ := h.box (2 * L)
  have hmem2 : ∀ {k : ℤ} {u : V}, u ∈ h.box k → -k ≤ c₂ u := fun hu =>
    (abs_le.1 (h.mem_box.1 hu).2).1
  have hYΛ : Y ⊆ Λ := hn.trans (h.box_mono (by omega))
  have hMΛ : M ⊆ Λ := h.box_mono (by omega)
  have hXΛ : X ⊆ Λ := h.box_mono (by omega)
  set P := volumeNet d Λ
  have hP : IsLocalNet P := Lattice.isLocalNet_volumeNet Λ
  set qB : V → VolumeOp d Λ := fun j => if hj : ({j} : Finset V) ⊆ Λ then includeOp hj (q j) else 0
    with hqB
  set pB : Finset V → VolumeOp d Λ := fun Z => if hZ : Z ⊆ Λ then includeOp hZ (Φ Z) else 0
    with hpB
  have hιq : ∀ j ∈ Λ, ι Λ (qB j) = ι {j} (q j) := fun j hj => by
    simp only [hqB, dif_pos (singleton_subset_iff.2 hj), h.quasiLocal.apply_includeOp]
  have hιp : ∀ Z, Z ⊆ Λ → ι Λ (pB Z) = ι Z (Φ Z) := fun Z hZ => by
    simp only [hpB, dif_pos hZ, h.quasiLocal.apply_includeOp]
  have hιQ : ∀ S : Finset V, S ⊆ Λ →
      ι Λ (chargeSum qB S) = chargeSum (fun j => ι {j} (q j)) S := fun S hS => by
    simp only [chargeSum, map_sum]
    exact sum_congr rfl fun j hj => hιq j (hS hj)
  have hinj := h.quasiLocal.injective Λ
  have hproj : ∀ Z, IsStarProjection (pB Z) := fun Z => by
    simp only [hpB]
    split_ifs with hZ
    · rw [← Lattice.includeHom_apply]; exact (h.isStarProjection Z).map _
    · exact IsStarProjection.zero (VolumeOp d Λ)
  have hqmem : ∀ j, qB j ∈ P {j} := fun j => by
    simp only [hqB]
    split_ifs with hj
    · exact Lattice.includeOp_mem_volumeNet hj _
    · exact zero_mem _
  have hqsa : ∀ j, IsSelfAdjoint (qB j) := fun j => by
    simp only [hqB]
    split_ifs with hj
    · rw [← Lattice.includeHom_apply]; exact (h.isSelfAdjoint_charge j).map _
    · exact IsSelfAdjoint.zero (VolumeOp d Λ)
  have hqz : ∀ j, ∀ z ∈ spectrum ℂ (qB j), ∃ k : ℤ, z = k := by
    intro j z hz
    by_cases hj : j ∈ Λ
    · exact h.spectrum_charge j z (hιq j hj ▸ spectrum_subset_of_injective (ι Λ) hinj _ hz)
    · rw [show qB j = 0 from dif_neg fun hh => hj (singleton_subset_iff.1 hh)] at hz
      rcases subsingleton_or_nontrivial (VolumeOp d Λ) with hs | hs
      · rw [spectrum.of_subsingleton] at hz; exact absurd hz (Set.notMem_empty z)
      · rw [spectrum.zero_eq, Set.mem_singleton_iff] at hz; exact ⟨0, by simp [hz]⟩
  have hpS : ∀ Z, pB Z ∈ P Z := fun Z => by
    simp only [hpB]
    split_ifs with hZ
    · exact Lattice.includeOp_mem_volumeNet hZ _
    · exact zero_mem _
  have hcomm : ∀ Z W, Commute (pB Z) (pB W) := fun Z W => by
    by_cases hZ : Z ⊆ Λ
    · by_cases hW : W ⊆ Λ
      · refine hinj ?_
        simp only [map_mul, hιp Z hZ, hιp W hW]
        exact (h.commute Z W).eq
      · rw [show pB W = 0 from dif_neg hW]; exact Commute.zero_right _
    · rw [show pB Z = 0 from dif_neg hZ]; exact Commute.zero_left _
  have hQ : ∀ Z, Commute (chargeSum qB Z) (pB Z) := fun Z => by
    by_cases hZ : Z ⊆ Λ
    · refine hinj ?_
      simp only [map_mul, hιQ Z hZ, hιp Z hZ]
      exact (h.conserve Z).eq
    · rw [show pB Z = 0 from dif_neg hZ]; exact Commute.zero_right _
  set sAll := Λ.powerset.filter fun Z =>
    Φ Z ≠ 0 ∧ ∀ u ∈ Z, 3 * (r : ℤ) < |c₁ u| ∨ 3 * (r : ℤ) < |c₂ u + L| with hsAll
  set sUp := sAll.filter fun Z => ∃ u ∈ Z, -L < c₂ u with hsUp
  set sDown := sAll.filter fun Z => ¬ ∃ u ∈ Z, -L < c₂ u with hsDown
  have hsub : ∀ Z ∈ sUp ∪ sDown, Z ∈ sAll := fun Z hZ => by
    rcases mem_union.1 hZ with hh | hh <;> exact (mem_filter.1 hh).1
  have hsubΛ : ∀ Z ∈ sUp, Z ⊆ Λ := fun Z hZ =>
    mem_powerset.1 (mem_filter.1 (mem_filter.1 hZ).1).1
  have hnear : ∀ Z ∈ Λ.powerset, Φ Z ≠ 0 → (∃ u ∈ Z, -K < c₂ u) → Z ∈ sUp := by
    rintro Z hZ hne ⟨u, hu, hu'⟩
    refine mem_filter.2 ⟨mem_filter.2 ⟨hZ, hne, fun v hv => .inr (lt_abs.2 (.inl ?_))⟩, u, hu, by omega⟩
    have := abs_le.1 (h.diam₂ Z hne u hu v hv)
    omega
  have hιSup : ι Λ (∑ Z ∈ sUp, pB Z) = ∑ Z ∈ sUp, ι Z (Φ Z) := by
    rw [map_sum]; exact sum_congr rfl fun Z hZ => hιp Z (hsubΛ Z hZ)
  have hfr : fluxResponse sUp.card (∑ Z ∈ sUp, pB Z) (chargeSum qB (Λ.filter fun u => 0 ≤ c₁ u))
      (chargeSum qB (Λ.filter fun u => c₂ u < 0)) = includeOp hMΛ x := by
    refine hinj ?_
    rw [h.quasiLocal.apply_includeOp, map_fluxResponse (ι Λ), hιSup, hιQ _ (filter_subset _ _),
      hιQ _ (filter_subset _ _), hx,
      h.fluxResponse_eq_pairResponse hXΛ (fun Z hZ => mem_powerset.2 (hsubΛ Z hZ)) (K := K)
        (by omega) hnear (fun u hu => by have := hmem2 hu; omega) (hfar Λ hMΛ)]
    exact (h.pairResponse_eq n₀ hMΛ).1
  have hne : ∀ y : Λ, Nonempty (Fin (d y)) := fun y => ⟨⟨0, hd y⟩⟩
  refine norm_le_of_fluxBox hP traceCLM traceCLM_mul_comm traceCLM_nonneg
    (fun _ => eq_zero_of_traceCLM_eq_zero) hqmem hqsa hqz (c₁ := c₁) (c₂ := c₂) (r := r) (L := L)
    (by omega) (by omega) (S := id) hproj hpS hcomm hQ (sUp := sUp) (sDown := sDown) (Λ := Λ)
    (fun Z hZ => mem_powerset.1 (mem_filter.1 (hsub Z hZ)).1)
    (fun Z hZ => h.diam₁ Z (mem_filter.1 (hsub Z hZ)).2.1)
    (fun Z hZ => h.diam₂ Z (mem_filter.1 (hsub Z hZ)).2.1)
    (fun Z hZ => (mem_filter.1 (hsub Z hZ)).2.2) (fun Z hZ => (mem_filter.1 hZ).2)
    (fun Z hZ => fun u hu => not_lt.1 fun hh => (mem_filter.1 hZ).2 ⟨u, hu, hh⟩)
    fun ω hω hgs => ?_
  change ‖_ - ψ C‖ ≤ ε
  rw [hfr, ← hx]
  refine (hY Λ hYΛ ω hω (fun Z hZ hWZ a => ?_) hMΛ).le
  have habove : ∀ u ∈ Z, -L < c₂ u := fun u hu => by have := hmem2 (hn (hZ hu)); omega
  have hg := hgs Z habove _ (Lattice.includeOp_mem_volumeNet (hZ.trans hYΛ) a)
  convert hg using 3
  -- on such an element only the upper terms act
  refine hinj ?_
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hιSup, h.quasiLocal.apply_includeOp,
    h.quasiLocal.apply_volumeHamiltonian]
  simp only [sum_mul, mul_sum, ← sum_sub_distrib]
  refine (sum_subset (fun W hW => mem_powerset.2 (hsubΛ W hW)) fun W hW hW' => ?_).symm
  rw [sub_eq_zero]
  by_cases hd' : Disjoint W Z
  · exact (h.quasiLocal.commute_apply hd' _ _).eq
  · obtain ⟨u, huW, huZ⟩ := not_disjoint_iff.1 hd'
    rw [show Φ W = 0 from by_contra fun hne => hW' (hnear W hW hne ⟨u, huW, by
      have := hmem2 (hn (hZ huZ)); omega⟩), map_zero, zero_mul, mul_zero]

end IsConservingSystem

end Quantum.CommutingProjector
