/-
The flux response of a finite volume as a sum over pairs of currents.
-/
import Canon.Lemmas.Quantum.CommutingProjector.FluxPump
import Canon.Lemmas.Quantum.CommutingProjector.Setting

/-!
# The flux response in currents

In a finite volume, the response to a flux through the part of the terms that contains all those
near the horizontal line is the sum, over pairs of terms, of the commutators of the currents
through the two lines, one of them acted on by `j ↦ j⁻²`; and only the pairs in a fixed square
contribute.

* `CommutingProjector.map_fluxResponse`: an algebra homomorphism carries the response along.
* `Quantum.CommutingProjector.pairResponse`: the sum over pairs.
* `Quantum.CommutingProjector.IsConservingSystem.fluxResponse_eq_pairResponse`: the identity.
-/

open Finset CommutingProjector
open Quantum.Lattice (VolumeOp volumeHamiltonian localRange)

namespace CommutingProjector

/-- An algebra homomorphism carries the flux response to that of the images. -/
theorem map_fluxResponse {B B' : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
    [StarModule ℂ B] [NormedRing B'] [StarRing B'] [NormedAlgebra ℂ B'] [StarModule ℂ B']
    {F : Type*} [FunLike F B B'] [AlgHomClass F ℂ B B'] (φ : F) (M : ℕ) (S Q₁ Q : B) :
    φ (fluxResponse M S Q₁ Q) = fluxResponse M (φ S) (φ Q₁) (φ Q) := by
  simp [fluxResponse, map_adCalc φ]

end CommutingProjector

namespace Quantum.CommutingProjector

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {q : ∀ j : V, VolumeOp d {j}} {c₁ c₂ : V → ℤ} {r : ℕ}

/-- The sum over the pairs of terms in `X` of the commutators `i [K¹, F K²]` of their currents,
`F` the action of `j ↦ j⁻²` through the commutator with the Hamiltonian of `Λ`. -/
noncomputable def pairResponse (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (q : ∀ j : V, VolumeOp d {j}) (c₁ c₂ : V → ℤ)
    (X Λ : Finset V) : A :=
  Complex.I • ∑ Z ∈ X.powerset, ∑ W ∈ X.powerset,
    (current ι Φ q c₁ Z *
        adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq (current ι Φ q c₂ W) -
      adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq (current ι Φ q c₂ W) *
        current ι Φ q c₁ Z)

namespace IsConservingSystem

variable (h : IsConservingSystem ι Φ q c₁ c₂ r)
include h

/-- The commutator of a term with the charge of a half plane inside a volume containing it. -/
theorem commutator_halfCharge (c : V → ℤ) {Z Λ : Finset V} (hZ : Z ⊆ Λ) :
    ι Z (Φ Z) * chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => 0 ≤ c x) -
      chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => 0 ≤ c x) * ι Z (Φ Z) =
        -Complex.I • current ι Φ q c Z := by
  rw [current, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, ← neg_sub,
    commutator_chargeSum_inter h.quasiLocal.isLocalNet_localRange charge_mem
      (Quantum.Lattice.apply_mem_localRange Z (Φ Z)), neg_sub, filter_inter,
    inter_eq_right.2 hZ]

/-- The commutator of a term with the charge below the line inside a volume containing it. -/
theorem commutator_lowerCharge (c : V → ℤ) {Z Λ : Finset V} (hZ : Z ⊆ Λ) :
    ι Z (Φ Z) * chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => c x < 0) -
      chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => c x < 0) * ι Z (Φ Z) =
        Complex.I • current ι Φ q c Z := by
  have hsum : chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => c x < 0) =
      chargeSum (fun j => ι {j} (q j)) Λ -
        chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => 0 ≤ c x) := by
    rw [eq_sub_iff_add_eq, add_comm]
    simp only [chargeSum, ← not_le]
    exact sum_filter_add_sum_filter_not Λ _ _
  have hall : Commute (ι Z (Φ Z)) (chargeSum (fun j => ι {j} (q j)) Λ) :=
    (commute_chargeSum_of_not_crossing h.quasiLocal.isLocalNet_localRange charge_mem
      (Quantum.Lattice.apply_mem_localRange Z (Φ Z)) (h.conserve Z) (.inl hZ)).symm
  rw [hsum, mul_sub, sub_mul, hall.eq, sub_sub_sub_cancel_left, ← neg_sub,
    h.commutator_halfCharge c hZ, neg_smul, neg_neg]

/-- A family of terms in `Λ` containing all those with a site higher than `-K` acts as the
Hamiltonian of `Λ` on the currents through the horizontal line, for `r < K`. -/
theorem adCalc_sum_current {Λ : Finset V} {s : Finset (Finset V)} (hs : s ⊆ Λ.powerset) {K : ℤ}
    (hK : (r : ℤ) < K) (hnear : ∀ Z ∈ Λ.powerset, Φ Z ≠ 0 → (∃ x ∈ Z, -K < c₂ x) → Z ∈ s)
    (f : ℤ → ℂ) (W : Finset V) :
    adCalc s.card (∑ Z ∈ s, ι Z (Φ Z)) f (current ι Φ q c₂ W) =
      adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) f (current ι Φ q c₂ W) := by
  rw [h.quasiLocal.apply_volumeHamiltonian, ← sum_sdiff hs, add_comm]
  have hsum := h.aeval_fallPoly Λ.powerset
  rw [← sum_sdiff hs, add_comm] at hsum
  refine (adCalc_add_left (h.aeval_fallPoly s) hsum
    (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => h.commute i j)
    (Commute.sum_right _ _ _ fun Z hZ => ?_) f).symm
  obtain ⟨hZΛ, hZs⟩ := mem_sdiff.1 hZ
  by_cases hcross : Φ W = 0 ∨ (∀ x ∈ W, 0 ≤ c₂ x) ∨ ∀ x ∈ W, c₂ x < 0
  · rw [h.current_eq_zero c₂ hcross]; exact Commute.zero_left _
  push Not at hcross
  obtain ⟨hne, hneg, hpos⟩ := hcross
  by_cases hz : Φ Z = 0
  · rw [hz, map_zero]; exact Commute.zero_right _
  refine h.quasiLocal.isLocalNet_localRange.commute (disjoint_left.2 fun x hxW hxZ => hZs
    (hnear Z hZΛ hz ⟨x, hxZ, ?_⟩)) _ (h.current_mem c₂ W) _
    (Quantum.Lattice.apply_mem_localRange Z (Φ Z))
  have := abs_le.1 (abs_le_of_crossing c₂ (h.diam₂ W hne) hpos hneg x hxW)
  omega

/-- **The flux response of a volume in currents.** For a family `s` of terms in `Λ` that contains
all those with a site higher than `-K`, `r < K`, the response with the charges of the right half
and of the lower half of `Λ` is the sum over pairs in `X`, if `X` is higher than `-K` and the
other pairs commute. -/
theorem fluxResponse_eq_pairResponse {Λ X : Finset V} (hXΛ : X ⊆ Λ) {s : Finset (Finset V)}
    (hs : s ⊆ Λ.powerset) {K : ℤ} (hK : (r : ℤ) < K)
    (hnear : ∀ Z ∈ Λ.powerset, Φ Z ≠ 0 → (∃ x ∈ Z, -K < c₂ x) → Z ∈ s)
    (hX : ∀ x ∈ X, -K < c₂ x)
    (hfar : ∀ Z ∈ Λ.powerset, ∀ W ∈ Λ.powerset, Z ∉ X.powerset ∨ W ∉ X.powerset →
      Commute (current ι Φ q c₁ Z)
        (adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq (current ι Φ q c₂ W))) :
    fluxResponse s.card (∑ Z ∈ s, ι Z (Φ Z))
        (chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => 0 ≤ c₁ x))
        (chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => c₂ x < 0)) =
      pairResponse ι Φ q c₁ c₂ X Λ := by
  set F := fun W => adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) invSq
    (current ι Φ q c₂ W) with hFdef
  set Q₁ := chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => 0 ≤ c₁ x) with hQ₁
  set Q := chargeSum (fun j => ι {j} (q j)) (Λ.filter fun x => c₂ x < 0) with hQ
  have hx : (∑ Z ∈ s, ι Z (Φ Z)) * Q - Q * ∑ Z ∈ s, ι Z (Φ Z) =
      Complex.I • ∑ W ∈ s, current ι Φ q c₂ W := by
    rw [sum_mul, mul_sum, ← sum_sub_distrib, smul_sum]
    exact sum_congr rfl fun W hW => h.commutator_lowerCharge c₂ (mem_powerset.1 (hs hW))
  have hJ : Complex.I • (Q₁ * (∑ Z ∈ s, ι Z (Φ Z)) - (∑ Z ∈ s, ι Z (Φ Z)) * Q₁) =
      -∑ Z ∈ s, current ι Φ q c₁ Z := by
    rw [← neg_sub, smul_neg, sum_mul, mul_sum, ← sum_sub_distrib, smul_sum]
    refine congr_arg _ (sum_congr rfl fun Z hZ => ?_)
    rw [h.commutator_halfCharge c₁ (mem_powerset.1 (hs hZ)), smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
  have hF : adCalc s.card (∑ Z ∈ s, ι Z (Φ Z)) invSq (Complex.I • ∑ W ∈ s, current ι Φ q c₂ W) =
      Complex.I • ∑ W ∈ s, F W := by
    rw [map_smul, map_sum]
    exact congr_arg _ (sum_congr rfl fun W _ => h.adCalc_sum_current hs hK hnear invSq W)
  have hpair : ∀ Z ∈ Λ.powerset, ∀ W ∈ Λ.powerset, Z ∉ X.powerset ∨ W ∉ X.powerset →
      current ι Φ q c₁ Z * F W - F W * current ι Φ q c₁ Z = 0 := fun Z hZ W hW hne =>
    sub_eq_zero.2 (hfar Z hZ W hW hne).eq
  have hnot : ∀ Z ∈ X.powerset, Z ∉ s → ∀ c : V → ℤ, current ι Φ q c Z = 0 := by
    intro Z hZ hZs c
    rcases eq_or_ne (Φ Z) 0 with hz | hz
    · exact h.current_eq_zero c (.inl hz)
    · rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact h.current_eq_zero c (.inr (.inl (by simp)))
      · exact absurd (hnear Z (powerset_mono.2 hXΛ hZ) hz ⟨x, hx, hX x (mem_powerset.1 hZ hx)⟩) hZs
  rw [fluxResponse, hx, hF, hJ, pairResponse]
  have hrew : Complex.I • (∑ W ∈ s, F W) * -∑ Z ∈ s, current ι Φ q c₁ Z -
      -(∑ Z ∈ s, current ι Φ q c₁ Z) * Complex.I • ∑ W ∈ s, F W = Complex.I •
        ∑ Z ∈ s, ∑ W ∈ s, (current ι Φ q c₁ Z * F W - F W * current ι Φ q c₁ Z) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_neg, neg_mul, neg_sub_neg]
    congr 1
    rw [sum_mul_sum, sum_mul_sum, sum_comm (f := fun W Z => F W * current ι Φ q c₁ Z),
      ← sum_sub_distrib]
    exact sum_congr rfl fun Z _ => (sum_sub_distrib _ _).symm
  rw [hrew]
  refine congr_arg _ ?_
  -- shrink and grow to the pairs in `X`
  calc ∑ Z ∈ s, ∑ W ∈ s, (current ι Φ q c₁ Z * F W - F W * current ι Φ q c₁ Z)
      = ∑ Z ∈ s ∩ X.powerset, ∑ W ∈ s ∩ X.powerset,
          (current ι Φ q c₁ Z * F W - F W * current ι Φ q c₁ Z) := by
        refine (sum_subset inter_subset_left fun Z hZ hZ' => sum_eq_zero fun W hW =>
          hpair Z (hs hZ) W (hs hW) (.inl fun hm => hZ' (mem_inter.2 ⟨hZ, hm⟩))).symm.trans
          (sum_congr rfl fun Z hZ => ?_)
        exact (sum_subset inter_subset_left fun W hW hW' => hpair Z (hs (mem_inter.1 hZ).1) W
          (hs hW) (.inr fun hm => hW' (mem_inter.2 ⟨hW, hm⟩))).symm
    _ = ∑ Z ∈ X.powerset, ∑ W ∈ X.powerset,
          (current ι Φ q c₁ Z * F W - F W * current ι Φ q c₁ Z) := by
        refine (sum_congr rfl fun Z _ => ?_).trans (sum_subset inter_subset_right fun Z hZ hZ' =>
          sum_eq_zero fun W _ => ?_)
        · exact sum_subset inter_subset_right fun W hW hW' => by
            have h0 : F W = 0 := by
              rw [hFdef]; simp only
              rw [hnot W hW (fun hm => hW' (mem_inter.2 ⟨hm, hW⟩)) c₂, map_zero]
            simp [h0]
        · rw [hnot Z hZ (fun hm => hZ' (mem_inter.2 ⟨hm, hZ⟩)) c₁]; simp

end IsConservingSystem

end Quantum.CommutingProjector
