/-
The pairs of currents through two perpendicular lines that do not commute.
-/
import Canon.Lemmas.Quantum.CommutingProjector.CrossingTerms
import Canon.Lemmas.Quantum.CommutingProjector.Setting
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Only the currents at the origin interact

In a conserving system of commuting projections the response of a current, averaged in time or
through the commutator with the Hamiltonian, is strictly local in every volume.  So the commutator
of the responses of currents through two perpendicular lines vanishes unless both are at the
origin, and a series over such pairs is a finite sum.

* `IsConservingSystem.commute_smearedEvolution_current`,
  `IsConservingSystem.commute_current_adCalc`: only the origin.
* `IsConservingSystem.hasSum_of_eq_zero`: the series.
-/

open Finset CommutingProjector LatticeDynamics MeasureTheory
open Quantum.Lattice (VolumeOp IsQuasiLocalAlgebra localRange volumeHamiltonian)

namespace Quantum.CommutingProjector.IsConservingSystem

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {q : ∀ j : V, VolumeOp d {j}} {c₁ c₂ : V → ℤ} {r : ℕ}
  (h : IsConservingSystem ι Φ q c₁ c₂ r)
include h

/-- A volume within `r` of `Z` that contains it and the terms meeting it. -/
theorem exists_nearby (Z : Finset V) :
    ∃ N, Z ⊆ N ∧ (∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) ∧
      ∀ u ∈ N, ∃ z ∈ Z, |c₁ u - c₁ z| ≤ r ∧ |c₂ u - c₂ z| ≤ r :=
  IsQuasiLocalAlgebra.exists_nearby h.range c₁ c₂ (Int.natCast_nonneg r)
    (fun Y hY x hx y hy => ⟨h.diam₁ Y hY x hx y hy, h.diam₂ Y hY x hx y hy⟩) Z

/-- Elements within `r` of two terms commute, unless a current vanishes or both terms are at the
origin. -/
theorem commute_of_current {Z W N M : Finset V} {a b : A}
    (hN : ∀ u ∈ N, ∃ z ∈ Z, |c₁ u - c₁ z| ≤ r ∧ |c₂ u - c₂ z| ≤ r)
    (hM : ∀ u ∈ M, ∃ w ∈ W, |c₁ u - c₁ w| ≤ r ∧ |c₂ u - c₂ w| ≤ r)
    (ha : a ∈ localRange ι N) (hb : b ∈ localRange ι M)
    (ha0 : current ι Φ q c₁ Z = 0 → a = 0) (hb0 : current ι Φ q c₂ W = 0 → b = 0)
    (hfar : ¬ (Z ⊆ h.box (5 * r) ∧ W ⊆ h.box (5 * r))) : Commute a b := by
  by_cases hZ : current ι Φ q c₁ Z = 0
  · rw [ha0 hZ]; exact Commute.zero_left _
  by_cases hW : current ι Φ q c₂ W = 0
  · rw [hb0 hW]; exact Commute.zero_right _
  have hc : ∀ {c : V → ℤ} {Z : Finset V}, current ι Φ q c Z ≠ 0 →
      Φ Z ≠ 0 ∧ (∃ x ∈ Z, 0 ≤ c x) ∧ ∃ x ∈ Z, c x < 0 := by
    intro c Z hne
    refine ⟨fun h0 => hne (h.current_eq_zero c (.inl h0)), ?_, ?_⟩
    · by_contra h'
      push Not at h'
      exact hne (h.current_eq_zero c (.inr (.inr h')))
    · by_contra h'
      push Not at h'
      exact hne (h.current_eq_zero c (.inr (.inl h')))
  obtain ⟨hZ0, hZc⟩ := hc hZ
  obtain ⟨hW0, hWc⟩ := hc hW
  refine commute_of_crossing h.quasiLocal.isLocalNet_localRange c₁ c₂ (Int.natCast_nonneg r)
    (h.diam₁ Z hZ0) (h.diam₂ Z hZ0) (h.diam₁ W hW0) (h.diam₂ W hW0) hZc hWc hN hM ?_ ha hb
  exact fun h' => hfar ⟨fun x hx => h.box_mono (by omega) (h.mem_box.2 (h'.1 x hx)),
    fun x hx => h.box_mono (by omega) (h.mem_box.2 (h'.2 x hx))⟩

/-- The Hamiltonian of a volume acts on an element of `Z` as the sum of its terms inside a
volume that holds the terms meeting `Z`. -/
theorem sum_terms_commute {Z N Λ : Finset V}
    (hN : ∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) {a : A} (ha : a ∈ localRange ι Z) :
    ∀ Y ∈ Λ.powerset, Y ∉ Λ.powerset ∩ N.powerset → Commute (ι Y (Φ Y)) a := by
  intro Y hY hY'
  by_cases hd : Disjoint Y Z
  · exact h.quasiLocal.isLocalNet_localRange.commute hd _
      (Quantum.Lattice.apply_mem_localRange _ _) _ ha
  · rw [hN Y hd fun h' => hY' (mem_inter.2 ⟨hY, mem_powerset.2 h'⟩), map_zero]
    exact Commute.zero_left _

/-- In any volume the averaged evolution of an element of `Z` lives in a volume that contains `Z`
and the terms meeting it. -/
theorem smearedEvolution_mem_localRange {Z Λ N : Finset V} (hZN : Z ⊆ N)
    (hN : ∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) {W₀ : ℝ → ℝ}
    (hW₀ : Integrable W₀) {a : A} (ha : a ∈ localRange ι Z) :
    smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) a ∈ localRange ι N := by
  have hev : ∀ t, heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a =
      heisenberg (∑ Y ∈ Λ.powerset ∩ N.powerset, ι Y (Φ Y)) t a := fun t => by
    rw [h.quasiLocal.apply_volumeHamiltonian]
    exact heisenberg_sum_eq_of_commute h.commute inter_subset_left (h.sum_terms_commute hN ha) t
  simp only [smearedEvolution, hev]
  exact LatticeDynamics.smearedEvolution_mem (h.quasiLocal.isLocalNet_localRange.isClosed N) hW₀
    (Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A)
      fun Y _ => (h.isStarProjection_term Y).isSelfAdjoint)
    (sum_mem fun Y hY => h.quasiLocal.monotone_localRange (mem_powerset.1 (mem_inter.1 hY).2)
      (Quantum.Lattice.apply_mem_localRange _ _)) (h.quasiLocal.monotone_localRange hZN ha)

/-- In any volume a function acts on an element of `Z`, through the commutator with the
Hamiltonian, into a volume that contains `Z` and the terms meeting it. -/
theorem adCalc_mem_localRange {Z Λ N : Finset V} (hZN : Z ⊆ N)
    (hN : ∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) (f : ℤ → ℂ) {a : A}
    (ha : a ∈ localRange ι Z) :
    adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) f a ∈ localRange ι N := by
  rw [h.quasiLocal.apply_volumeHamiltonian, adCalc_sum_eq_of_commute
    (fun X _ => (h.isStarProjection_term X).isIdempotentElem) (fun X _ Y _ => h.commute X Y)
    (inter_subset_left (s₂ := N.powerset)) (h.sum_terms_commute hN ha) f]
  exact adCalc_mem_starSubalgebra (sum_mem fun Y hY => h.quasiLocal.monotone_localRange
    (mem_powerset.1 (mem_inter.1 hY).2) (Quantum.Lattice.apply_mem_localRange _ _))
    (h.quasiLocal.monotone_localRange hZN ha) _ f

/-- The averaged evolutions of currents through the two lines commute away from the origin, in
any volumes. -/
theorem commute_smearedEvolution_current {Z W : Finset V} (Λ Λ' : Finset V) {W₀ : ℝ → ℝ}
    (hW₀ : Integrable W₀) (hfar : ¬ (Z ⊆ h.box (5 * r) ∧ W ⊆ h.box (5 * r))) :
    Commute (smearedEvolution W₀ (ι Λ (volumeHamiltonian Φ Λ)) (current ι Φ q c₁ Z))
      (smearedEvolution W₀ (ι Λ' (volumeHamiltonian Φ Λ')) (current ι Φ q c₂ W)) := by
  obtain ⟨N, hZN, hN, hNr⟩ := h.exists_nearby Z
  obtain ⟨M, hWM, hM, hMr⟩ := h.exists_nearby W
  exact h.commute_of_current hNr hMr
    (h.smearedEvolution_mem_localRange hZN hN hW₀ (h.current_mem c₁ Z))
    (h.smearedEvolution_mem_localRange hWM hM hW₀ (h.current_mem c₂ W))
    (fun h0 => by simp [h0, smearedEvolution, heisenberg])
    (fun h0 => by simp [h0, smearedEvolution, heisenberg]) hfar

/-- A current commutes with the action of a function, in any volume, on a current through the
other line, away from the origin. -/
theorem commute_current_adCalc {Z W : Finset V} (Λ : Finset V) (f : ℤ → ℂ)
    (hfar : ¬ (Z ⊆ h.box (5 * r) ∧ W ⊆ h.box (5 * r))) :
    Commute (current ι Φ q c₁ Z)
      (adCalc Λ.powerset.card (ι Λ (volumeHamiltonian Φ Λ)) f (current ι Φ q c₂ W)) := by
  obtain ⟨N, hZN, -, hNr⟩ := h.exists_nearby Z
  obtain ⟨M, hWM, hM, hMr⟩ := h.exists_nearby W
  exact h.commute_of_current hNr hMr
    (h.quasiLocal.monotone_localRange hZN (h.current_mem c₁ Z))
    (h.adCalc_mem_localRange hWM hM f (h.current_mem c₂ W)) id
    (fun h0 => by rw [h0, map_zero]) hfar

/-- **The series.** A family over pairs of finite sets that vanishes unless both lie in the box
of radius `5 r` is a finite sum, absolutely summable. -/
theorem hasSum_of_eq_zero {E : Type*} [NormedAddCommGroup E] {F : Finset V × Finset V → E}
    (hF : ∀ Z W, ¬ (Z ⊆ h.box (5 * r) ∧ W ⊆ h.box (5 * r)) → F (Z, W) = 0) :
    (Summable fun p => ‖F p‖) ∧
      HasSum F (∑ p ∈ (h.box (5 * r)).powerset ×ˢ (h.box (5 * r)).powerset, F p) := by
  have h0 : ∀ p ∉ (h.box (5 * r)).powerset ×ˢ (h.box (5 * r)).powerset, F p = 0 := fun p hp =>
    hF p.1 p.2 fun hp' => hp (mem_product.2 ⟨mem_powerset.2 hp'.1, mem_powerset.2 hp'.2⟩)
  exact ⟨summable_of_ne_finset_zero fun p hp => by rw [h0 p hp, norm_zero],
    hasSum_sum_of_ne_finset_zero h0⟩

end Quantum.CommutingProjector.IsConservingSystem
