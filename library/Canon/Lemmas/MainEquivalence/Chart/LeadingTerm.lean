import Canon.Lemmas.MainEquivalence.Chart.Grading
import Canon.Lemmas.MainEquivalence.Chart.Raising

/-!
# Words of exponentials to first order in the weights

The product of exponentials of vertical derivations of positive weights is the sum of these
derivations up to terms of higher weight.
-/

noncomputable section

open HopfAlgebra (AffineTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} {e : Module.End k P}

theorem mem_raising_of_mem_weightDerivations {w : ℤ} {η : Module.End k P}
    (hη : η ∈ weightDerivations P e w) : η ∈ e.raising w :=
  Module.End.mem_raising_of_commutator hη.2

/-- Multiples by functions on the base have the same weight. -/
theorem smul_mem_weightDerivations (he : e ∈ verticalDerivations P) (b : B) {w : ℤ}
    {η : Module.End k P} (hη : η ∈ weightDerivations P e w) :
    algebraMap B P b • η ∈ weightDerivations P e w := by
  have h : algebraMap B P b • η ∈ verticalDerivations P := by
    have := hη.1.smul b
    rwa [smul_zero] at this
  have he' (a : P) : e (algebraMap B P b * a) = algebraMap B P b * e a := by
    rw [he.leibniz, he.apply_algebraMap]
    simp
  refine ⟨h, fun a ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, he', ← mul_sub, hη.2, mul_smul_comm]

variable [CharZero k]

/-- **The leading term of a word of exponentials.** -/
theorem expWord_sub_mem_raising (he : e ∈ verticalDerivations P) {r : ℤ} (hr : 1 ≤ r)
    {L : List (B × nilpotentDerivations P)}
    (hL : ∀ p ∈ L, p.1 = 0 ∨ ∃ w ≥ r, p.2.1 ∈ weightDerivations P e w) :
    (L.map fun p ↦ algebraMap B P p.1 • p.2.1).sum ∈ e.raising r ∧
      (expWord L).toAlgHom.toLinearMap - 1 - (L.map fun p ↦ algebraMap B P p.1 • p.2.1).sum ∈
        e.raising (r + 1) := by
  induction L with
  | nil => exact ⟨zero_mem _, by
      rw [List.map_nil, List.sum_nil, sub_zero]
      exact sub_self (1 : Module.End k P) ▸ zero_mem _⟩
  | cons p L ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    set S := (L.map fun p ↦ algebraMap B P p.1 • p.2.1).sum
    have h₁ : (scale p.1 p.2).1 ∈ e.raising r := by
      show algebraMap B P p.1 • p.2.1 ∈ _
      obtain h | ⟨w, hw, h⟩ := hL p List.mem_cons_self
      · rw [h, map_zero, zero_smul]
        exact zero_mem _
      · exact Module.End.raising_anti hw
          (mem_raising_of_mem_weightDerivations (smul_mem_weightDerivations he _ h))
    have h₂ := Module.End.locExp_sub_one_sub_mem_raising (by omega) h₁ (scale p.1 p.2).2.2
    have h₃ : (expWord (p :: L)).toAlgHom.toLinearMap =
      Module.End.locExp _ (scale p.1 p.2).2.2 * (expWord L).toAlgHom.toLinearMap := rfl
    rw [List.map_cons, List.sum_cons, h₃]
    change algebraMap B P p.1 • p.2.1 ∈ _ at h₁
    refine ⟨add_mem h₁ ih₁, ?_⟩
    set X := Module.End.locExp _ (scale p.1 p.2).2.2
    set Y := (expWord L).toAlgHom.toLinearMap
    have h₄ : Y - 1 ∈ e.raising r := by
      rw [← sub_add_cancel (Y - 1) S]
      exact add_mem (Module.End.raising_anti (by omega) ih₂) ih₁
    have h₅ : X - 1 ∈ e.raising r := by
      rw [← sub_add_cancel (X - 1) (scale p.1 p.2).1]
      exact add_mem (Module.End.raising_anti (by omega) h₂) h₁
    have h₆ {A : Type u} [Ring A] (x y s t : A) :
        x * y - 1 - (s + t) = (x - 1 - s) + (y - 1 - t) + (x - 1) * (y - 1) := by
      noncomm_ring
    rw [h₆ X Y (algebraMap B P p.1 • p.2.1) S]
    exact add_mem (add_mem (Module.End.raising_anti (by omega) h₂) ih₂)
      (Module.End.raising_anti (by omega) (Module.End.mul_mem_raising h₅ h₄))

end SatakeTheory.CoarseFunctor
