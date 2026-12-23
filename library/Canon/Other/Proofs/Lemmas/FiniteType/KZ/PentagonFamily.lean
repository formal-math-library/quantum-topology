import Canon.Other.Proofs.FiniteType.HorizontalChord
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.FiveTermChart
import Mathlib.Tactic.NoncommRing

/-!
# The five-term family of four strands

Four strands with chords `Tᵢⱼ` subject to the infinitesimal braid relations give five elements
`T₀₁, T₀₁ + T₀₂ + T₁₂, T₁₂, T₁₂ + T₁₃ + T₂₃, T₂₃` with the five-term relations. As the associator
ignores central shifts and is inverted by exchanging its arguments, the cyclic relation for these
five is the pentagon relation.
-/

noncomputable section

namespace Canon.IsInfinitesimalBraidFamily

open NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {I : Submodule ℂ 𝔸}
  {T : Fin 4 → Fin 4 → 𝔸}

/-- Four strands give a five-term family. -/
theorem isFiveTermFamily (hT : IsInfinitesimalBraidFamily T) (hI : ∀ i j, T i j ∈ I) :
    IsFiveTermFamily I (T 0 1) (T 0 1 + T 0 2 + T 1 2) (T 1 2) (T 1 2 + T 1 3 + T 2 3) (T 2 3) := by
  have h₁ : Commute (T 0 1) (T 0 2 + T 1 2) := hT.fourTerm (by decide) (by decide) (by decide)
  have h₂ : Commute (T 1 2) (T 0 1 + T 0 2) := by
    have := hT.fourTerm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    rwa [hT.symm 1 0, hT.symm 2 0] at this
  have h₃ : Commute (T 1 2) (T 1 3 + T 2 3) := hT.fourTerm (by decide) (by decide) (by decide)
  have h₄ : Commute (T 2 3) (T 1 2 + T 1 3) := by
    have := hT.fourTerm (i := 2) (j := 3) (k := 1) (by decide) (by decide) (by decide)
    rwa [hT.symm 2 1, hT.symm 3 1] at this
  have h₅ : Commute (T 2 3) (T 0 1) :=
    hT.disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₆ : Commute (T 0 2) (T 1 3) :=
    hT.disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hI 0 1, I.add_mem (I.add_mem (hI 0 1) (hI 0 2)) (hI 1 2), hI 1 2,
    I.add_mem (I.add_mem (hI 1 2) (hI 1 3)) (hI 2 3), hI 2 3, ?_, ?_, ?_, ?_, h₅, ?_⟩
  · rw [add_assoc]
    exact (Commute.refl _).add_right h₁
  · exact (h₂.add_right (Commute.refl _)).symm
  · rw [add_assoc]
    exact (Commute.refl _).add_right h₃
  · exact (h₄.add_right (Commute.refl _)).symm
  · have key : ∀ x y z u w : 𝔸,
        (x * y - y * x) + ((x + z + y) * (y + u + w) - (y + u + w) * (x + z + y)) +
        (y * w - w * y) + ((y + u + w) * x - x * (y + u + w)) +
        (w * (x + z + y) - (x + z + y) * w) =
        ((x + z) * y - y * (x + z)) + (y * (u + w) - (u + w) * y) + (z * u - u * z) +
          (w * x - x * w) := fun x y z u w => by noncomm_ring
    rw [key, h₂.eq, h₃.eq, h₆.eq, h₅.eq]
    simp

/-- The cyclic relation of the five-term family of four strands is the pentagon relation of the
associator. -/
theorem phi_pentagon_of_five_cycle [CompleteSpace 𝔸] {n : ℕ} (h : IsNilpotentSpace I n)
    (hT : IsInfinitesimalBraidFamily T) (hI : ∀ i j, T i j ∈ I)
    (h5 : phi (T 2 3) (T 0 1 + T 0 2 + T 1 2) * phi (T 1 2 + T 1 3 + T 2 3) (T 0 1) *
      phi (T 1 2) (T 2 3) * phi (T 0 1 + T 0 2 + T 1 2) (T 1 2 + T 1 3 + T 2 3) *
      phi (T 0 1) (T 1 2) = 1) :
    phi (T 0 1) (T 1 2 + T 1 3) * phi (T 0 2 + T 1 2) (T 2 3) =
      phi (T 1 2) (T 2 3) * phi (T 0 1 + T 0 2) (T 1 3 + T 2 3) * phi (T 0 1) (T 1 2) := by
  have hF := hT.isFiveTermFamily hI
  have e₁ : phi (T 2 3) (T 0 1 + T 0 2 + T 1 2) = phi (T 2 3) (T 0 2 + T 1 2) := by
    rw [show T 0 1 + T 0 2 + T 1 2 = T 0 2 + T 1 2 + T 0 1 by abel]
    simpa using phi_add_central h (hI 2 3) (I.add_mem (hI 0 2) (hI 1 2)) I.zero_mem (hI 0 1)
      (Commute.zero_left _) (Commute.zero_left _) hF.comm_ea.symm
      (hT.fourTerm (by decide) (by decide) (by decide)) (Commute.zero_left _)
  have e₂ : phi (T 1 2 + T 1 3 + T 2 3) (T 0 1) = phi (T 1 2 + T 1 3) (T 0 1) := by
    have hc := hT.fourTerm (i := 2) (j := 3) (k := 1) (by decide) (by decide) (by decide)
    rw [hT.symm 2 1, hT.symm 3 1] at hc
    simpa using phi_add_central h (I.add_mem (hI 1 2) (hI 1 3)) (hI 0 1) (hI 2 3) I.zero_mem
      hc hF.comm_ea (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_right _)
  have e₃ : phi (T 0 1 + T 0 2 + T 1 2) (T 1 2 + T 1 3 + T 2 3) =
      phi (T 0 1 + T 0 2) (T 1 3 + T 2 3) := by
    have hc := hT.fourTerm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    rw [hT.symm 1 0, hT.symm 2 0] at hc
    have hc' : Commute (T 1 2) (T 1 3 + T 2 3) := hT.fourTerm (by decide) (by decide) (by decide)
    rw [show T 1 2 + T 1 3 + T 2 3 = T 1 3 + T 2 3 + T 1 2 by abel]
    exact phi_add_central h (I.add_mem (hI 0 1) (hI 0 2)) (I.add_mem (hI 1 3) (hI 2 3)) (hI 1 2)
      (hI 1 2) hc hc' hc hc' (Commute.refl _)
  rw [e₁, e₂, e₃] at h5
  simp only [mul_assoc] at h5 ⊢
  have s₁ := phi_swap_mul_phi h (hI 2 3) (I.add_mem (hI 0 2) (hI 1 2))
  have s₂ := phi_swap_mul_phi h (I.add_mem (hI 1 2) (hI 1 3)) (hI 0 1)
  replace h5 := congrArg (fun x => phi (T 0 2 + T 1 2) (T 2 3) * x) h5
  rw [← mul_assoc, s₁, one_mul, mul_one] at h5
  replace h5 := congrArg (fun x => phi (T 0 1) (T 1 2 + T 1 3) * x) h5
  rw [← mul_assoc, s₂, one_mul] at h5
  exact h5.symm

end Canon.IsInfinitesimalBraidFamily
