import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionHump

/-!
# A zigzag multiplies the integral by that of the hump

If Morse deformations keep the integral, then in every monotone window of Morse curves some
insertion of two critical points multiplies the integral at that component by the integral of the
hump.
-/

noncomputable section

open Set

namespace Canon.Kontsevich

open FiniteType
open UnframedCircleSeries (connectSumAt mk)

variable {n : ℕ}

/-- Some zigzag in a monotone window multiplies the integral by that of the hump. -/
theorem exists_zigzag_factor
    (hD₁ : ∀ γ γ' : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3), MorseDeformation γ γ' →
      ∀ Z : ∀ m, ChordSpace ℂ Skeleton.circle m, HasIntegral γ Z → HasIntegral γ' Z)
    (hD : ∀ γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), MorseDeformation γ γ' →
      ∀ Z, HasIntegral γ Z → HasIntegral γ' Z)
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (a b : ℝ) (J : Set ℝ)
    (hγ : IsMorseCurves γ) (hW : IsWindow γ i a b J)
    (hslope : ∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) :
    ∃ G, IsWindowHeight γ i a b J G ∧ IsMorseCurves (replaceHeight γ i G) ∧
      {s ∈ Icc a b | deriv G s = 0}.ncard = 2 ∧
      ∀ Z H, hump.IsKontsevichIntegral H → HasIntegral γ Z →
        HasIntegral (replaceHeight γ i G) (connectSumAt (.inl i) (mk H) Z) := by
  obtain ⟨D, k, hk₁, hk₂⟩ := exists_insertionData hγ hW hslope
  obtain ⟨hG, hM, hcard⟩ := D.newHeight_in_window hW hk₁ hk₂
  have hnone : {s ∈ Icc a b | deriv (height ∘ γ i) s = 0} = ∅ :=
    eq_empty_of_forall_notMem fun s hs => hslope s hs.1 hs.2
  rw [hnone, ncard_empty, add_zero] at hcard
  refine ⟨D.newHeight, hG, hM, hcard, fun Z H hH hZ => ?_⟩
  obtain ⟨a₁, b₁, h⟩ := D.exists_isZigzagWindow
  obtain ⟨D₀, a₀, b₀, hσ, h₀, hX⟩ := exists_hump_windowTerm hD₁ D.sign hH
  obtain ⟨Z', hZ'⟩ := hM.exists_hasIntegral
  have he := D.eq_connectSumAt hD h.left h.le h.right h.char hZ hZ'
    (InsertionData.IsWindowTerm.of_sign_eq D hX h h₀ hσ.symm)
  rwa [← he]

end Canon.Kontsevich
