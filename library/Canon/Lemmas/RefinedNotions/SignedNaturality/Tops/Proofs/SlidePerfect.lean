/-
Circles and a handleslide of them form a perfect triple.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PerfectTriples
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SlideModels

/-!
# Perfect triples of handleslides

In the model of a handleslide the product with the top of the old and the new circles takes the hat
tops of the circles before them to each other.

## Main results

* `RefinedNotions.SignedNaturality.exists_isPerfectTriple_slide`: circles and a handleslide of them.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (exists_hasProductDegree)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Circles and a handleslide of them** form a perfect triple, up to isotopy. -/
theorem exists_isPerfectTriple_slide [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} (hk : E.k = 1)
    {v c c' : Fin E.d → Circle → E.Surface} (h : IsJoinedPair E v c) (h' : IsJoinedPair E v c')
    (hs : IsSmoothHandleslide (range E.w) c c') :
    ∃ (b : Fin 4 → Fin E.d → Circle → E.Surface) (hA : AreFamilies E b), IsBlock hA.multi ∧
      IsSmoothCircleIsotopy (range E.w) v (b 0) ∧ IsSmoothCircleIsotopy (range E.w) c (b 1) ∧
      IsSmoothCircleIsotopy (range E.w) c' (b 2) ∧ IsPerfectTriple E (b 0) (b 1) (b 2) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_hasProductDegree
  let m : Fin E.k := ⟨0, by omega⟩
  obtain ⟨b, hA, hB, i₀, i₁, i₂, hM⟩ := exists_isMoveModel_of_handleslide hk hδ hδ' h h' hs m
  obtain ⟨Δ⟩ := hA.multi.nonempty_multiAnalyticData
  obtain ⟨J, θ, θ', θ'', M, hθ, hθ', hd, hd'⟩ := hM Δ
  have h₀₁ := M.path 0 1 (by decide)
  have h₁₂ := M.path 1 2 (by decide)
  have h₀₂ := M.path 0 2 (by decide)
  obtain ⟨K, hK⟩ := exists_regularFamily h₀₁ h₁₂ h₀₂
  have hσ := isLawful_twist_absoluteRule (D := hA.multi) 1 m
  rw [SignRule.twist_one] at hσ
  have hadm := hB.isAdmissible.pair (i := 0) (j := 2) (by decide)
  exact ⟨b, hA, hB, i₀, i₁, i₂, (isPerfectTriple_iff hδ hδ' hA hB m h₀₁ h₁₂ h₀₂ hK).2
    (M.isPerfect hσ hB hθ hθ' hK hδ' hd hd'
      (exists_isFreeTop_half hδ hk hadm (hB.joined 0 2) h₀₂))⟩

end RefinedNotions.SignedNaturality
