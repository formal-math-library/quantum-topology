/-
Circles and a short step of them form a perfect triple.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SameTriples

/-!
# Perfect triples of short steps

In the model of a short step the product with the top of the step takes hat tops to hat tops, and
perfect triples depend on the circles alone.

## Main results

* `RefinedNotions.SignedNaturality.IsWitnessedStep.isPerfectTriple`: circles and a short step of them.
-/

open Set Function HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (exists_hasProductDegree)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram}

/-- **Circles and a short step of them** form a perfect triple. -/
theorem IsWitnessedStep.isPerfectTriple (hk : E.k = 1) {a c c' : Fin E.d → Circle → E.Surface}
    (h : IsWitnessedStep E a c c') (hj : MOV.SystemsJoined (range E.w) a c) :
    IsPerfectTriple E a c c' := by
  obtain ⟨δ, hδ, hp⟩ := exists_hasProductDegree
  let m : Fin E.k := ⟨0, hk ▸ one_pos⟩
  obtain ⟨b, hF, hB, e, e0, e1, hM⟩ := h.exists_isMoveModel hδ hk hj m
  obtain ⟨Δ⟩ := hF.multi.nonempty_multiAnalyticData
  obtain ⟨J, θ, θ', θ'', hJ, hθ, hθ', hd, hd'⟩ := hM Δ
  have h01 := hJ.path 0 1 (by decide)
  have h12 := hJ.path 1 2 (by decide)
  have h02 := hJ.path 0 2 (by decide)
  have hσ := isLawful_twist_absoluteRule (D := hF.multi) 1 m
  rw [SignRule.twist_one] at hσ
  obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide) h01 h12 h02
  have key := (isPerfectTriple_iff hδ hp hF hB m h01 h12 h02 hK).2 (hJ.isPerfect hσ hB hθ hθ' hK hp
    hd hd' (exists_isFreeTop_half hδ hk (hB.isAdmissible.pair (by decide)) (hB.joined 0 2) h02))
  exact key.of_range_eq h.lower h.left h.right e.symm e0.symm e1.symm

end RefinedNotions.SignedNaturality
