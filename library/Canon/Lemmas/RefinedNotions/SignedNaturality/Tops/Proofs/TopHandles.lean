/-
Integral top generators after stabilisation.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.HatSettings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.NeckProducts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SurfaceTops

/-!
# Integral top generators after stabilisation

If an admissible diagram has an integral top, then so has a diagram on the surface sewn to a torus:
the old circles, with one coordinate circle of the torus more in each family.

## Main results

* `RefinedNotions.SignedNaturality.HasIntegralTop.exists_modelDiagram`.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Manifold3
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove HasTopProduct
open FurtherProofs.NeckTriangles
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped NNReal ENNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Integral tops after stabilisation** of the outer pair of a triple. -/
theorem HasIntegralTop.exists_modelDiagram_triple {D : MultiDiagram 3} {m : Fin D.k} (hk : D.k = 1)
    (hD : D.IsAdmissible) (hT : FurtherTheory.FloerNaturality.IsBlock D {1, 2})
    (ht : HasIntegralTop (D.pair 0 2 (by decide)) m) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleSet (D.curve 0) ∪ circleSet (D.curve 2) ∪
        range D.w)),
      (modelDiagram (D.pair 0 2 (by decide)) c hc hdis).IsAdmissible ∧
        HasIntegralTop (modelDiagram (D.pair 0 2 (by decide)) c hc hdis) m := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData D
  obtain ⟨R, hR⟩ := exists_regularPath Δ (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨θ, hθ⟩ := ht.hasHatTop_of_isRegularPath hk
    (isDiscSetting_hat hD (isClassClosed_torsionGenerators m _)) hR
  -- a long neck
  obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion hk m hT hD
  obtain ⟨P, hP⟩ := exists_regularPath Δ (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨T, J, K, S, B, C, O, hT, -, rfl, -, hev⟩ := exists_thinNecks Δ hk hN hN' hP hR
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ', J', K', Θ, h, hd, hs⟩ := hev.exists
  obtain ⟨R', hR', hc'⟩ := ((frequently_isRegularPath Δ' (by decide) (h.path 0 2 (by decide)))
    |>.and_eventually (eventually_hasCountsAbove_torsion h hd hT hk hρ hN' (by decide))).exists
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing (i := 0) (by decide)
  obtain ⟨τ, hτ⟩ := hT.exists_isCrossingDegree_of_lt (i := 0) (j := 2) (by decide)
  have htop := hasIntegralTop_of_isRegularPath hR' ⟨_,
    hc'.isHatTop_of_eq hT.hasOldDiscs hk (by decide) hτ hr hθ hr'⟩
  clear hc' hd h hr hr' hR'
  obtain ⟨a, q, p, h0, h1, hq, rfl⟩ := hT.exists_eq
  exact ⟨c, hc, disjoint_pair hdis (by decide), (isAdmissible_modelMultiDiagram hc hdis _ hD
    (isAdmissible_thinDiagram h0 h1 hq)).pair (i := 0) (j := 2) (by decide), htop⟩

/-- **Integral tops after stabilisation.** -/
theorem HasIntegralTop.exists_modelDiagram {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1)
    (hE : E.IsAdmissible) (ht : HasIntegralTop E m) :
    ∃ (c : BoundaryCoordinates E.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleSet E.lower ∪ circleSet E.upper ∪ range E.w)),
      (modelDiagram E c hc hdis).IsAdmissible ∧ HasIntegralTop (modelDiagram E c hc hdis) m :=
  exists_modelDiagram_of_triple (fun hk hD hT ht => ht.exists_modelDiagram_triple hk hD hT) hk hE ht

end RefinedNotions.SignedNaturality
