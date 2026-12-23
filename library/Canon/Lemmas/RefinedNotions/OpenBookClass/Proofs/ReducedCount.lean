/-
The signed count of the strips of a regular family, modulo two.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StretchedMap
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.StripNumbers
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedContinuation

/-!
# Signed counts of strips modulo two

The signed count of the strips of a regular family between two paths that are regular in low index
is the count modulo two, on a diagram whose domains have no infinite antichains.

## Main result

* `RefinedNotions.OpenBookClass.cast_signedStripCount`: the two counts.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set StatementNotions
open FurtherTheory.FloerNaturality RefinedNotions.SignedNaturality FurtherProofs.ContactClass
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Continuation (IsRegularMember)
open FloerAnalysis.Degeneration (familyPoints)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **The signed count of strips reduces to the count modulo two** for a regular family between
paths that are regular in low index, on a diagram with a domain antichain. -/
theorem cast_signedStripCount [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold}
    {D : AnalyticDiagram X.orientation} {s : X.SpinClass} (hd : 0 < D.genus + 1 - 1)
    (hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators s))
    {J J' : D.StructurePath} (hJ : (data D hd).IsPath J)
    (hr : IsLowRegular (D := pointed D hd) 3 (D.spinGenerators s) J)
    (hr' : IsLowRegular (D := pointed D hd) 3 (D.spinGenerators s) J') {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ
      J J' T K) (hreg : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K)
    (o : D.Orientations) (x y : D.spinGenerators s) :
    (signedStripCount D.basepoint o J K T x.1 y.1 0 : ZMod 2) =
      continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1.1 y.1.1 0 := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨N, hjoin, hN, hNK⟩ := exists_isPathJoining_abs_of_isStripFamily (data D hd) hK
  have hKN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = (fun s t => N t s) s t := fun s hs t =>
    (hNK s hs t).symm
  have hm : ∀ (x y : D.Generator) (φ : WhitneyClass _ _ x.1 y.1),
      ∀ u ∈ familyPoints (D := pointed D hd) N x y φ,
        IsRegularMember 3 N (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u :=
    fun x y φ u hu => IsTransverseStrip.isRegularMember (data D hd) hp hp' hjoin hN hu
      (IsTransverseStrip.congr (hreg.1 x.1 x.2 y.1 y.2 φ u
        ((continuationModuli_congr hKN φ).symm ▸ hu)) hKN)
  have H : IsLowRegularJoining (data D hd) 3 (D.spinGenerators s) N J J' (|T| + 1) :=
    ⟨hjoin, hN, hr, hr', fun x _ y _ φ _ _ _ u hu _ => hm x y φ u hu⟩
  have hstrip : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric
      univ J J' T fun s t => N t s := ⟨hjoin.isAlmostComplexFamily, fun s hs t => by
      rw [← hKN s hs t]
      exact hK.2 s hs t⟩
  have hfin := (H.mapInputs rfl (0 : Fin 1) hp hp' (isClassClosed_spinGenerators hd s) hanti).finite
    x.1 x.2 y.1 y.2 0
  have : Finite (DiscLevels.Counted (fun a b (t : Degeneration.Point
      (familyPoints (D := pointed D hd) N) a b) => t.1.1) D.basepoint x.1 y.1 0) :=
    @Finite.of_surjective _ _ hfin (fun t => ⟨⟨t.1.1, ⟨t.1.2.1, t.1.2.2.1⟩⟩, t.2⟩)
      fun t => ⟨⟨⟨t.1.1, ⟨t.1.2.1, t.1.2.2, x.2⟩⟩, t.2⟩, rfl⟩
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := data D hd) o
  obtain ⟨F, hF⟩ := FloerAnalysis.Orientation.exists_framedTori (pointed D hd).isCurveFamily_lower
    (pointed D hd).isCurveFamily_upper (pointed D hd).crosses (pointed D hd).contMDiff_lower
    (pointed D hd).contMDiff_upper
  have hS := FarFloer.Signs.Degeneration.isStraightJoining_of_family (data D hd) hjoin hN
  refine (congrArg Int.cast ((signedStripCount_congr hKN hK.1 hjoin.isAlmostComplexFamily x.1 y.1
    0).trans (signedStripCount_eq_memberCount hd hJ hjoin hN hstrip hõ hm x y 0))).trans
      ((cast_weightCount this fun t => ?_).trans ?_)
  · obtain ⟨r, hr, hb⟩ := exists_isMemberRep_point hF hS hjoin hN hp hp' t (hm _ _ _ _ t.2.2)
    exact FarFloer.Signs.memberSign_eq_one_or (isTamedPath_complexPath (pointed D hd)) hF
      hS.toIsTamedJoining hr (by simpa using hb)
  · refine (FloerTheory.ContinuationEdge.continuationCount_eq_pointCount' D hd N x.1 y.1 0).symm.trans
      ?_
    unfold continuationCount
    simp only [continuationModuli_congr hKN]

end RefinedNotions.OpenBookClass
