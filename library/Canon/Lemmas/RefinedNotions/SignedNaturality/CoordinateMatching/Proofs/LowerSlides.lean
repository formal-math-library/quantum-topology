/-
Slides of the lower circles match stages for coordinate systems of orientations.
-/
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.StageSlideLower
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.Duality
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.MiddlePairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.SignedTriples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.LowerSlideTriple

/-!
# Slides of the lower circles

The two systems of lower circles of a thin slide make a signed triple with the upper circles, which
come first.  Its pairs are the interchanged diagrams, so their matching for coordinate systems of
orientations matches the stages.

## Main results

* `RefinedNotions.SignedNaturality.isGuardedLowerSlideInvariant_coordinateMatched`: thin slides.
* `RefinedNotions.SignedNaturality.coordinateMatched_of_isSmoothHandleslide_lower`: all slides.
-/

open Set Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory
open FloerAnalysis.MOV FloerAnalysis.FlavourLevels FurtherProofs.ContactClass
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame IsThinParam thinFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}

/-- **Thin slides of the lower circles** off a guard match the stages for coordinate systems. -/
theorem isGuardedLowerSlideInvariant_coordinateMatched
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (hA : IsSide A.side) :
    IsGuardedLowerSlideInvariant o f s A fun X Y =>
      CoordinateMatched f X.diagram Y.diagram (X.spinSet s) (Y.spinSet s) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro K B b g Q hwK hQf hQK harc hcor hQ hjoin hthin
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  obtain ⟨B', hB', ν, η, P, hcard, g', hbc, h3, hΔ⟩ := exists_isSignedTriple_slide_lower hA B g hwK
    hQf hQK harc hcor (isGuard_hat hQ) (fun B' hB' ν η P =>
      let h := hthin B' hB' ν η P
      ⟨h.1, h.2.1, isGuard_hat h.2.2⟩) m (fun B' ν η =>
        ∀ (hb : IsDiagramFamily A.diagram B.coreCurve)
          (hc : IsDiagramFamily A.diagram (thinFamily B' ν η))
          (hx : Crosses B.coreCurve (thinFamily B' ν η)),
          Nat.card (withCircles hb hc hx).Generator = 2 ^ A.diagram.d) fun B' hB' => by
      have h := eventually_natCard_thin (D := A.diagram) (B := B')
        (isCurveFamily_of_isSystem g.upper) (by rwa [hB'.chart, hB'.shape])
      rwa [hB'.coreCurve] at h
  obtain ⟨Δ⟩ := (lowerStageTriple g g' hbc h3).nonempty_multiAnalyticData
  obtain ⟨Q', hQQ', h⟩ := hΔ Δ
  have hQ' := (hthin B' hB' ν η P).2.2
  refine ⟨B', hB', ν, η, P, g', ?_⟩
  have hf : BddBelow f.levels ∨ HasStrongDomainAntichain (Duality.dual g.diagram)
      (dualSet g.diagram (g.stage.spinSet s)) ∧
        HasLoopGuard (Duality.dual g'.diagram) ∅ Q' (dualSet g'.diagram (g'.stage.spinSet s)) := by
    by_cases hf : (-1 : ℤ) ∈ f.levels
    swap
    · exact .inl (bddBelow_levels_of_neg_one_notMem hf)
    obtain ⟨_, _, _, _, ht, -⟩ := h.exists_corner
    exact .inr ⟨(IsGuard.hasStrongLoopGuard (A := g.stage) hQ hA hf).dual.hasStrongDomainAntichain
      (union_subset (subset_offCurves_of_disjoint (D := Duality.dual g.diagram)
        (by rw [union_comm]; exact hQ.1)) (range_subset_iff.2 (Duality.dual g.diagram).w_notMem)),
      (IsGuard.hasStrongLoopGuard (A := g'.stage) hQ' hA hf).dual.mono subset_rfl
        (union_subset hQQ' ((range_w A m).trans_subset (singleton_subset_iff.2 ht.basepoint_mem)))⟩
  have hzero := holdsForGenericPath_hatDifferential_eq_zero_of_joined
    (D := (lowerStageTriple g g' hbc h3).pair 1 2 (by decide)) A.k_eq_one
    (let ⟨_, _, _, _, ht, _⟩ := h.exists_corner; ht.isAdmissibleDiagram A.k_eq_one)
    (hjoin B' hB' ν η P) (hcard (isDiagramFamily_of_isSystem g.lower)
      (isDiagramFamily_of_isSystem g'.lower) hbc) (Δ.pairData 1 2 (by decide))
  obtain ⟨q, q', J, J', hq, hq', hJ, hJ', E, _, e, F, hF⟩ :=
    exists_isMatching_of_isSignedTriple A.k_eq_one h (hjoin B' hB' ν η P) hzero hf
  exact coordinateMatched_of_dualMatching A.k_eq_one A.k_eq_one
    (Stage.isClassClosed_spinSet (A := g.stage) hA s)
    (Stage.isClassClosed_spinSet (A := g'.stage) hA s)
    (admitsFlavour_spinSet (hQ.isAdmissibleFor g hA))
    (admitsFlavour_spinSet (hQ'.isAdmissibleFor g' hA)) hJ hJ' hq hq' m m hF

/-- **Slides of the lower circles** match the stages for coordinate systems, when isotopies do. -/
theorem coordinateMatched_of_isSmoothHandleslide_lower
    {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}
    (hiso : ∀ (a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface)
      (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s →
      IsSmoothCircleIsotopy (range A.diagram.w) a a' →
      IsSmoothCircleIsotopy (range A.diagram.w) b b' →
      CoordinateMatched f g.stage.diagram g'.stage.diagram (g.stage.spinSet s) (g'.stage.spinSet s))
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s) (hupp : range (range ∘ b) = range (range ∘ b'))
    (hs : IsSmoothHandleslide (range A.diagram.w) a a') :
    CoordinateMatched f g.stage.diagram g'.stage.diagram (g.stage.spinSet s) (g'.stage.spinSet s) :=
  rel_of_isSmoothHandleslide_lower (R := fun X Y : Stage M =>
      CoordinateMatched f X.diagram Y.diagram (X.spinSet s) (Y.spinSet s))
    (fun {_ Y _} _ _ h h' => h.trans h' (Y.k_eq_one ▸ one_pos)) hiso
    (isGuardedLowerSlideInvariant_coordinateMatched o f s hg.1) g g' hg hg' hupp hs

end RefinedNotions.SignedNaturality

end
