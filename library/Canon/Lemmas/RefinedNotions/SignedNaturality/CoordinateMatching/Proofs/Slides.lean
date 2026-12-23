/-
Lemmas only: slides of the second system are matched for coordinate systems.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.MiddlePairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.SignedTriples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StageSlideTriple

/-!
# Slides for coordinate systems

The circles before a slide and a thin family, off a guard, make with the first system a signed
triple.  So the homology of the generators of one `Spinᶜ` structure is the same before and after a
slide of the second system, for coordinate systems of orientations, as soon as isotopies keep it.

## Main results

* `RefinedNotions.SignedNaturality.isGuardedSlideInvariant_coordinateMatched`: thin slides.
* `RefinedNotions.SignedNaturality.coordinateMatched_of_isSmoothHandleslide`: slides.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.MOV FloerTheory FurtherProofs.ContactClass
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (thinFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **Pairs before and after a thin slide off a guard** are matched for coordinate systems. -/
theorem isGuardedSlideInvariant_coordinateMatched (hA : IsSide A.side) :
    IsGuardedSlideInvariant o f s A fun A B =>
      CoordinateMatched f A.diagram B.diagram (A.spinSet s) (B.spinSet s) := by
  intro K B a g Q hwK hQ hQK harc hcor hQg hjoin hthin
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  obtain ⟨B', hB', ν, η, P, hcard, g', hbc, h3, h⟩ := exists_isSignedTriple_slide hA B g hwK hQ hQK
    harc hcor (isGuard_hat hQg) (fun B' hB' ν η P =>
      let h := hthin B' hB' ν η P
      ⟨h.1, h.2.1, isGuard_hat h.2.2⟩) m
    (fun B' ν η => ∀ (hcore : IsDiagramFamily A.diagram B'.coreCurve)
      (hc : IsDiagramFamily A.diagram (thinFamily B' ν η))
      (hx : Crosses B'.coreCurve (thinFamily B' ν η)),
      Nat.card (withCircles hcore hc hx).Generator = 2 ^ A.diagram.d)
    fun B' hB' => eventually_natCard_thin (isCurveFamily_of_isSystem g.lower)
      (by rw [hB'.chart, hB'.shape]; exact harc)
  rw [hB'.coreCurve] at hcard
  refine ⟨B', hB', ν, η, P, g', ?_⟩
  obtain ⟨Δ⟩ := (stageTriple g g' hbc h3).nonempty_multiAnalyticData
  obtain ⟨Q', hQQ', h⟩ := h Δ
  obtain ⟨_, _, _, _, ht, -⟩ := h.exists_corner
  have hj := hjoin B' hB' ν η P
  have hQ' := (hthin B' hB' ν η P).2.2
  refine coordinateMatched_of_isSignedTriple A.k_eq_one h hj
    (holdsForGenericPath_hatDifferential_eq_zero_of_joined
      (D := (stageTriple g g' hbc h3).pair 1 2 (by decide)) A.k_eq_one
      (ht.isAdmissibleDiagram A.k_eq_one) hj
      (hcard (isDiagramFamily_of_isSystem g.upper) (isDiagramFamily_of_isSystem g'.upper) hbc) _) ?_
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · exact .inr ⟨(hQg.hasStrongLoopGuard (A := g.stage) hA hf).hasStrongDomainAntichain
      (union_subset (subset_offCurves_of_disjoint (D := g.diagram) hQg.1)
        (range_subset_iff.2 g.diagram.w_notMem)),
      (hQ'.hasStrongLoopGuard (A := g'.stage) hA hf).mono subset_rfl
        (union_subset hQQ' ((range_w A m).subset.trans (singleton_subset_iff.2 ht.basepoint_mem)))⟩
  · exact .inl (bddBelow_levels_of_neg_one_notMem hf)

/-- **Admitted pairs that differ by a slide of the second system** are matched for coordinate
systems, when isotopic ones are. -/
theorem coordinateMatched_of_isSmoothHandleslide
    (hiso : ∀ (a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface)
      (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s →
      IsSmoothCircleIsotopy (range A.diagram.w) a a' →
      IsSmoothCircleIsotopy (range A.diagram.w) b b' → CoordinateMatched f g.stage.diagram
        g'.stage.diagram (g.stage.spinSet s) (g'.stage.spinSet s))
    {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair a b)
    (g' : A.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s) (hlow : range (range ∘ a) = range (range ∘ a'))
    (hs : IsSmoothHandleslide (range A.diagram.w) b b') :
    CoordinateMatched f g.stage.diagram g'.stage.diagram (g.stage.spinSet s)
      (g'.stage.spinSet s) :=
  rel_of_isSmoothHandleslide
    (R := fun A B => CoordinateMatched f A.diagram B.diagram (A.spinSet s) (B.spinSet s))
    (fun {_ B _} _ _ h h' => h.trans h' (B.k_eq_one ▸ one_pos)) hiso
    (isGuardedSlideInvariant_coordinateMatched hg.1) g g' hg hg' hlow hs

end RefinedNotions.SignedNaturality

end
