import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Pieces
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.Finality

/-!
# Chiral homology of pieces is composite

Topological chiral homology of the open part over a box is the colimit of its values over the
unions of smaller boxes, as every finite set of points lies in one of them. A section which on cut
boxes is equivalent to chiral homology of the pieces of a manifold is therefore composite.

## Main results

* `Canon.Bordism.BarBoxes.isColimitCylinder_piecesUnion`
* `Canon.Bordism.BarBoxes.isCompositeAlgebra_of_pieces`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TopologicalSpace

universe u

namespace Canon.Bordism.BarBoxes

open MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} (I : IntervalGrid (fun i ↦ (k i).len) 0)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n (E × (Fin n → ℝ))} {S : SymmetricMonoidalQuasicategory.{u}}
  {A : DiscAlgebra n S} {H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}

/-- The values of chiral homology over the unions of boxes have the value over the top box as
colimit. -/
theorem isColimitCylinder_piecesUnion (hH : A.IsChiralHomologyExtension M H) (φ : one n ⟶ k) :
    SSet.IsColimitCylinder
      (DiscsAndOpens.openValues (piecesUnion I M φ) (piecesUnion_le I M φ) H)
      (DiscsAndOpens.openValue H (topPieces I M φ)) := by
  have := S.isQuasicategory (SegalGamma.mk 1)
  have hc : ∀ V, SSet.IsColimitCylinder (DiscsAndOpens.discsCylinder H V)
      (DiscsAndOpens.openValue H V) := fun V ↦
    DiscsAndOpens.isColimitCylinder_discsCylinder H hH.restrict (hH.isColimitCocone_openCocone V)
  refine (DiscsAndOpens.isColimitCylinder_openValues_iff H _ (piecesUnion_le I M φ) hc).2 ?_
  refine (DiscsAndOpens.precomp_iff_landedFamily (piecesUnion I M φ) (piecesUnion_le I M φ)
    (fun P hP hPU ↦ exists_subset_piecesUnion I M φ hP hPU)
    (fun P ⟨_, hX⟩ ↦ isWeakEquivalence_terminalFrom_nerve_piecesUnion I M φ hX)
    (DiscsAndOpens.ι₁_discsCylinder H _)).2 (hc _)

variable {I}

/-- A section which on cut boxes is equivalent to chiral homology of the pieces is composite, if
chiral homology sends passages from disjoint open subsets to their unions to equivalences. -/
theorem isCompositeAlgebra_of_pieces (hH : A.IsChiralHomologyExtension M H)
    {s : NerveSection (nerveMap (Over.forget k).op) (SegalGamma.ofSimplices n ⋙ S.diagram)}
    (he : (piecesSection I M H).IsEquivalentTo fun {m} c ↦
      s.app (m := m) (c ⋙ CutBoxes.toOver k I))
    (hs : ∀ e : ComposableArrows (OpenTuple M.carrier) 1,
      (∀ j, e.right.member j = ⨆ i : {i // e.hom.1.toFun i = some j}, e.left.member i.1) →
      (∀ i, e.hom.1.toFun i ≠ none) → e.right.index = SegalGamma.mk 1 →
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' ((DiscsAndOpens.opensSection H).app (m := op ⦋1⦌) e))) :
    IsCompositeAlgebra s :=
  isCompositeAlgebra_of_piecesUnion I M H he hs (isColimitCylinder_piecesUnion I hH)

end Canon.Bordism.BarBoxes
