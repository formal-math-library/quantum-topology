import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.InteriorValues
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionPullback

/-!
# The cells of composite algebras given by choices

A choice over a framed bordism, with values on pieces from a section over discs and families,
gives a cell of composite algebras which is the topological chiral homology of the bordism, also
when it is made degenerate in the last index.

## Main results

* `Canon.DiscAlgebra.isChiralHomologyOfBordism_intoAmbient`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- The cell given by a choice is the topological chiral homology of its bordism when the
restricted section is an extension inverting inclusions of interior boxes with the same index. -/
theorem DiscAlgebra.isChiralHomologyOfBordism_intoAmbient (D : DiscAlgebra n S)
    (Φ : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram)
    (v : MultiSimplex (n + 1))
    (c : ((Bordism.choices (Bordism.PieceValues.ofSection Φ)).obj
      (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌)
    (hext : D.IsChiralHomologyExtension
      (c.1.family.isBordismFamily_total.thickenedManifold c.1.str)
      (DiscsAndOpens.restrictSection Φ
        (c.1.family.isBordismFamily_total.thickenedManifold c.1.str)))
    (hinv : ∀ {X Y : Bordism.CutBoxes ((MultiSimplex.firstIndices n).obj v) c.1.family.intervals}
      (f : X ⟶ Y), Bordism.CutBoxes.sameIndex f → SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        (((DiscsAndOpens.restrictSection Φ
          (c.1.family.isBordismFamily_total.thickenedManifold c.1.str)).pullback
          (nerveMap (Bordism.CutBoxes.pieces
            (c.1.family.isBordismFamily_total.thickenedManifold c.1.str)
              ((MultiSimplex.firstIndices n).obj v) c.1.family.intervals) ≫
            (DiscsAndOpens.ofOpens
              (c.1.family.isBordismFamily_total.thickenedManifold c.1.str)).ofNerve)).app
          (m := op ⦋1⦌) (ComposableArrows.mk₁ f)))) :
    D.IsChiralHomologyOfBordism v c.1
      (((GammaSpace.intoAmbient (Bordism.choices.toMorita (Bordism.PieceValues.ofSection Φ))).app
        (SegalGamma.mk 1, op v)).app (op ⦋0⦌) c) := by
  refine D.isChiralHomologyOfBordism_of_interior v c.1 _ _ hext hinv (fun σ u ↦ ?_) ?_
  all_goals simp only [Bordism.choices.toSection_ofCell_intoAmbient]
  · exact eq_of_heq (Bordism.heq_app_toSnocZero c.2.1.toFamily σ u _ _)
  · exact c.2.1.isEquivalentTo_interior 0

end Canon
