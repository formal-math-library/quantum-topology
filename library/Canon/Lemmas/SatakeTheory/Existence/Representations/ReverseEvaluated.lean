import Canon.Lemmas.SatakeTheory.Existence.Representations.EvaluatedFamily
import Canon.Lemmas.SatakeTheory.Existence.ReverseFamily

/-!
# Sheaves pulled back from one space do not see the orders of operations

Let an involution of the points over the operations, over the one that turns the orders round, keep
their values in a space.  The tuple of sheaves on the points over a chain of operators that a tuple
of sheaves on this space gives is then taken to the one over the chain turned round.

## Main result

* `SatakeTheory.reverseFamily_evaluatedFamily`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {n : ℕ} {W : SSet.{w}} {ω : W ⟶ nerve FactorisationOperation.{w}} {g : W ⟶ W}
  (hω : g ≫ ω = ω ≫ nerveMap reverseOperation)

/-- The positions of the parts of a chain turned round. -/
theorem partImage_comp_partToPositions (σ : ComposableArrows FactorisationOperad.{w} n) :
    partImage (G := reverseOrders) (π := toFinPtd) (σ ⋙ reverseOrders) ⋙ partToPositions σ =
      partToPositions (π := toFinPtd) (σ ⋙ reverseOrders) :=
  rfl

/-- The objects over the positions of the parts of a chain turned round. -/
theorem partImage_partObjects {Q : SSet.{w}} {q : Q ⟶ NFin.{w}}
    (σ : ComposableArrows FactorisationOperad.{w} n) (y : Δ[n] ⟶ Q)
    (hy : y ≫ q = SSet.yonedaEquiv.symm ((nerveMap toFinPtd).app (op ⦋n⦌) σ)) :
    nerveMap (partImage (G := reverseOrders) (π := toFinPtd) (σ ⋙ reverseOrders)) ≫
        partObjects σ y hy = partObjects (σ ⋙ reverseOrders) y hy := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    exact congrArg nerveMap (partImage_comp_partToPositions σ)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _).symm)

variable {B E Z : SSet.{w}} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {b : Z ⟶ B} {V : W.Subcomplex}
  {ev : (V : SSet.{w}) ⟶ Z} (hV : Subcomplex.range (V.ι ≫ g) ≤ V)
  (hgev : Subcomplex.lift (V.ι ≫ g) hV ≫ ev = ev)
  (r : middleObjects (coCartesianSectionsProj p (b ▷ NFin.{w})) ⟶
    (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))

include hgev in
/-- The values over a chain turned round. -/
theorem reversePoints_evaluatedSection {σ : ComposableArrows FactorisationOperad.{w} n}
    (hσ : σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
    (hσ' : σ ⋙ reverseOrders ∈ (chainsInto ω V).obj (op ⦋n⦌))
    (y : Δ[n] ⟶ (coCartesianSections p (b ▷ NFin.{w}) : SSet.{w}))
    (hy : y ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
      SSet.yonedaEquiv.symm ((nerveMap toFinPtd).app (op ⦋n⦌) σ)) :
    reversePoints g hω σ ≫ evaluatedSection ev r hσ y hy = evaluatedSection ev r hσ' y hy := by
  refine (comp_lift_assoc _ _ _ _).trans (congrArg (· ≫ familiesMap p _) (congrArg₂ lift ?_ ?_))
  · have h : reversePoints g hω σ ≫ partPoints.toPart hσ =
        partPoints.toPart hσ' ≫ Subcomplex.lift (V.ι ≫ g) hV := by
      refine (cancel_mono V.ι).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (partPoints.toPart_ι hσ)).trans
        ((partPointsImage_snd _ hω _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
      exact (congrArg (· ≫ g) (partPoints.toPart_ι hσ')).symm.trans (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ev) h).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hgev)))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (partPointsImage_fst _ hω _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (partImage_partObjects σ y hy))

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) (hβ : g ≫ β = β)
  (hev : ev ≫ b = V.ι ≫ β)
  (hr : r ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) = pullback.fst _ _ ≫ leafNerve)
  (hrc : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w}))
    ((pullback.snd middleNerve.{w} (coCartesianSectionsProj p (b ▷ NFin.{w}))).app _ e) →
      IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{w})) (r.app _ e))

include hgev in
/-- **The values of a tuple of sheaves over a chain** are taken to those over the chain turned
round. -/
theorem reverseFamily_evaluatedFamily {d : SimplexCategoryᵒᵖ}
    (x x' : (chainObjects ω V (coCartesianSectionsProj p (b ▷ NFin.{w}))).obj d)
    (h : ((chainObjects.toChain _).app d x').1 =
      (nerveMap reverseOrders).app d ((chainObjects.toChain _).app d x).1)
    (h' : (chainObjects.toObject _).app d x' = (chainObjects.toObject _).app d x) :
    (reverseFamily p g hω hβ).app d ((evaluatedFamily ev r hp hev hr hrc).app d x) =
      (evaluatedFamily ev r hp hev hr hrc).app d x' := by
  have hσ' : ((chainObjects.toChain _).app d x).1 ⋙ reverseOrders ∈ (chainsInto ω V).obj d :=
    (congrArg (· ∈ (chainsInto ω V).obj d) h).mp ((chainObjects.toChain _).app d x').2
  refine CorrespondenceSimplex.ext ω β p h.symm ((reversePoints_evaluatedSection hω hV hgev r
    ((chainObjects.toChain _).app d x).2 hσ' _ (chainObjects.yonedaEquiv_symm_comp x)).trans ?_)
  exact evaluatedSection_congr ev r h.symm (congrArg SSet.yonedaEquiv.symm h').symm _ _ _ _

end SatakeTheory

end
