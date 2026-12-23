import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.CompositePowers
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.ForgetPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictPoints

/-!
# Composite algebras of pointed objects as composite algebras with points

A symmetric monoidal functor from an infinity-category `X`, with a point of each of its values, acts
on composite algebras if it keeps them: an algebra in `X` gives an algebra with points.

## Main results

* `Supplements.PointedMorita.exists_pointedObjectsMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

noncomputable section

namespace Supplements

/-- **Composite algebras of pointed objects are composite algebras with points.** -/
theorem PointedMorita.exists_pointedObjectsMap {V W X : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}
    {n : ℕ} (P : PointedMorita q w n) {r : X ⟶ NFin.{u}} {J : X ⟶ W} {U : X ⟶ V} (hJ : J ≫ w = U)
    (hw : ∀ e, IsCoCartesianEdge w (J.app _ e)) (hU : U ≫ q = r)
    (hc : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge q (U.app _ e))
    (H : ∀ (k : SegalGamma) (I : Fin n → SimplexCategory)
      (M : NDelta.over.{u} I ⟶ (deltaPower r n k : SSet.{u})),
      DeltaAlg.IsComposite (deltaPower.proj r n k) I M →
        DeltaAlg.IsComposite (deltaPower.proj q n k) I (M ≫ deltaPowerPush hU hc n k))
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ gammaAmbient X n}
    (hι : IsAlgGammaEmbedding r ι) :
    ∃ Φ : Y ⟶ P.pointed, Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J n := by
  subst hJ
  refine exists_hom_of_range_le P.pointedι (ι ≫ gammaAmbientMap J n)
    (fun k K => (P.isEmbedding_pointedι k K.unop).1) fun k K => ?_
  refine le_trans (le_inf ?_ ?_) (P.isEmbedding_pointedι k K.unop).2.ge
  · rintro Δ _ ⟨y, rfl⟩
    have hy : ((ι.app k).app K).app Δ y ∈ (SSet.Subcomplex.range ((ι.app k).app K)).obj Δ :=
      ⟨y, rfl⟩
    rw [hι.range_app k K] at hy
    have h := range_algLevelIncl_le hU hc k (SSet.stdSimplex.obj (K.unop (Fin.last n)))
      (H k ((initFunctor n).obj K.unop)) Δ hy
    rw [← P.isEmbedding_plainι.range_app k K] at h
    exact h
  · let J' : X ⟶ (Straightening.leftPart w : SSet.{u}) := SSet.Subcomplex.lift J (by
      rintro Δ _ ⟨x, rfl⟩ e
      exact (congrArg (IsCoCartesianEdge w) (NatTrans.naturality_apply J e.op x)).mp (hw _))
    rintro Δ _ ⟨y, rfl⟩
    exact range_le_coCartesianMembers k K.unop Δ
      ⟨((gammaAmbientMap J' n).app k).app K |>.app Δ (((ι.app k).app K).app Δ y), rfl⟩

end Supplements

end
