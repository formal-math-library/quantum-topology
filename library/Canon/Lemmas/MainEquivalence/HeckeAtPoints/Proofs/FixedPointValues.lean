import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ImageValues
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Basic
import Canon.MainEquivalence.ChangedBundle

/-!
# Values of colours at a fixed point, on charts

The value of a Hecke colour with one label at a fixed point of the curve is the restriction of its
value along the curve. On the chart of a bundle it is the value of the latter at the bundle with
this point.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_chartRestriction_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh QCoh underlyingPullback)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- The restriction to constant points is an inverse image. -/
theorem atConstant_ι {W : ClassicalPrestack k} (L : StackLine W) {ι : Type u}
    (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) : atConstant L x ≫ (halfTwisted L).ι =
      (halfTwistedProd L (pointsStack X ι)).ι ≫
        underlyingPullback (deRhamMap (withConstant x (squareRootGerbe L))) :=
  negatedPullback_ι (γ := prodNegCentre (k := .of k) L _) (δ := gerbeCentre L) _ _

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {BG : Prestack k} (v : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)

/-- Values at a point are restrictions of the values along the curve. -/
theorem map_actionAtPoint_ofHalfTwisted (x : Labels.{u} 0 → (testScheme (.of k k) ⟶ X)) :
    StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
      (actionAtPoint v x O) ⋙ ofHalfTwisted L =
    valuesAlong v O ⋙ hoPull (deRhamMap (withConstant x (squareRootGerbe L))) := by
  have h : actionAtPoint v x O ≫ (halfTwisted L).ι =
      ((lift (SSet.const O) (𝟙 _) ≫ v) ≫ (halfTwistedProd L _).ι) ≫
        underlyingPullback (deRhamMap (withConstant x (squareRootGerbe L))) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (atConstant_ι L x)).trans
      (Category.assoc _ _ _).symm)
  refine (StableHomotopy.map_comp _ _).symm.trans (Eq.trans ?_ (StableHomotopy.map_comp _ _))
  exact congrArg (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)) h

/-- **Values at a fixed point of the curve, on charts**, are those at the bundle with this point. -/
theorem nonempty_actionAtPoint_chartRestriction_iso [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [Algebra.FinitePresentation k H] (p : testScheme (.of k k) ⟶ X) (P : SquareRootPoint L)
    (f : CommAlgCat.of k k ⟶ P.point.algebra) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint v (fun _ => p) O) ⋙ ofHalfTwisted L ⋙
          Joint.chartRestriction (X := squareRootGerbe L) P ≅
      valuesAlong v O ⋙ Joint.chartRestriction (rootWithPoint P (testHom f ≫ p))) := by
  obtain rfl : CommAlgCat.ofHom (Algebra.ofId k P.point.algebra) = f :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  let F := withConstant (fun _ : Labels.{u} 0 => p) (squareRootGerbe L)
  obtain ⟨i⟩ := nonempty_chartRestriction_comp_iso F P
  have h : schemeInverse ((algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj P)).op) = 𝟭 _ :=
    (congrArg schemeInverse ((algSpec (CommRingCat.of k)).map_id _)).trans
      ((congrArg Prestack.sheafPullback ((Prestack.schemeDeRham k).map_id _)).trans
        (Prestack.sheafPullback_id _))
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (eqToIso (map_actionAtPoint_ofHalfTwisted v O fun _ => p)) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (i ≪≫ Functor.isoWhiskerLeft _ (eqToIso h) ≪≫
        Functor.rightUnitor _)⟩

end SatakeTheory.MainEquivalence

end
