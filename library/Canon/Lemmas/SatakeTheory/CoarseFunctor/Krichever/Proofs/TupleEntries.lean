import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerCharts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EntryPoint

/-!
# Entries of tuples of points of a curve

The entries of a tuple are its coordinates as a point of a power of the curve, and they are the
points that are incident to it.

## Main result

* `SatakeTheory.CoarseFunctor.tupleEntry_eq_entryPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {b : ℕ}

/-- **The coordinates of a tuple** are the points that are incident to it. -/
theorem tupleEntry_eq_entryPoint (a : Fin (b + 1)) :
    tupleEntry a = Tori.entryPoint X (⟨a⟩ : Labels.{u} b) := by
  have h : tuplesElements X (Labels.{u} b) ⋙ CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map (coord (𝟙 (power X (Labels.{u} b))) ⟨a⟩)) =
      NatTrans.mapElements (entryIncidence X ⟨a⟩) ⋙ incidencePointFunctor X (Labels.{u} b) :=
    elementsFunctor_ext rfl fun c => congrArg (Sigma.mk c.1) ((coord_comp _ _ _).symm.trans
      ((congrArg (coord · _) (Category.comp_id _)).trans (coord_tuple c.2.down _)))
  let sq := isPullback_fibreProduct (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
      (animatedAlgebras.reducedPiZero k)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.hom_ext ?_ ?_))
  · refine Eq.trans (b := Limits.pullback.snd (animatedAlgebras.reducedPiZero k)
      (nerveMap (CategoryOfElements.π (tupleFunctor X (Labels.{u} b)))) ≫ nerveMap
        (tuplesElements X (Labels.{u} b) ⋙ CategoryOfElements.map
          ((Scheme.schemePoints (CommRingCat.of k)).map
            (coord (𝟙 (power X (Labels.{u} b))) ⟨a⟩)))) ?_ ?_
    · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map (coord (𝟙 (power X (Labels.{u} b))) ⟨a⟩))))
        (IsPullback.lift_fst (isPullback_fibreProduct _ _) _ _ (range_condition X _)).symm).trans
          (Category.assoc _ _ _))).symm
    · rw [h]
      let t := entrySection X (⟨a⟩ : Labels.{u} b)
      refine (((Category.assoc _ _ _).trans (congrArg (t ≫ ·) ?_)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (incidencePointFunctor X _))
          (elementsOverMap_snd _ _)).trans (Category.assoc _ _ _)))).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ CartesianMonoidalCategory.fst _ _) (SSet.Subcomplex.lift_ι _
          (range_incidencePointPairs_le X _))).trans ?_)
      exact CartesianMonoidalCategory.lift_fst _ _
  · refine Eq.trans (b := (tuplesDeRham X (Labels.{u} b)).proj) ?_ ?_
    · exact Over.w (tupleEntry a).hom
    · exact (Over.w (Tori.entryPoint X (⟨a⟩ : Labels.{u} b)).hom).symm

end SatakeTheory.CoarseFunctor

end
