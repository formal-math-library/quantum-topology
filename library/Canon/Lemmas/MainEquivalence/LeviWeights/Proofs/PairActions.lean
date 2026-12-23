import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.ClassifyingProduct
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares

/-!
# Actions of a product through one factor

Let `G` act on a functor `A`. Then so does `G × K`, by the first factor. The points of the quotient
prestack are the pairs of points over the same algebra of the quotient of `A` by `G` and of the
classifying prestack of `K`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.withFactor`: the action of the product.
* `SatakeTheory.MainEquivalence.isPullback_withFactor`: its quotient prestack.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)
  (K : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The action of a product of groups by its first factor. -/
def withFactor : ActedFunctor (LanglandsSpectral.groupProd G K) where
  space := A.space
  act R := (A.act R).comp (MonoidHom.fst (G.obj R) (K.obj R))
  natural f g x := A.natural f g.1 x

/-- The point of the quotient by the first factor. -/
def withFactorFst :
    (quotient (withFactor A K)).toBasedCategory ⥤ᵇ (quotient A).toBasedCategory where
  obj a := ⟨a.base, a.point⟩
  map f := ⟨f.base, f.elem.1, f.act_map⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The trivial torsor of the second factor. -/
def withFactorSnd :
    (quotient (withFactor A K)).toBasedCategory ⥤ᵇ (classifying K).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map f := ⟨f.base, f.elem.2, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- **The quotient by a product acting through one factor** has pairs of points. -/
theorem isPullback_withFactor :
    IsPullback (pointsMap (withFactorSnd A K)) (pointsMap (withFactorFst A K))
      (classifying K).pointsProjection (quotient A).pointsProjection := by
  refine isPullback_nerveMap_of_existsUnique rfl (fun e a h => ?_) fun {x y} f g hfg => ?_
  · obtain ⟨R, _⟩ := e
    obtain ⟨R', a⟩ := a
    obtain rfl : R = R' := h
    exact ⟨⟨R, a⟩, ⟨rfl, rfl⟩, fun d hd => by cases hd.2; rfl⟩
  · have hfg' : f.base = g.base :=
      hfg.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact ⟨⟨g.base, (g.elem, f.elem), g.act_map⟩,
      ⟨ActedFunctor.QuotientPoint.Hom.ext hfg'.symm rfl, rfl⟩, fun t ht => by
        cases ht.1; cases ht.2; rfl⟩

end SatakeTheory.MainEquivalence

end
