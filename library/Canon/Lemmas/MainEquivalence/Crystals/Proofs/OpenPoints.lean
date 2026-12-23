import Canon.Lemmas.MainEquivalence.Covectors.Proofs.TupleCharts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemeValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ChainKernel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothBaseChangeDeRham

/-!
# Tuples of points of a scheme at points of a product

The tuple of a point of the product of a prestack with the tuples of points of a scheme is a map
from the affine scheme of the point. If the point comes from another one, then this map is the
composite with that of the other point.

## Main results

* `SatakeTheory.MainEquivalence.deRhamMap_pointFunctor_tuplePart`: entries of tuples at a point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite LanglandsStatement ClassicalLanglands
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.SmoothCrystalsLight (openPoint)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {Z Z' : ClassicalPrestack k} {F : CommAlgCat.{u} k ⥤ Type u}

/-- The value of a composite at a point. -/
theorem functorValue_comp (G : Z'.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (Φ : Z.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory) (a : Z'.obj) :
    functorValue (G.comp Φ) a = F.map (eqToHom (G.w_obj a)) (functorValue Φ (G.obj a)) :=
  (congrArg (fun f => F.map f (Φ.obj (G.obj a) : F.Elements).2)
    (eqToHom_trans _ _).symm).trans (F.map_comp_apply _ _ _)

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {B : ClassicalPrestack k} {P : (B.prod (pointsStack X ι)).obj} {u : (pointsStack X ι).obj}
  (n : u ⟶ P.snd) (j : ι)

/-- **The entry of the tuple of a point** is the map of the entry of the tuple where this comes
from. -/
theorem deRhamMap_pointFunctor_tuplePart :
    (deRhamMap (pointFunctor _ (𝟙 (pointSpec P))) ≫ Tori.tuplePart B ι) ≫ Tori.entryPoint X j =
      (deRhamSpec k).map ((pointsStack X ι).p.map n ≫ eqToHom P.base_eq).op ≫
        (Prestack.schemeDeRham k).map (functorValue (Tori.tupleEntry X j) u) := by
  let T : (B.prod (pointsStack X ι)).toBasedCategory ⥤ᵇ _ := fiberProductSnd _ _
  let Φ := T.comp (Tori.tupleEntry X j)
  have h₁ : deRhamMap (pointFunctor _ (𝟙 (pointSpec P))) ≫ deRhamMap Φ =
      (Prestack.schemeDeRham k).map (functorValue Φ P) :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (pointFunctor_comp Φ P))
  have h₂ : functorValue Φ P =
      (algSpec (CommRingCat.of k)).map ((pointsStack X ι).p.map n ≫ eqToHom P.base_eq).op ≫
        functorValue (Tori.tupleEntry X j) u := by
    refine (functorValue_comp T (Tori.tupleEntry X j) P).trans ?_
    refine (congrArg _ (map_functorValue (Tori.tupleEntry X j) n).symm).trans ?_
    exact (((Scheme.schemePoints (CommRingCat.of k)).obj X).map_comp_apply _ _ _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Tori.deRhamMap_comp_tupleEntry T j).symm).trans (h₁.trans ?_))
  rw [h₂]
  exact (Prestack.schemeDeRham k).map_comp _ _

/-- The entry of a tuple over its algebra. -/
theorem functorValue_tupleEntry (A : CommAlgCat.{u} k)
    (x : ((algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι).obj A) :
    functorValue (Tori.tupleEntry X j) (Sigma.mk A x) = x j :=
  ((Scheme.schemePoints (CommRingCat.of k)).obj X).map_id_apply _ _

end SatakeTheory.MainEquivalence

end
