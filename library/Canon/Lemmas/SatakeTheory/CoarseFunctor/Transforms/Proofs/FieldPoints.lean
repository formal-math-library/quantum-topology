import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor

/-!
# Points over fields detect crystals

A pullback of a crystal is zero exactly when the crystal has no homology at the images of the dg
points.  So a crystal on a scheme locally of finite type is zero if it is zero at all points over
fields, after extensions of the fields.

## Main results

* `SatakeTheory.Transforms.isZero_pull_iff_homologyVanishes`
* `SatakeTheory.Transforms.isZero_of_forall_field`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat.Operators LanglandsSpectral
  DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec Scheme algSpec LocallyOfFiniteType)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- Pullbacks of crystals are zero when the crystals have no homology at the images of points. -/
theorem isZero_pull_iff_homologyVanishes {X Y : ClassicalPrestack k}
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (M : Prestack.qcohHo.obj (op Y.deRham)) :
    IsZero ((Crystals.pull f).obj ((toSheafColours Y.deRham).obj M)) ↔
      ∀ y n a, ((Prestack.valueTuple Y.deRham M.as.as
        ((Prestack.dgPointsMap (deRhamMap f)).app _ y)).obj a).toDGModule.HomologyVanishes n := by
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  let e := (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap f))).app M
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ ((Tori.isZero_iff_forall_homologyVanishes
    ((Prestack.sheafPullback (deRhamMap f)).obj M)).trans (forall_congr' fun y => forall_congr'
      fun n => Tori.homologyVanishes_sheafPullback_iff (deRhamMap f) M y n))
  · exact IsZero.of_full_of_faithful_of_isZero (toSheafColours X.deRham) _ (h.of_iso e.symm)
  · exact (Tori.isZero_obj_of_isEquivalence (toSheafColours X.deRham) h).of_iso e

/-- **Points over fields detect crystals**: a crystal on a scheme is zero if it is zero at all of
them, after extensions of the fields. -/
theorem isZero_of_forall_field {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    {N : Crystals (schemePoints Y)}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ Y),
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (i : K →ₐ[k] L), IsZero ((Crystals.pull
        (schemeMap ((algSpec (.of k)).map (CommAlgCat.ofHom i).op ≫ y))).obj N)) : IsZero N := by
  have : (toSheafColours (schemePoints Y).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor (schemePoints Y).deRham)
  let e := (toSheafColours (schemePoints Y).deRham).objObjPreimageIso N
  refine (Tori.isZero_obj_of_isEquivalence (toSheafColours (schemePoints Y).deRham)
    ((Tori.isZero_iff_forall_homologyVanishes _).2 ?_)).of_iso e.symm
  refine Prestack.forall_homologyVanishes_of_fieldPoints
    (G := (Scheme.schemePoints (.of k)).obj Y) (fun _ _ b => Scheme.exists_subalgebra_point b)
      (𝟙 _) _ fun K _ _ y => ?_
  obtain ⟨L, _, _, i, hi⟩ := h K y
  refine ⟨L, inferInstance, inferInstance, i, fun R ι p hp hpy n a => ?_⟩
  obtain ⟨q, -, rfl⟩ := Types.exists_of_isPullback ((isPullback_dgPointsMap_classicalPoints
    (schemeMap ((algSpec (.of k)).map (CommAlgCat.ofHom i).op ≫ y))).map
      ((evaluation _ _).obj (op ⦋0⦌))) (show (schemePoints _).points _⦋0⦌ from nerveEquiv.symm
        (((Scheme.schemePoints (.of k)).obj _).elementsMk _ ((algSpec (.of k)).map ι.op))) p
          hpy.symm
  exact (isZero_pull_iff_homologyVanishes _ _).1 (hi.of_iso ((Crystals.pull _).mapIso e)) q n a

end SatakeTheory.Transforms
