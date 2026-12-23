import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ClopenSection

/-!
# Universal arrows over the chart of a point

Let `T : W ⟶ V` be a map of prestacks in groupoids such that pullback of D-modules has left adjoints
stable under base change.  An arrow universal to pullback along `T` gives one over the affine scheme
of each point of `V`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.chartMap`: the points of `W` over the scheme of a point of `V`.
* `SatakeTheory.MainEquivalence.exists_chartArrow`: the universal arrow.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback qcohHo)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor (chartToScheme isEquivalence_sheafPullback_chartToScheme
  areNaturallyEquivalent_chartToScheme)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W V : ClassicalPrestack k}
  (T : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (v : V.obj)

/-- The points of `W` under a point of `V`, over the scheme of this point. -/
abbrev chartMap : (sliceTotal T v).toBasedCategory ⥤ᵇ
    (schemePointsPrestack (pointSpec v)).toBasedCategory :=
  (sliceMap T v).comp (chartToScheme V v)

/-- The point of the scheme under a point. -/
theorem valueAt_chartMap (y : (sliceTotal T v).obj) :
    ClassicalPrestack.valueAt (chartMap T v) y =
      (algSpec (CommRingCat.of k)).map (V.p.map y.2 ≫ eqToHom (T.w_obj y.1)).op :=
  (congrArg ((algSpec (CommRingCat.of k)).map (eqToHom (T.w_obj y.1)).op ≫ ·)
    (Category.comp_id _)).trans ((algSpec (CommRingCat.of k)).map_comp _ _).symm

variable [CharZero k]

/-- **An arrow universal to pullback along `T` gives one over the chart of a point.** -/
theorem exists_chartArrow (hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap T)) :
    ∃ i : sheafPullback (deRhamMap T) ⋙ sheafPullback (deRhamMap (elementsProj W _)) ≅
        sheafPullback (deRhamMap (pointFunctor V (𝟙 (pointSpec v)))) ⋙
          sheafPullback (deRhamMap (chartMap T v)),
      ∀ {M : qcohHo.obj (op (deRham W))} {N : qcohHo.obj (op (deRham V))}
        {η : M ⟶ (sheafPullback (deRhamMap T)).obj N},
        (sheafPullback (deRhamMap T)).IsUniversalArrowTo η →
          (sheafPullback (deRhamMap (chartMap T v))).IsUniversalArrowTo
            ((sheafPullback (deRhamMap (elementsProj W _))).map η ≫ i.hom.app N) := by
  have := isEquivalence_sheafPullback_chartToScheme V v
  have := fun Y : Prestack k => (Prestack.isStableCategory_qcoh Y).quasicategory
  obtain ⟨α⟩ := (areNaturallyEquivalent_chartToScheme V v).nonempty_iso_hoFunctor
  let C := sheafPullback (deRhamMap (chartToScheme V v))
  let S := sheafPullback (deRhamMap (sliceMap T v))
  have e : sheafPullback (deRhamMap (chartMap T v)) = C ⋙ S :=
    (congrArg sheafPullback (deRhamMap_comp' _ _)).trans (Prestack.sheafPullback_comp _ _)
  let β : sheafPullback (deRhamMap (pointFunctor V (𝟙 (pointSpec v)))) ⋙ C ≅
        sheafPullback (deRhamMap (elementsProj V _)) :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ α
  refine ⟨eqToIso (Prestack.sheafPullback_square (deRhamMap_sliceMap_comp T v).symm) ≪≫
    Functor.isoWhiskerRight β.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (eqToIso e.symm), fun {M N η} hη => ?_⟩
  have h₁ := (Functor.IsUniversalArrowTo.postcomp_iff (β.inv.app N) _).2
    (Tori.isKeptUniversal_sliceMap hT hη v)
  have h₂ := (Functor.IsUniversalArrowTo.map_equivalence_iff (K := 𝟭 _) (U := C) (G := C ⋙ S)
    (Functor.rightUnitor _) _).1 (by simpa using h₁)
  convert (Functor.IsUniversalArrowTo.comp_iso_iff (eqToIso e.symm) _).2 h₂ using 1
  simp

end SatakeTheory.MainEquivalence

end
