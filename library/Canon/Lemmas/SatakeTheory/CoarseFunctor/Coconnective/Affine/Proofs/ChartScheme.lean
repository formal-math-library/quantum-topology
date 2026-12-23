import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction

/-!
# Crystals on the chart of a point

The maps out of a point of a prestack in groupoids are the points of the scheme of that point.  So
the restriction of a crystal to the point can be read on the chart, where universal arrows restrict.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.chartToScheme`: the chart of a point, over its scheme.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_chartToScheme`: the two restrictions agree.
* `SatakeTheory.CoarseFunctor.subsingleton_hom_pointRestriction`: maps out of the restriction of a
  value of a left adjoint.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh sheafPullback underlyingPullback qcohHo)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor.Frame (val_eqToHom pointRestriction)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] (X : ClassicalPrestack k) (b : X.obj)

/-- The chart of a point, mapped to the points of its scheme. -/
def chartToScheme : (elementsPrestack X (coyoneda.obj (op b))).toBasedCategory ⥤ᵇ
    (schemePointsPrestack (pointSpec b)).toBasedCategory where
  toFunctor := liftedMaps X b ⋙ sliceToScheme X (𝟙 (pointSpec b))
  w := rfl

variable [CharZero k]

/-- Crystals on the chart are those on the scheme. -/
theorem isEquivalence_sheafPullback_chartToScheme :
    (sheafPullback (deRhamMap (chartToScheme X b))).IsEquivalence := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleFamily k
  obtain ⟨_, _, hsurj⟩ := full_faithful_surjective_sliceToScheme X (𝟙 (pointSpec b))
  have := isIso_nerveMap_liftedMaps X b
  refine Prestack.isEquivalence_qcohHo_map_of_rlp _ (MorphismProperty.of_isPullback
    (isPullback_deRhamPoints (chartToScheme X b)) ?_)
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
    (nerveMap (liftedMaps X b)) _ (MorphismProperty.of_isIso _ _)
    (trivialFibrations_nerveMap (sliceToScheme X (𝟙 (pointSpec b))) hsurj)

/-- **Restriction to the chart is restriction to the scheme.** -/
theorem areNaturallyEquivalent_chartToScheme :
    AreNaturallyEquivalent
      (pointRestriction X b ≫ underlyingPullback (deRhamMap (chartToScheme X b)))
      (underlyingPullback (deRhamMap (elementsProj X (coyoneda.obj (op b))))) := by
  obtain ⟨_, _, -⟩ := full_faithful_surjective_sliceToScheme X (𝟙 (pointSpec b))
  let α := Functor.fullyFaithfulCancelRight (sliceToScheme X (𝟙 (pointSpec b)))
    (eqToIso ((Functor.assoc _ _ _).trans (congrArg (sliceToScheme X (𝟙 (pointSpec b)) ⋙ ·)
      (sliceSection_comp X (𝟙 (pointSpec b)))) :
        (sliceToScheme X (𝟙 (pointSpec b)) ⋙ sliceSection X (𝟙 (pointSpec b))) ⋙
          sliceToScheme X (𝟙 (pointSpec b)) = 𝟭 _ ⋙ sliceToScheme X (𝟙 (pointSpec b))))
  have hα (z) : (sliceToScheme X (𝟙 (pointSpec b))).map (α.hom.app z) = eqToHom _ :=
    (Functor.map_preimage _ _).trans (eqToHom_app _ _)
  let F := BasedFunctor.comp (chartToScheme X b) (pointFunctor X (𝟙 (pointSpec b)))
  have hF : deRhamMap F = deRhamMap (chartToScheme X b) ≫
      deRhamMap (pointFunctor X (𝟙 (pointSpec b))) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by ext d x; rfl))
  refine ((congrArg underlyingPullback hF).trans (Prestack.underlyingPullback_comp _ _)) ▸
    LanglandsSpectral.areNaturallyEquivalent_dmodPullback_of_reduced (F := F)
    (G := elementsProj X _)
    (fun z _ => (CategoryOfElements.π (X.mapsFrom b)).map (α.hom.app ((liftedMaps X b).obj z)))
    (fun z _ => (congrArg Subtype.val (hα _)).trans (val_eqToHom _)) fun _ _ f => ?_
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg (CategoryOfElements.π (X.mapsFrom b)).map
    (α.hom.naturality ((liftedMaps X b).map f))).trans (Functor.map_comp _ _ _))

variable {V C W : ClassicalPrestack k} {b : V.obj}
  (hb : ∀ x : V.obj, ∃ (c : V.obj) (m : x ⟶ c) (n : b ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : V.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  (R : C.toBasedCategory ⥤ᵇ W.toBasedCategory) (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)

include hb in
/-- **Maps out of the restriction of a value to a smooth chart**: let `N` be the value at `P` of the
left adjoint of pullback along `F`, and let maps out of `P` be seen on `M` over `C`.  There are no
maps out of the restriction of `N` to `b` if there are none out of that of `M` to the fibre
product. -/
theorem subsingleton_hom_pointRestriction {M : qcohHo.obj (op C.deRham)}
    {P : qcohHo.obj (op W.deRham)} {N : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
    {w : M ⟶ (sheafPullback (deRhamMap R)).obj P}
    (hw : ∀ X, Function.Injective fun φ : P ⟶ X => w ≫ (sheafPullback (deRhamMap R)).map φ)
    {η : P ⟶ (sheafPullback (deRhamMap F)).obj (hoObj N)}
    (hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η)
    {I : (QCoh (schemePointsPrestack (pointSpec b)).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : Subsingleton ((sheafPullback (deRhamMap (elementsProj C _))).obj M ⟶
      (sheafPullback (deRhamMap ((LanglandsSpectral.sliceMap (R.comp F) b).comp
        (chartToScheme V b)))).obj (hoObj I))) :
    Subsingleton (hoObj ((pointRestriction V b).app _ N) ⟶ hoObj I) := by
  have := quasicategory_dgAlgebra k
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  have := isEquivalence_sheafPullback_chartToScheme V b
  have w₀ := (LanglandsSpectral.deRhamMap_sliceMap_comp (R.comp F) b).symm
  obtain ⟨M₀, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj V _))
    (hasPointwisePushforward_elementsProj V hb)
    (Prestack.isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap
      (LanglandsSpectral.isPullback_pointsMap_sliceMap (R.comp F) b).flip w₀).flip w₀.symm)
    w₀.symm ((sheafPullback (deRhamMap (chartToScheme V b))).obj (hoObj I))
  obtain ⟨α⟩ := (areNaturallyEquivalent_chartToScheme V b).nonempty_iso_hoFunctor
  -- maps to the pushforward of `I`
  have key : Subsingleton (M ⟶ (sheafPullback (deRhamMap (R.comp F))).obj M₀) :=
    @Function.Injective.subsingleton _ _ _ (h₂ M).1 (by exact h)
  have key' : Subsingleton (hoObj N ⟶ M₀) := by
    refine @Function.Injective.subsingleton _ _
      (fun φ => w ≫ (sheafPullback (deRhamMap R)).map
        (η ≫ (sheafPullback (deRhamMap F)).map φ)) ?_ (by exact key)
    exact (hw _).comp (hη _).1
  have h₃ : Subsingleton ((sheafPullback (deRhamMap (elementsProj V _))).obj (hoObj N) ⟶
      (sheafPullback (deRhamMap (chartToScheme V b))).obj (hoObj I)) :=
    @Function.Surjective.subsingleton _ _ _ key' (h₁ _).2
  exact @Equiv.subsingleton _ _ ((Functor.FullyFaithful.ofFullyFaithful
      (sheafPullback (deRhamMap (chartToScheme V b)))).homEquiv.trans
    ((α.app (hoObj N)).homCongr (Iso.refl _))) h₃

end SatakeTheory.CoarseFunctor

end
