import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ElementsPush
import Canon.Lemmas.MainEquivalence.UnitCones.UnitCone
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointElements

/-!
# Cones of the unit along prestacks of smooth elements

Direct images of crystals along the prestack of elements of a functor with smooth elements exist, so
crystals have cones of the unit there.  They commute with the base change of the functor along a
morphism of prestacks in groupoids.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUnitCone_elementsProj`: existence.
* `SatakeTheory.MainEquivalence.keepsCounits_elementsTransport`: base change of direct images.
* `SatakeTheory.MainEquivalence.IsUnitCone.elementsTransport`: base change of the cone of the unit.
-/

universe u

open CategoryTheory Pretriangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh sheafPullback_square)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Base change of cones of the unit, along functors that keep couniversal arrows. -/
theorem IsUnitCone.map_of_keepsCounits {B C D D' : Type*} [Category* B] [Category* C]
    [Category* D] [Category* D'] [Preadditive B] [Limits.HasZeroObject B] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [Preadditive C]
    [Limits.HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {T : C ⥤ B} [T.CommShift ℤ] [T.IsTriangulated] {S : D ⥤ D'} {H : C ⥤ D}
    {H' : B ⥤ D'} {E K : C} (h : IsUnitCone H E K) (e : H ⋙ S ≅ T ⋙ H')
    (he : CoarseFunctor.KeepsCounits e (H.obj E)) : IsUnitCone H' (T.obj E) (T.obj K) :=
  h.map e fun {A ε} hε N => (congrArg Function.Bijective (funext fun f => by simp)).mp
    ((e.app E).homToEquiv.bijective.comp (he ε hε N))

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k} {F : X.obj ⥤ Type u}
  (hF : HasSmoothElements F)

include hF in
/-- Every crystal has a cone of the unit along a prestack of smooth elements. -/
theorem exists_isUnitCone_elementsProj (E : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    ∃ K, IsUnitCone (pullbackCrystals (elementsProj X F)) E K := by
  obtain ⟨R, ⟨adj⟩, -⟩ := exists_rightAdjoint_elementsProj hF
  obtain ⟨K, g, d, hT⟩ := distinguished_cocone_triangle (adj.unit.app E)
  exact ⟨K, _, adj.counit.app _, _, g, d, fun N => (adj.homEquiv N _).symm.bijective,
    adj.left_triangle_components E, hT⟩

variable (T : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {G : Y.obj ⥤ Type u}
  (η : G ≅ T.toFunctor ⋙ F)

/-- Pullbacks along a base change of elements commute. -/
theorem pullbackCrystals_elementsTransport {G : Y.obj ⥤ Type u} (θ : G ⟶ T.toFunctor ⋙ F) :
    pullbackCrystals (elementsProj X F) ⋙ pullbackCrystals (elementsTransport T θ) =
      pullbackCrystals T ⋙ pullbackCrystals (elementsProj Y G) :=
  sheafPullback_square (v := deRhamMap (elementsTransport T θ)) (a := deRhamMap (elementsProj X F))
    (a' := deRhamMap (elementsProj Y G)) (w := deRhamMap T) rfl

include hF in
/-- **Direct images along prestacks of smooth elements change base.** -/
theorem keepsCounits_elementsTransport
    (W : StableHomotopy (isStableCategory_qcoh (elementsPrestack X F).deRham)) :
    CoarseFunctor.KeepsCounits (eqToIso (pullbackCrystals_elementsTransport T η.hom)) W := by
  have := quasicategory_dgAlgebra k
  have sq : CategoryTheory.IsPullback (pointsMap (elementsTransport T η.hom))
      (pointsMap (elementsProj Y G)) (pointsMap (elementsProj X F)) (pointsMap T) :=
    isPullback_nerveMap_elementsMap η
  obtain ⟨M, ε, hε, h⟩ : ∃ (M : StableHomotopy (isStableCategory_qcoh X.deRham))
      (ε : (pullbackCrystals (elementsProj X F)).obj M ⟶ W), _ ∧ _ :=
    CoarseFunctor.exists_couniversal_of_leftFibration
      (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj X F))
      (hasPointwisePushforward_elementsProj hF) (Prestack.isPullback_dgPointsMap_of_points
        (isPullback_points_deRhamMap sq rfl) rfl) rfl W
  refine CoarseFunctor.keepsCouniversal_of_one hε fun N => ?_
  rw [eqToIso.inv, eqToHom_app]
  exact h N

variable {K : StableHomotopy (isStableCategory_qcoh X.deRham)}

include hF η in
/-- **Cones of the unit sheaf along prestacks of smooth elements change base.** -/
theorem IsUnitCone.elementsTransport
    (h : IsUnitCone (pullbackCrystals (elementsProj X F)) (CoarseFunctor.unitObject X.deRham) K) :
    IsUnitCone (pullbackCrystals (elementsProj Y G)) (CoarseFunctor.unitObject Y.deRham)
      ((pullbackCrystals T).obj K) := by
  obtain ⟨_, _⟩ : ∃ _ : (pullbackCrystals T).CommShift ℤ, (pullbackCrystals T).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  rw [← CoarseFunctor.hoPull_obj_unitObject (deRhamMap T)]
  exact h.map_of_keepsCounits (eqToIso (pullbackCrystals_elementsTransport T η.hom))
    (keepsCounits_elementsTransport hF T η _)

end SatakeTheory.MainEquivalence

end
