import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartCompact
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush

/-!
# Pushforward of crystals from a smooth chart

Let a point `b` of a prestack in groupoids have a coproduct with every point, smooth over it.  Then
pushforward of crystals from the chart of `b` is computed at each dg point, as on the chart of every
point it comes from a smooth map of affine schemes.

## Main results

* `SatakeTheory.CoarseFunctor.hasPointwisePushforward_elementsProj`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (dgPoints.algebra)
open SatakeTheory.CoarseFunctor.Vanishing

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] (X : ClassicalPrestack k)

/-- The elements of the maps out of a point, in a larger universe. -/
def liftedMaps (b : X.obj) : (coyoneda.obj (op b)).Elements ⥤ (X.mapsFrom b).Elements where
  obj x := ⟨x.1, ⟨x.2⟩⟩
  map f := ⟨f.1, congrArg ULift.up f.2⟩

/-- Nothing changes but the universe. -/
theorem isIso_nerveMap_liftedMaps (b : X.obj) : IsIso (nerveMap (liftedMaps X b)) :=
  let G : (X.mapsFrom b).Elements ⥤ (coyoneda.obj (op b)).Elements :=
    { obj := fun x => ⟨x.1, x.2.down⟩
      map := fun f => ⟨f.1, congrArg ULift.down f.2⟩ }
  ⟨nerveMap G, rfl, rfl⟩

/-- The chart of a point, as a prestack and as a space of dg points. -/
theorem exists_isPullback_slicePoints (b : X.obj) :
    ∃ i, IsPullback i
      (Prestack.dgPointsMap (deRhamMap (elementsProj X (coyoneda.obj (op b))))) (slicePoints X b)
        (𝟙 (Prestack.dgPoints X.deRham : SSet.{u + 1})) := by
  have := isIso_nerveMap_liftedMaps X b
  have hl : IsPullback (nerveMap (liftedMaps X b)) (pointsMap (elementsProj X _))
      (nerveMap (CategoryOfElements.π (X.mapsFrom b))) (𝟙 (nerve X.obj)) :=
    @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ ‹_› (IsIso.id _) ⟨rfl⟩
  have h := (isPullback_dgPointsMap_classicalPoints
    (elementsProj X (coyoneda.obj (op b)))).paste_horiz hl
  have h' : IsPullback (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π
      (X.mapsFrom b)))) (slicePoints X b) _ _ := (IsPullback.of_hasPullback _ _).flip
  have e : classicalPoints X ≫ 𝟙 (nerve X.obj) = classicalPoints X := Category.comp_id _
  refine ⟨h'.lift _ _ (h.w.trans (congrArg _ e)), IsPullback.of_right ?_ ?_ h'⟩
  · rw [h'.lift_fst, Category.id_comp]
    exact e ▸ h
  · rw [h'.lift_snd, Category.comp_id]

variable [CharZero k] [Quasicategory (DGAlgebra k)] {b : X.obj}
  (hb : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hb in
/-- **Pushforward of crystals from a smooth chart is pointwise.** -/
theorem hasPointwisePushforward_elementsProj :
    Prestack.HasPointwisePushforward (deRhamMap (elementsProj X (coyoneda.obj (op b)))) := by
  obtain ⟨i, hi⟩ := exists_isPullback_slicePoints X b
  have h := hasCompactUnits_slicePoints X id b hb (j := 𝟙 _) (leftHornInclusions.rlp.id_mem _)
    (fun x => ⟨_, ⟨𝟙 _⟩⟩) hi
  rw [Category.id_comp] at h
  exact (exists_pushforward_of_hasCompactUnits _ (Prestack.leftFibrations_dgPointsMap _
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _))) h).1

end SatakeTheory.CoarseFunctor

end
