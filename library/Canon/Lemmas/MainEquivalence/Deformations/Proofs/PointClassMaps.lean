import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PowerParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# Maps from products with the class of a point

Let `G` be a crystal on a curve `X` whose maps are seen at a point `z`. The same is then true for
the products of sheaves on `Y × X_dR` with the inverse image of `G`.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_pointSection`: the section of a point is a base change.
* `SatakeTheory.MainEquivalence.IsPointClass.map_bijective`: maps are seen at the point.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
  LanglandsSpectral LanglandsStatement SatakeTheory.Tori Functor.LaxMonoidal
open SatakeTheory.CoarseFunctor (isUniversallyLeftAdjointable_toTuples leftFibrations_toTuples)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A functor with a universal isomorphism to the image of an object is bijective on the maps from
this object. -/
theorem bijective_map_of_isUniversalArrowTo {C D : Type*} [Category* C] [Category* D] {P : D ⥤ C}
    {M : C} {N N' : D} {η : M ⟶ P.obj N} [IsIso η] (h : P.IsUniversalArrowTo η) (i : N' ≅ N)
    (W : D) : Function.Bijective (P.map : (N' ⟶ W) → _) := by
  have h' := (Functor.IsUniversalArrowTo.precomp_iff (η ≫ P.map i.inv) (𝟙 _)).1 (by
    rwa [Category.comp_id, Functor.IsUniversalArrowTo.postcomp_iff]) W
  simpa only [Category.id_comp] using h'

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The section of a point of the curve is a base change of the point. -/
theorem isPullback_pointSection (Y : Prestack k) (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) :
    IsPullback (Hom.points (toPoint Y)) (Hom.points (pointSection Y z)) (Hom.points z)
      (Hom.points (prod.snd Y (tuplesDeRham X PUnit.{u + 1}))) := by
  have h₁ : Hom.points (pointSection Y z) ≫ Hom.points (prod.fst Y _) = 𝟙 Y.points :=
    congrArg (fun m : Y ⟶ Y => Hom.points m) (pointSection_fst Y z)
  have h₂ : Hom.points z ≫ (tuplesDeRham X PUnit.{u + 1}).proj = (point k).proj := Hom.points_proj z
  refine IsPullback.of_bot (v₂₁ := Hom.points (prod.fst Y (tuplesDeRham X PUnit.{u + 1})))
    (v₂₂ := (tuplesDeRham X PUnit.{u + 1}).proj) (h₃₁ := Y.proj) ?_ ?_ ?_
  · rw [h₁, h₂]
    have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
    exact IsPullback.of_vert_isIso ⟨(Hom.points_proj _).trans (Category.id_comp _).symm⟩
  · exact congrArg (fun m : Y ⟶ tuplesDeRham X PUnit.{u + 1} => Hom.points m)
      (pointSection_snd Y z).symm
  · exact LanglandsTheory.isPullback_points_prodSnd Y _

end

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}} {G : sheafColours (tuplesDeRham X PUnit.{u + 1})}
  {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G} {χ : G ⟶ (constantColour _).obj ℓ} {Y : Prestack k}

/-- **Maps from products with the class of a point** are seen at the point. -/
theorem IsPointClass.map_bijective (h : IsPointClass z τ χ)
    (E F : sheafColours (prod Y (tuplesDeRham X PUnit.{u + 1}))) : Function.Bijective
      ((colourPullback (pointSection Y z)).map :
        (E ⊗ (colourPullback (prod.snd Y _)).obj G ⟶ F) → _) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (pointSection_snd Y z).symm
  have hu := isUniversalArrowTo_pullback_tensor (isUniversallyLeftAdjointable_toTuples X z)
    (leftFibrations_toTuples X z) (isPullback_pointSection Y z) (fun A => ⟨_, he A⟩)
    h.isUniversalArrowTo_id E
  exact bijective_map_of_isUniversalArrowTo hu (β_ _ _) F

end SatakeTheory.MainEquivalence
