import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ColourFunctors
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.RestrictedFunctors

/-!
# Restrictions of functors to sheaves, in terms of colours

The values of a functor to sheaves have inverse images in each degree. If the functor is an inverse
image tensored with a fixed sheaf, so are these, in terms of colours.

## Main definition

* `SatakeTheory.CoarseFunctor.restrictedFunctor`: inverse images of values in one degree.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_restrictedFunctor_iso`: on inverse images.
* `SatakeTheory.CoarseFunctor.nonempty_tensor_restrictedFunctor_iso`: tensored with a sheaf.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {W Y Z T : Prestack k}
  (G : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Z))
  (r : W ⟶ Z) (q : ℤ)

/-- The inverse images of the values of a functor to sheaves, in one degree, in terms of colours. -/
abbrev restrictedFunctor : ColoursQCoh hm Y ⥤ ColoursQCoh hm W :=
  (toColours hm Y).inv ⋙ (G ⋙ shiftFunctor _ q ⋙ hoPull r) ⋙ toColours hm W

variable {G} in
/-- Values of such functors. -/
theorem nonempty_restrictedFunctor_values_iso {S : Prestack k} {p : Y ⟶ S} (V : ColoursQCoh hm Y)
    {P : StableHomotopy (isStableCategory_qcoh S) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
    (γ : hoPull p ⋙ tensorClass (toSkeleton V) ⋙ G ≅ P) {M : Type*} [Category* M]
    (H : StableHomotopy (isStableCategory_qcoh W) ⥤ M) :
    Nonempty (toColours hm S ⋙ (pullbackColourMap hm p ⋙ tensorRight V) ⋙
      restrictedFunctor hm G r q ⋙ (toColours hm W).inv ⋙ H ≅
        (P ⋙ shiftFunctor _ q ⋙ hoPull r) ⋙ H) := by
  obtain ⟨a⟩ := nonempty_pull_tensor_toColours_iso p V
  exact ⟨transportedValuesIso (T := toColours hm S) (Y := toColours hm Y) (toColours hm W)
    (A := hoPull p ⋙ tensorClass (toSkeleton V)) (A' := pullbackColourMap hm p ⋙ tensorRight V)
    (B := P ⋙ shiftFunctor _ q ⋙ hoPull r) (Φ := G ⋙ shiftFunctor _ q ⋙ hoPull r) H
    (a ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (BraidedCategory.tensorLeftIsoTensorRight V)))
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ γ)
      (shiftFunctor _ q ⋙ hoPull r))⟩

variable {G q} {p : Y ⟶ T} {f : Z ⟶ T} {c : SheafClasses Z} {u : SheafClasses (Prestack.point k)}
  (hu : ∀ Y : Prestack k, Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) q ≅
    tensorClass (pullbackClass (Prestack.toPoint Y) u))) {V : ColoursQCoh hm W}
  (hV : toSkeleton V = pullbackClass r c * pullbackClass (Prestack.toPoint W) u)

include hu hV

/-- **Restrictions of functors** that are inverse images tensored with a sheaf. -/
theorem nonempty_restrictedFunctor_iso (α : hoPull p ⋙ G ≅ hoPull f ⋙ tensorClass c) :
    Nonempty (pullbackColourMap hm p ⋙ restrictedFunctor hm G r q ≅
      pullbackColourMap hm (r ≫ f) ⋙ tensorLeft V) := by
  obtain ⟨i⟩ := nonempty_comp_shift_hoPull_iso α r hu
  rw [← hV] at i
  exact nonempty_colours_iso _ ((Functor.associator _ _ _).symm ≪≫ i)

/-- The same for inverse images tensored with a sheaf on the source. -/
theorem nonempty_tensor_restrictedFunctor_iso (M : ColoursQCoh hm Y)
    (α : hoPull p ⋙ tensorClass (toSkeleton M) ⋙ G ≅ hoPull f ⋙ tensorClass c) :
    Nonempty (pullbackColourMap hm p ⋙ tensorRight M ⋙ restrictedFunctor hm G r q ≅
      pullbackColourMap hm (r ≫ f) ⋙ tensorLeft V) := by
  obtain ⟨i⟩ := nonempty_comp_shift_hoPull_iso α r hu
  rw [← hV] at i
  exact nonempty_colours_tensor_iso _ M (Functor.isoWhiskerLeft (hoPull p)
    (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫ i)

end SatakeTheory.CoarseFunctor

end
