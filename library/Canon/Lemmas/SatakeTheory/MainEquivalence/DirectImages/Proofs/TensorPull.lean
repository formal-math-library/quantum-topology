import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Tensor products with pullbacks

Let `i : S ⟶ Y` be a map of prestacks and `N` a sheaf on `S`. The tensor product of `N` with the
pullback of a sheaf on `Y` is an exact functor of this sheaf.

## Main definition and results

* `SatakeTheory.MainEquivalence.tensorPull`: this functor.
* `SatakeTheory.MainEquivalence.exists_isTriangulated_tensorPull`
* `SatakeTheory.MainEquivalence.nonempty_tensorPull_shift_iso`: it commutes with shifts of `N`.
-/

noncomputable section

universe u

open CategoryTheory SSet DerivedGeometry InfinityCat MonoidalCategory
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack Triangulated LanglandsSpectral
  LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {S Y : Prestack k}

/-- The functor that takes a sheaf on `Y` to the tensor product of `N` with its pullback. -/
abbrev tensorPull (i : S ⟶ Y) (N : StableHomotopy (isStableCategory_qcoh S)) :
    StableHomotopy (isStableCategory_qcoh Y) ⥤ ColoursQCoh hm S :=
  toColours hm Y ⋙ pullbackColourMap hm i ⋙ tensorLeft ((toColours hm S).obj N)

variable (i : S ⟶ Y) (N : StableHomotopy (isStableCategory_qcoh S))

/-- Tensor products with pullbacks are exact. -/
theorem exists_isTriangulated_tensorPull :
    ∃ _ : (tensorPull hm i N).CommShift ℤ, (tensorPull hm i N).IsTriangulated :=
  let : (toColours hm Y).CommShift ℤ := (chosenColours hm Y).commShift
  have : (toColours hm Y).IsTriangulated := (chosenColours hm Y).isTriangulated
  ⟨inferInstance, inferInstance⟩

/-- Tensor products with pullbacks commute with shifts. -/
theorem nonempty_tensorPull_shift_iso (j : ℤ) (K : StableHomotopy (isStableCategory_qcoh Y)) :
    Nonempty ((tensorPull hm i (N⟦j⟧)).obj K ≅ ((tensorPull hm i N).obj K)⟦j⟧) :=
  let : (toColours hm S).CommShift ℤ := (chosenColours hm S).commShift
  let K' := (pullbackColourMap hm i).obj ((toColours hm Y).obj K)
  ⟨(tensorRight K').mapIso (((toColours hm S).commShiftIso j).app N) ≪≫
    ((tensorRight K').commShiftIso j).app _⟩

end SatakeTheory.MainEquivalence
