import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses

/-!
# Shifts of sheaves as tensor products

## Main results

* `SatakeTheory.MainEquivalence.nonempty_shift_iso_tensorLeft`: the shift of a sheaf on a prestack is
  its tensor product with the shift of the structure sheaf.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry LanglandsSpectral.RankOne
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftRightColours commShiftLeftColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The shift is the tensor product with the shift of the structure sheaf.** -/
theorem nonempty_shift_iso_tensorLeft (O : Prestack k) :
    Nonempty (shiftFunctor (ColoursQCoh hm O) (1 : ℤ) ≅ tensorLeft ((𝟙_ _)⟦(1 : ℤ)⟧)) := by
  obtain ⟨i⟩ := nonempty_colours_shift_iso hm O
  let P : ColoursQCoh hm O := (𝟙_ _)⟦(1 : ℤ)⟧
  let e : P ⊗ (𝟙_ _)⟦(-1 : ℤ)⟧ ≅ 𝟙_ _ := i.app P ≪≫ shiftShiftNeg _ (1 : ℤ)
  let j : tensorRight P ⋙ shiftFunctor _ (-1 : ℤ) ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ i.symm ≪≫ (tensorRightTensor _ _).symm ≪≫
      (curriedTensor _).flip.mapIso e ≪≫ rightUnitorNatIso _
  exact ⟨(BraidedCategory.tensorLeftIsoTensorRight P ≪≫ (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (neg_add_cancel 1)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j _ ≪≫
        Functor.leftUnitor _).symm⟩

end SatakeTheory.MainEquivalence
