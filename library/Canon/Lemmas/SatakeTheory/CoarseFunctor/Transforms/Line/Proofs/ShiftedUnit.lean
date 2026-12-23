import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.TensorShift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Crystals

/-!
# Tensor products with shifts of the unit crystal

## Main results

* `SatakeTheory.Transforms.Crystals.nonempty_tensorRight_shift_iso`: tensoring with a shift of the
  unit is the shift.
* `SatakeTheory.Transforms.Crystals.nonempty_tensorRight_pull_iso`: so is tensoring with its inverse
  image.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry

namespace SatakeTheory.Transforms.Crystals

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- **Tensoring with a shift of the unit crystal** is the shift, naturally. -/
theorem nonempty_tensorRight_shift_iso (n : ℤ) :
    Nonempty (tensorRight ((𝟙_ (Crystals X))⟦n⟧) ≅ shiftFunctor (Crystals X) n) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨i⟩ : Nonempty (tensorLeft (𝟙_ (Crystals X)) ⋙ shiftFunctor (Crystals X) n ≅
      tensorLeft ((𝟙_ (Crystals X))⟦n⟧)) :=
    nonempty_tensorLeft_shift (hm := isCoCartesianFamily_moduleFamilyProj k) (Y := X.deRham) _ n
  exact ⟨(BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫ i.symm ≪≫
    Functor.isoWhiskerRight (leftUnitorNatIso _) _ ≪≫ Functor.leftUnitor _⟩

variable {X} in
/-- Tensoring with inverse images of shifts of the unit. -/
theorem nonempty_tensorRight_pull_iso {E : ClassicalPrestack k}
    (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory) (n : ℤ) :
    Nonempty (tensorRight ((pull s).obj ((𝟙_ (Crystals X))⟦n⟧)) ≅ shiftFunctor (Crystals E) n) :=
  (nonempty_tensorRight_shift_iso E n).map fun i => (tensoringRight (Crystals E)).mapIso
    (((pull s).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso (pull s)).symm) ≪≫ i

end SatakeTheory.Transforms.Crystals
