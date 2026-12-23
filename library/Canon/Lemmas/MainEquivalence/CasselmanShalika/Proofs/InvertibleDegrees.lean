import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ValueDegrees

/-!
# The unit in one degree is invertible

## Main results

* `SatakeTheory.MainEquivalence.IsUnitIn.exists_inverse`: a crystal over the spectrum of the ground
  field that is the unit in one degree has a tensor inverse.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] preadditiveColours hasShiftColours commShiftLeftColours

/-- **The unit in one degree** is invertible. -/
theorem IsUnitIn.exists_inverse {n : ℤ} {N : sheafColours (ClassicalPrestack.base k).deRham}
    (h : IsUnitIn n N) : ∃ N', Nonempty (N ⊗ N' ≅ 𝟙_ _) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let Y := (ClassicalPrestack.base k).deRham
  obtain ⟨M, ⟨i⟩, ⟨j⟩⟩ := h
  let L : StableHomotopy (Prestack.isStableCategory_qcoh Y) ⥤ ColoursQCoh hm Y := toSheafColours Y
  let : L.CommShift ℤ := (chosenColours hm Y).commShift
  let N₁ : ColoursQCoh hm Y := N
  let e : N₁ ⊗ (𝟙_ (ColoursQCoh hm Y))⟦n⟧ ≅ 𝟙_ (ColoursQCoh hm Y) :=
    ((tensorLeft N₁).commShiftIso n).app (𝟙_ _) ≪≫ (shiftFunctor _ n).mapIso (ρ_ N₁ ≪≫ i.symm) ≪≫
      ((L.commShiftIso n).app M).symm ≪≫ j
  exact ⟨_, ⟨e⟩⟩

end SatakeTheory.MainEquivalence
