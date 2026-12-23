import Canon.Lemmas.Supplements.NilpotentTensor.AdjointDuals
import Canon.Lemmas.Supplements.NilpotentTensor.Terms
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# The upper central series of a semisimple category

In a semisimple category every tensor subcategory is closed under extensions. So the upper central
series agrees with the series that is formed with tensor Serre subcategories.

## Main results

* `Supplements.NilpotentSeries.IsTensorSubcategory.isSerreTensorSubcategory`
* `Supplements.NilpotentSeries.upperCentralTerm_eq_adjointSeries`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

universe v u

namespace Supplements.NilpotentSeries

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] [TensorCat.IsSemisimple C]

/-- In a semisimple category every tensor subcategory is a tensor Serre subcategory. -/
theorem IsTensorSubcategory.isSerreTensorSubcategory {P : ObjectProperty C}
    (hP : IsTensorSubcategory P) : P.IsSerreTensorSubcategory := by
  have := hP.isClosedUnderSubobjects
  have := hP.isClosedUnderQuotients
  refine ⟨?_, hP.isMonoidal, hP.prop_duals⟩
  exact
    { exists_zero := ⟨0, isZero_zero C, P.prop_of_mono (0 : (0 : C) ⟶ 𝟙_ C) hP.prop_unit⟩
      prop_of_mono := fun f _ hY => P.prop_of_mono f hY
      prop_of_epi := fun f _ hX => P.prop_of_epi f hX
      prop_X₂_of_shortExact := fun {S} hS h₁ h₃ => by
        have := hS.epi_g
        have := TensorCat.IsSemisimple.isSplitEpi_of_epi S.g
        let s : S.Splitting := ShortComplex.Splitting.ofExactOfSection _ hS.exact (section_ S.g)
          (IsSplitEpi.id _) hS.mono_f
        exact hP.prop_of_iso s.isoBinaryBiproduct.symm (hP.prop_biprod h₁ h₃) }

/-- In a semisimple category the upper central series agrees with the series that is formed with
tensor Serre subcategories. -/
theorem upperCentralTerm_eq_adjointSeries (n : ℕ) : upperCentralTerm C n = adjointSeries C n := by
  refine le_antisymm (upperCentralTerm_le_adjointSeries n) ?_
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact fun X hX =>
      hX _ (isTensorSubcategory_upperCentralTerm (n + 1)).isSerreTensorSubcategory
        fun Y hY hn Q _ h => h Y hY (ih Y hn)

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- A semisimple category is nilpotent exactly when some term of the series that is formed with
tensor Serre subcategories consists of the direct sums of copies of the unit object. -/
theorem isUpperCentralNilpotent_iff_exists_adjointSeries :
    IsUpperCentralNilpotent C ↔ ∃ n : ℕ, ∀ X : C, adjointSeries C n X ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  exists_congr fun n => by rw [upperCentralTerm_eq_adjointSeries]

end Supplements.NilpotentSeries
