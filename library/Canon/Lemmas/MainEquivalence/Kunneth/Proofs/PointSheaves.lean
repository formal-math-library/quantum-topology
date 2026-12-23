import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearShifts
import Canon.Lemmas.MainEquivalence.Kunneth.ProductValues
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CompactProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafSections

/-!
# Sheaves on the point as graded vector spaces

Sheaves on the point are coproducts of shifts of the unit, which has scalar endomorphisms and no
maps to its other shifts.

## Main results

* `MainEquivalence.isScalarFamily_unitShifts`: the shifts of the unit.
* `MainEquivalence.nonempty_unitShift_iso_tensor`: their tensor products.
* `MainEquivalence.nonempty_iso_of_unit`: functors are determined by the value at the unit.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours linearColours
  monoidalLinearColours commShiftLeftColours commShiftRightColours isTriangulatedColours
  hasCoproductsColours preservesCoproducts_tensorRight

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- The shifts of the unit are invertible. -/
theorem isEquivalence_tensorLeft_unitShift {Y : Prestack k} (i : ℤ) :
    (MonoidalCategory.tensorLeft ((𝟙_ (ColoursQCoh hm Y))⟦i⟧)).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_unit_shift_tensor_iso (hm := hm) (Y := Y) i
  exact isEquivalence_tensorLeft_of_tensorIso e (β_ _ _ ≪≫ e)

/-- Shifts of the unit add up in tensor products. -/
theorem nonempty_unitShift_iso_tensor {Y : Prestack k} {i j m : ℤ} (h : i + j = m) :
    Nonempty ((𝟙_ (ColoursQCoh hm Y))⟦-m⟧ ≅
      (𝟙_ (ColoursQCoh hm Y))⟦-i⟧ ⊗ (𝟙_ (ColoursQCoh hm Y))⟦-j⟧) :=
  ⟨(shiftFunctorAdd' _ (-j) (-i) (-m) (by lia)).app _ ≪≫
    (shiftFunctor _ (-i)).mapIso (λ_ _).symm ≪≫
      (((MonoidalCategory.tensorRight _).commShiftIso (-i)).app (𝟙_ _)).symm⟩

/-- Endomorphisms of the unit over the point are scalars. -/
theorem exists_eq_smul_unit (f : 𝟙_ (ColoursQCoh hm (point k)) ⟶ 𝟙_ _) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (point k)
  obtain ⟨g, hg⟩ := (toColours hm (point k)).map_surjective (e.hom ≫ f ≫ e.inv)
  obtain ⟨c, rfl⟩ := exists_eq_smul_unitObject g
  refine ⟨c, ?_⟩
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hg
  rw [← cancel_epi e.hom, ← cancel_mono e.inv, Category.assoc, ← hg]
  simp

/-- The shifts of sheaves are linear. -/
theorem linear_shiftColours (Y : Prestack k) (n : ℤ) :
    (shiftFunctor (ColoursQCoh hm Y) n).Linear k where
  map_smul f r := (Functor.map_comp _ (unitScalar (scalars hm Y r) _) f).trans
    (congrArg (· ≫ _) (map_unitScalar_shift _ _ n))

/-- **Sheaves on the point** are coproducts of shifts of the unit, which is like a field. -/
theorem isScalarFamily_unitShifts : IsScalarFamily.{u} k fun i : ℤ =>
    (𝟙_ (ColoursQCoh hm (point k)))⟦-i⟧ where
  eq_zero i j h f := by
    let e := (shiftFunctorAdd' (ColoursQCoh hm (point k)) (-i) (i - j) (-j) (by lia)).app (𝟙_ _)
    exact (cancel_mono e.hom).1 (((exists_scalars_unit hm).2.shift (-i) (i - j) (by lia)
      (f ≫ e.hom)).trans Limits.zero_comp.symm)
  eq_smul i f := by
    obtain ⟨g, rfl⟩ := (shiftFunctor _ (-i)).map_surjective f
    obtain ⟨c, rfl⟩ := exists_eq_smul_unit g
    have := linear_shiftColours (hm := hm) (point k) (-i)
    exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩
  compact i := (factorsFiniteSums.{u} _).le_shift (-i) _
    (factorsFiniteSums_of_exactPairing (isPerfectArtinStack_pointPrestack k) (𝟙_ _) (𝟙_ _))
  exists_isColimit V := by
    obtain ⟨J, n, u, hu⟩ := exists_isColimit_unitShifts V
    obtain ⟨n, rfl⟩ : ∃ m : J → ℤ, n = fun j => -m j := ⟨fun j => -n j, by simp⟩
    exact ⟨J, n, u, hu⟩

/-- **Functors on sheaves on the point** are determined by the value at the unit. -/
theorem nonempty_iso_of_unit {C : Type*} [Category* C] [Preadditive C] [Linear k C] [HasShift C ℤ]
    {F G : ColoursQCoh hm (point k) ⥤ C} [F.CommShift ℤ] [G.CommShift ℤ] [F.Additive] [F.Linear k]
    [G.Additive] [G.Linear k] [∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) G]
    (e : F.obj (𝟙_ _) ≅ G.obj (𝟙_ _)) : Nonempty (F ≅ G) :=
  isScalarFamily_unitShifts.nonempty_iso fun i => (F.commShiftIso (-i)).app _ ≪≫
    (shiftFunctor _ (-i)).mapIso e ≪≫ ((G.commShiftIso (-i)).app _).symm

end MainEquivalence

end
