import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Objects with maps in degree zero only

In a triangulated category we consider pairs of objects without maps to other shifts, and the
compact objects `N` such that the objects to which `N` maps in degree zero only generate the
category. Dually there are the objects `M` such that the compact objects that map to `M` in degree
zero only generate.

## Main definitions

* `MainEquivalence.MapsInDegreeZero`: all maps to other shifts are zero.
* `MainEquivalence.degreeZeroSources`, `MainEquivalence.degreeZeroTargets`: objects with generators.
-/

universe w

open CategoryTheory Limits Pretriangulated CategoryTheory.Triangulated.CompactThick

namespace MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]

/-- Every map from `N` to a shift of `M`, other than `M` itself, is zero. -/
def MapsInDegreeZero (N M : C) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ f : N ⟶ M⟦n⟧, f = 0

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Shifts keep this property. -/
theorem MapsInDegreeZero.shift {N M : C} (h : MapsInDegreeZero N M) (m : ℤ) :
    MapsInDegreeZero (N⟦m⟧) (M⟦m⟧) := fun n hn f => by
  obtain ⟨g, hg⟩ := (shiftFunctor C m).map_surjective (f ≫ (shiftComm M m n).hom)
  rw [h n hn g, Functor.map_zero] at hg
  exact (cancel_mono (shiftComm M m n).hom).1 (hg.symm.trans zero_comp.symm)

variable [HasZeroObject C] [Pretriangulated C]

variable (C) in
/-- The compact objects for which the objects to which they map in degree zero only generate. -/
def degreeZeroSources : ObjectProperty C :=
  fun N => factorsFiniteSums.{w} C N ∧
    ∀ F, ObjectProperty.localizingClosure.{w} (MapsInDegreeZero N) F

variable (C) in
/-- The objects for which the compact objects that map to them in degree zero only generate. -/
def degreeZeroTargets : ObjectProperty C :=
  fun M => ∀ F, ObjectProperty.localizingClosure.{w}
    (fun N => factorsFiniteSums.{w} C N ∧ MapsInDegreeZero N M) F

variable [HasCoproducts.{w} C]

instance : (degreeZeroSources.{w} C).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun _ ⟨hN, h⟩ => ⟨ObjectProperty.le_shift _ m _ hN, fun F Q hQ hm =>
    h F Q hQ fun M hM => (Q.prop_shift_iff_of_isStableUnderShift M m).1 (hm _ (hM.shift m))⟩⟩

instance : (degreeZeroTargets.{w} C).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun _ h F Q hQ hm => h F Q hQ fun N ⟨hN, hM⟩ =>
    (Q.prop_shift_iff_of_isStableUnderShift N m).1
      (hm _ ⟨ObjectProperty.le_shift _ m _ hN, hM.shift m⟩)⟩

end MainEquivalence
