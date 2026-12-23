import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noetherian modules of maps

In a linear triangulated category with a compact generator, the maps from the compact objects to the
shifts of the generator form noetherian modules, if those from the generator do.

## Main results

* `SatakeTheory.MainEquivalence.noetherianMapsTo_of_factorsFiniteSums`: the theorem.
-/

universe w v

open CategoryTheory Limits Pretriangulated CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

namespace SatakeTheory.MainEquivalence

variable (A : Type*) [CommRing A] {B : Type*} [Category.{v} B] [Preadditive B] [Linear A B]
  [HasZeroObject B] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (U : B)

/-- The objects from which the maps to the shifts of `U` form noetherian modules. -/
def noetherianMapsTo : ObjectProperty B := fun Z => ∀ n : ℤ, IsNoetherian A (Z ⟶ U⟦n⟧)

variable {A U}

instance : (noetherianMapsTo A U).IsStableUnderRetracts where
  of_retract r h n :=
    have := h n
    isNoetherian_of_surjective (Linear.leftComp A _ r.i) (LinearMap.range_eq_top.2 fun f =>
      ⟨r.r ≫ f, r.retract_assoc f⟩)

instance [∀ n : ℤ, (shiftFunctor B n).Linear A] : (noetherianMapsTo A U).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n => by
    have : Subsingleton ((0 : B) ⟶ U⟦n⟧) := ⟨fun f g => (isZero_zero B).eq_of_src f g⟩
    infer_instance⟩
  isStableUnderShiftBy m := ⟨fun Z h n => by
    have := h (n - m)
    let i : (U⟦n - m⟧)⟦m⟧ ≅ U⟦n⟧ := (shiftFunctorAdd' B (n - m) m n (sub_add_cancel n m)).symm.app U
    refine isNoetherian_of_surjective
      ((Linear.rightComp A _ i.hom).comp ((shiftFunctor B m).mapLinearMap A))
        (LinearMap.range_eq_top.2 fun f => ?_)
    obtain ⟨g, hg⟩ := (shiftFunctor B m).map_surjective (f ≫ i.inv)
    exact ⟨g, (congrArg (· ≫ i.hom) hg).trans (by simp)⟩⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    have := h₁ n
    have := h₃ n
    refine isNoetherian_of_range_eq_ker (Linear.leftComp A (U⟦n⟧) T.mor₂)
      (Linear.leftComp A (U⟦n⟧) T.mor₁) (le_antisymm ?_ fun f hf => ?_)
    · rintro _ ⟨f, rfl⟩
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) (comp_distTriang_mor_zero₁₂ _ hT)).trans zero_comp)
    · obtain ⟨g, hg⟩ := T.yoneda_exact₂ hT f hf
      exact ⟨g, hg.symm⟩

/-- **The maps from a compact object to the shifts of a compact generator** form noetherian modules,
if those from the generator do. -/
theorem noetherianMapsTo_of_factorsFiniteSums [IsTriangulated B] [HasCoproducts.{w} B]
    [LocallySmall.{w} B] [∀ n : ℤ, (shiftFunctor B n).Linear A] (hU : factorsFiniteSums.{w} B U)
    (hgen : ∀ X, (∀ (n : ℤ) (f : U⟦n⟧ ⟶ X), f = 0) → IsZero X) (hUU : noetherianMapsTo A U U) :
    factorsFiniteSums.{w} B ≤ noetherianMapsTo A U := fun _ hZ =>
  prop_of_factorsFiniteSums.{w} (fun _ : PUnit.{w + 1} => U) _ (fun _ => hU) (fun _ => hUU)
    (fun X hX => hgen X (hX .unit)) hZ

end SatakeTheory.MainEquivalence
