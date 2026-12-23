import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Supplements.NilpotentTensor.Terms

/-!
# The upper central series under monoidal functors

Let `F : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with duals. The
objects that `F` sends into a tensor subcategory of `D` form a tensor subcategory of `C`. If `F`
sends simple objects to simple objects, then it sends every term of the upper central series of `C`
into the corresponding term for `D`.

## Main results

* `Supplements.NilpotentSeries.upperCentralTerm_le_inverseImage`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v v' u u'

namespace Supplements.NilpotentSeries

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] {D : Type u'} [Category.{v'} D] [Abelian D] [MonoidalCategory D]
  [RightRigidCategory D] [LeftRigidCategory D]

omit [Abelian C] in
/-- A tensor subcategory contains every right dual and every left dual of each of its objects. -/
theorem IsTensorSubcategory.prop_of_exactPairing {P : ObjectProperty C} (hP : IsTensorSubcategory P)
    (X Y : C) [ExactPairing X Y] : P X ↔ P Y :=
  ⟨fun h => hP.prop_of_iso (rightDualIso inferInstance ‹ExactPairing X Y›) (hP.prop_duals X h).1,
    fun h => hP.prop_of_iso (leftDualIso inferInstance ‹ExactPairing X Y›) (hP.prop_duals Y h).2⟩

variable (F : C ⥤ D) [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The objects that an exact monoidal functor sends into a tensor subcategory form a tensor
subcategory. -/
theorem isTensorSubcategory_inverseImage {Q : ObjectProperty D} (hQ : IsTensorSubcategory Q) :
    IsTensorSubcategory (Q.inverseImage F) := by
  have := hQ.isClosedUnderSubobjects
  have := hQ.isClosedUnderQuotients
  have := F.additive_of_preserves_binary_products
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  refine isTensorSubcategory_of_biprod (hQ.prop_of_iso (Functor.Monoidal.εIso F) hQ.prop_unit)
    (fun {X Y} hX hY => hQ.prop_of_iso (Functor.Monoidal.μIso F X Y) (hQ.prop_tensor _ _ hX hY))
    (fun X hX => ⟨?_, ?_⟩) (fun f _ hY => Q.prop_of_mono (F.map f) hY)
    (fun f _ hX => Q.prop_of_epi (F.map f) hX)
    fun {X Y} hX hY => hQ.prop_of_iso (F.mapBiprod X Y).symm (hQ.prop_biprod hX hY)
  · have : ExactPairing (F.obj X) (F.obj Xᘁ) := Functor.Monoidal.mapExactPairing F X Xᘁ
    exact (hQ.prop_of_exactPairing (F.obj X) (F.obj Xᘁ)).1 hX
  · have : ExactPairing (F.obj (ᘁX)) (F.obj X) := Functor.Monoidal.mapExactPairing F (ᘁX) X
    exact (hQ.prop_of_exactPairing (F.obj (ᘁX)) (F.obj X)).2 hX

/-- An exact monoidal functor that sends simple objects to simple objects sends every term of the
upper central series into the corresponding term. -/
theorem upperCentralTerm_le_inverseImage (hF : ∀ X : C, Simple X → Simple (F.obj X)) :
    ∀ n : ℕ, upperCentralTerm C n ≤ (upperCentralTerm D n).inverseImage F
  | 0 => fun _ _ => trivial
  | n + 1 => fun Y hY => hY _ (isTensorSubcategory_inverseImage F
      (isTensorSubcategory_upperCentralTerm (n + 1))) fun X hX hn => by
    have : ExactPairing (F.obj X) (F.obj Xᘁ) := Functor.Monoidal.mapExactPairing F X Xᘁ
    exact (isTensorSubcategory_upperCentralTerm (n + 1)).prop_of_iso (Functor.Monoidal.μIso F X Xᘁ)
      (upperCentralTerm_succ_tensor n (F.obj X) (F.obj Xᘁ) (hF X hX)
        (upperCentralTerm_le_inverseImage hF n X hn))

end Supplements.NilpotentSeries
