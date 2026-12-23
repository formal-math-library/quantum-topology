import Canon.Lemmas.Supplements.NilpotentTensor.AdjointDuals
import Canon.Lemmas.Supplements.NilpotentTensor.Terms

/-!
# The first term of the upper central series

The first term of the upper central series of a tensor category is its adjoint subcategory.

## Main results

* `Supplements.NilpotentSeries.isTensorSubcategory_adjointSubcategory`
* `Supplements.NilpotentSeries.upperCentralTerm_one`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace Supplements.NilpotentSeries

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- The adjoint subcategory of a category with duals is a tensor subcategory. -/
theorem isTensorSubcategory_adjointSubcategory : IsTensorSubcategory (adjointSubcategory C) :=
  isTensorSubcategory_of_biprod (fun _ h1 _ _ _ _ _ _ => h1)
    (fun hX hY P h1 ht hd hm he hb hs =>
      ht (hX P h1 ht hd hm he hb hs) (hY P h1 ht hd hm he hb hs))
    (fun _ hX => ⟨fun P h1 ht hd hm he hb hs => hd (hX P h1 ht hd hm he hb hs),
      adjointSubcategory_leftDual hX⟩)
    (fun f _ hY P h1 ht hd hm he hb hs => hm f (hY P h1 ht hd hm he hb hs))
    (fun f _ hX P h1 ht hd hm he hb hs => he f (hX P h1 ht hd hm he hb hs))
    fun hX hY P h1 ht hd hm he hb hs =>
      hb (hX P h1 ht hd hm he hb hs) (hY P h1 ht hd hm he hb hs)

/-- The first term of the upper central series is the adjoint subcategory. -/
theorem upperCentralTerm_one : upperCentralTerm C 1 = adjointSubcategory C := by
  refine le_antisymm (fun X hX => ?_) fun X hX => ?_
  · exact hX _ isTensorSubcategory_adjointSubcategory fun Y hY _ P h1 ht hd hm he hb hs => hs Y hY
  · have h := isTensorSubcategory_upperCentralTerm (C := C) 1
    have := h.isClosedUnderSubobjects
    have := h.isClosedUnderQuotients
    exact hX _ h.prop_unit (h.prop_tensor _ _) (fun h' => (h.prop_duals _ h').1)
      (fun f _ => ObjectProperty.prop_of_mono _ f) (fun f _ => ObjectProperty.prop_of_epi _ f)
      h.prop_biprod fun Y hY => upperCentralTerm_succ_tensor 0 Y Yᘁ hY trivial

end Supplements.NilpotentSeries
