/-
Additive and linear whiskering in a bicategory.
-/
import Canon.Bicategory.Preadditive
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.CategoryTheory.Bicategory.Linear.Completion

/-!
# Bicategories with additive whiskering

In a bicategory whose categories of 1-morphisms are preadditive, whiskering may be asked to be
additive.  The library says so in `Bicategory.LocallyPreadditive`, in
`Bicategory.WhiskeringAdditive` and, with scalars from a commutative ring, in `BicategoryLinear`.
The first two are one notion, and it is the third over the integers.

## Main results

* `SharedLemmasB.AdditiveWhiskering.whiskeringAdditive_iff`: the two additive notions agree.
* `SharedLemmasB.AdditiveWhiskering.locallyPreadditive`: a linear bicategory has additive whiskering.
* `SharedLemmasB.AdditiveWhiskering.bicategoryLinear_int_iff`: over the integers nothing more is
  asked.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory

namespace SharedLemmasB.AdditiveWhiskering

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The two ways to say that whiskering is additive agree. -/
theorem whiskeringAdditive_iff : WhiskeringAdditive B ↔ LocallyPreadditive B :=
  ⟨fun h => ⟨h.whiskerLeft_add, h.add_whiskerRight⟩,
    fun h => ⟨h.whiskerLeft_add, h.add_whiskerRight⟩⟩

/-- In a bicategory that is linear over a commutative ring, whiskering is additive. -/
theorem locallyPreadditive (k : Type w) [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]
    [h : BicategoryLinear k B] : LocallyPreadditive B :=
  ⟨h.whiskerLeft_add, h.add_whiskerRight⟩

/-- Over the integers a bicategory is linear exactly when whiskering is additive. -/
theorem bicategoryLinear_int_iff : BicategoryLinear ℤ B ↔ LocallyPreadditive B := by
  refine ⟨fun _ => locallyPreadditive ℤ, fun h => ⟨h.whiskerLeft_add, fun f _ _ r η => ?_,
    h.add_whiskerRight, fun r η f => ?_⟩⟩
  · exact map_zsmul (AddMonoidHom.mk' (f ◁ ·) (h.whiskerLeft_add f)) r η
  · exact map_zsmul (AddMonoidHom.mk' (· ▷ f) fun η θ => h.add_whiskerRight η θ f) r η

end SharedLemmasB.AdditiveWhiskering
