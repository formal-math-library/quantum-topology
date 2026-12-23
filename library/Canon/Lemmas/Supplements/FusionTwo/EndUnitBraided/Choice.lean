/-
The braiding of the endomorphisms of the unit through any identification of the two unitors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwapChoice
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided

/-!
# The braiding of the endomorphisms of the unit does not depend on a choice

* `AdditionalLemmas.EndUnit.endUnitBraided_braiding`, `AdditionalLemmas.EndUnit.reverseBraiding_endSwapBraided`:
  every identification `θ` of the left and the right unitor of the unit gives the braiding of
  `Supplements.endUnitBraided`.
* `AdditionalLemmas.EndUnit.mop_braiding`: in the order of functions this braiding is the interchange.
-/

universe w v u

open CategoryTheory Bicategory MonoidalOpposite

namespace AdditionalLemmas.EndUnit

open HigherFusion.UnitBraiding Supplements

/-- Two braidings of a monoidal category are equal if their isomorphisms are. -/
theorem braidedCategory_ext {D : Type*} [Category D] [MonoidalCategory D]
    {b b' : BraidedCategory D} (h : b.braiding = b'.braiding) : b = b' := by
  cases b
  cases b'
  congr

variable {B : Type u} [Bicategory.{w, v} B] (MB : MonoidalBicategory B)
  (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)

/-- The braiding of `f` and `g` is the inverse of the interchange of `g` and `f`, for every
identification of the two unitors of the unit. -/
theorem endUnitBraided_braiding (f g : EndMonoidal MB.tensorUnit.unit) :
    (endUnitBraided MB).braiding f g = (MB.tensorUnit.endSwap θ g f).symm :=
  congrArg Iso.symm (endSwap_eq_endSwap MB.tensorUnit θ _ g f)

/-- Every identification of the two unitors of the unit gives the same braided category of
endomorphisms of the unit. -/
theorem reverseBraiding_endSwapBraided :
    @reverseBraiding _ _ _ (endSwapBraided MB.tensorUnit θ) = endUnitBraided MB :=
  braidedCategory_ext (funext fun f => funext fun g => (endUnitBraided_braiding MB θ f g).symm)

/-- **The braiding in the order of functions**: when the tensor product of `f` and `g` is `f` after
`g`, their braiding is the interchange from `(f ⊗ 1) ∘ (1 ⊗ g)` to `(1 ⊗ g) ∘ (f ⊗ 1)`, that is,
from `(1 ⊗ g) ≫ (f ⊗ 1)` to `(f ⊗ 1) ≫ (1 ⊗ g)`. -/
theorem mop_braiding (f g : EndMonoidal MB.tensorUnit.unit) :
    letI := endUnitBraided MB
    (BraidedCategory.braiding (mop f) (mop g)).hom = (MB.tensorUnit.endSwap θ f g).inv.mop :=
  congrArg (fun e => e.hom.mop) (endUnitBraided_braiding MB θ g f)

end AdditionalLemmas.EndUnit
