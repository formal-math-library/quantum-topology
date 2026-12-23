/-
The braided category of endomorphisms of the unit of a monoidal bicategory.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap
import Canon.Lemmas.Supplements.UnitorsIso

/-!
# The braided category of endomorphisms of the unit

The endomorphisms of the unit `I` of a monoidal bicategory are a monoidal category under
composition. Composition and the tensor product of the bicategory agree up to the unitors
`I ⊗ I ⟶ I`, which gives the braiding `f ≫ g ≅ g ≫ f`.

* `Supplements.endUnitBraided MB`: this braided category.
-/

universe w v u

open CategoryTheory Bicategory

namespace Supplements

open HigherFusion.UnitBraiding

/-- The braided category of endomorphisms of the unit `I` of a monoidal bicategory, with the
composite `f ≫ g` as tensor product of `f` and `g`.

The braiding `f ≫ g ≅ g ≫ f` is the interchange 2-morphism of `g` and `f`, which in the order of
functions goes from `(g ⊗ 1) ∘ (1 ⊗ f)` to `(1 ⊗ f) ∘ (g ⊗ 1)`. Both composites are `g ⊗ f`, carried
along the unitor `I ⊗ I ⟶ I`, where the left and the right unitor are identified by the 2-unitors.
Since `≫` is the reverse of the order of functions, this is the inverse of `endSwap g f`, and not
`endSwap f g`, which would give the mirror image of the braided category. -/
@[reducible]
noncomputable def endUnitBraided {B : Type u} [Bicategory.{w, v} B] (MB : MonoidalBicategory B) :
    BraidedCategory (EndMonoidal MB.tensorUnit.unit) where
  braiding f g := (MB.tensorUnit.endSwap
    (Checks.MonoidalBicategory.monoidalUnit MB).twoUnitors.unitorsIso g f).symm
  braiding_naturality_right :=
    (@reverseBraiding _ _ _ (endSwapBraided MB.tensorUnit _)).braiding_naturality_right
  braiding_naturality_left :=
    (@reverseBraiding _ _ _ (endSwapBraided MB.tensorUnit _)).braiding_naturality_left
  hexagon_forward := (@reverseBraiding _ _ _ (endSwapBraided MB.tensorUnit _)).hexagon_forward
  hexagon_reverse := (@reverseBraiding _ _ _ (endSwapBraided MB.tensorUnit _)).hexagon_reverse

end Supplements
