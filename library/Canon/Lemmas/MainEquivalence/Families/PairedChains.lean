import Canon.CategoryTheory.Collage
import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseChange
import Canon.Lemmas.MainEquivalence.Families.ChainPoints
import Mathlib.CategoryTheory.Yoneda

/-!
# Pairs of objects that agree on one side of a collage

Let a collage lie over a category `B`, and let a functor `J` map its first side to another category
over `B`.  The objects of the first side, together with the pairs of an object of the second side
and one of the other category over the same object of `B`, are again a collage.  It maps to both
categories over `B`, on the first side by `J`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PairedChain`: the collage, with `PairedChain.toFirst` and
  `PairedChain.toSecond`.
-/

universe v w u₁ u₂ u₃ u₄

open CategoryTheory
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {M : Type u₁} {N : Type u₂} {D : Type u₃} {B : Type u₄} [Category.{v} M] [Category.{v} N]
  [Category.{v} D] [Category.{w} B] {P : Mᵒᵖ ⥤ N ⥤ Type v} {p : Collage P ⥤ B} {r : D ⥤ B}
  {J : M ⥤ D} (h : J ⋙ r = Collage.inclLeft ⋙ p)

namespace PairedChain

/-- The objects of the first side as pairs. -/
def left : M ⥤ BaseChange p r :=
  BaseChange.lift p r Collage.inclLeft J fun f => isHomLift_of_comp_eq h f

variable (p r) in
/-- The pairs of an object of the second side. -/
def right : BaseChange (Collage.inclRight ⋙ p) r ⥤ BaseChange p r :=
  BaseChange.lift p r (BaseChange.toBase _ _ ⋙ Collage.inclRight) (BaseChange.toTotal _ _)
    fun f => f.isHomLift

/-- The maps of pairs from the first side to the second one. -/
abbrev maps : Mᵒᵖ ⥤ BaseChange (Collage.inclRight ⋙ p) r ⥤ Type v :=
  (left h).op ⋙ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (right p r)

end PairedChain

/-- **The pairs that agree on the first side.** -/
abbrev PairedChain := Collage (PairedChain.maps h)

namespace PairedChain

/-- They are pairs. -/
def toPairs : PairedChain h ⥤ BaseChange p r :=
  Collage.mkFunctor (left h) (right p r) (fun _ _ x => x) (fun _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- The object of the collage. -/
abbrev toFirst : PairedChain h ⥤ Collage P :=
  toPairs h ⋙ BaseChange.toBase p r

/-- The object of the other category. -/
abbrev toSecond : PairedChain h ⥤ D :=
  toPairs h ⋙ BaseChange.toTotal p r

/-- Both lie over the same object. -/
theorem toSecond_comp : toSecond h ⋙ r = toFirst h ⋙ p :=
  congrArg (toPairs h ⋙ ·) (CategoryTheory.Functor.ext (fun x => x.obj_total) fun _ _ f =>
    IsHomLift.fac' r (p.map f.base) f.total :
      BaseChange.toTotal p r ⋙ r = BaseChange.toBase p r ⋙ p)

/-- On the first side the object of the other category is the value of `J`. -/
theorem inclLeft_toSecond : Collage.inclLeft ⋙ toSecond h = J :=
  rfl

end PairedChain

end SatakeTheory.MainEquivalence

end
