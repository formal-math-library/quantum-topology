import Canon.Lemmas.MainEquivalence.Families.ActedPoints

/-!
# The elements of a subgroup, beside an object

The elements of a group are a category with an arrow for each way to get from one to another.  We
name its functors to pairs with a fixed object: that of a subgroup, and the constant one.

## Main definitions

* `SatakeTheory.MainEquivalence.Deck.inclusionAt`: the elements of a subgroup.
* `SatakeTheory.MainEquivalence.Deck.unitAt`: the unit.
* `SatakeTheory.MainEquivalence.Deck.Action.comp`: the action on the values of another functor.
-/

universe w

open CategoryTheory

noncomputable section

namespace SatakeTheory.MainEquivalence.Deck

variable {G₀ : Type} [Group G₀] (G : Subgroup G₀)

/-- The elements of a subgroup. -/
def inclusion : Deck.{w} G ⥤ Deck.{w} G₀ where
  obj σ := ⟨σ.elem.1⟩
  map f := ⟨f.1.1, congrArg Subtype.val f.2⟩

variable {S : Type w} [Category.{0} S] (x : S)

/-- The elements of a subgroup, beside an object. -/
abbrev inclusionAt : Deck.{w} G ⥤ Deck.{w} G₀ × S := inclusion G ⋙ Prod.sectL _ x

/-- The unit beside an object. -/
abbrev unitAt : Deck.{w} G ⥤ Deck.{w} G × S := (Functor.const _).obj ⟨1⟩ ⋙ Prod.sectL _ x

/-- The action on the values of another functor. -/
def Action.comp {O O' : Type w} [Category.{0} O] [Category.{0} O'] {F : S ⥤ O} (h : Action G₀ F)
    (A : O ⥤ O') : Action G₀ (F ⋙ A) where
  act σ := Functor.whiskerRight (h.act σ) A
  act_one := by
    ext
    simp
  act_mul σ τ := by
    ext
    simp [h.act_mul]

end SatakeTheory.MainEquivalence.Deck

end
