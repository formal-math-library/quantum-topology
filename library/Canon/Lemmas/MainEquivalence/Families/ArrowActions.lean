import Canon.Lemmas.MainEquivalence.Families.ActedPoints

/-!
# Actions of a group on one arrow

A group acts on an arrow by maps of its source and its target that commute with the arrow.  This is
an action on the functor of the arrow.

## Main definitions

* `SatakeTheory.MainEquivalence.Ends`: the ends of an arrow, a category.
* `SatakeTheory.MainEquivalence.Ends.arrow`: the functor of an arrow.
* `SatakeTheory.MainEquivalence.Ends.action`: actions on it.
-/

universe w

open CategoryTheory Limits

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The ends of an arrow. -/
structure Ends : Type w where
  /-- The source or the target. -/
  elem : Fin 2

namespace Ends

instance : Category.{0} Ends.{w} where
  Hom i j := i.elem ⟶ j.elem
  id i := 𝟙 i.elem
  comp f g := f ≫ g

/-- The source is initial. -/
def isInitial : IsInitial (⟨0⟩ : Ends.{w}) :=
  IsInitial.ofUniqueHom (fun i => homOfLE (Fin.zero_le i.elem)) fun _ _ => Subsingleton.elim _ _

/-- The target is terminal. -/
def isTerminal : IsTerminal (⟨1⟩ : Ends.{w}) :=
  IsTerminal.ofUniqueHom (fun i => homOfLE (Fin.le_last i.elem)) fun _ _ => Subsingleton.elim _ _

variable {O : Type w} [Category.{0} O] {a b : O} (f : a ⟶ b)

/-- The functor of an arrow. -/
def arrow : Ends.{w} ⥤ O where
  obj i := (ComposableArrows.mk₁ f).obj i.elem
  map m := (ComposableArrows.mk₁ f).map m
  map_id i := (ComposableArrows.mk₁ f).map_id i.elem
  map_comp m n := (ComposableArrows.mk₁ f).map_comp m n

variable {f} {G : Type} [Group G] {α : G → (a ⟶ a)} {β : G → (b ⟶ b)}
  (h : ∀ σ, f ≫ β σ = α σ ≫ f)

/-- **An action on an arrow** by maps of its ends. -/
def action (α₁ : α 1 = 𝟙 a) (β₁ : β 1 = 𝟙 b) (hα : ∀ σ τ, α (σ * τ) = α σ ≫ α τ)
    (hβ : ∀ σ τ, β (σ * τ) = β σ ≫ β τ) : Deck.Action G (arrow f) where
  act σ :=
    { app i := (ComposableArrows.homMk₁ (F := .mk₁ f) (G := .mk₁ f) (α σ) (β σ) (h σ)).app i.elem
      naturality _ _ m := (ComposableArrows.homMk₁ (F := .mk₁ f) (G := .mk₁ f) (α σ) (β σ)
        (h σ)).naturality m }
  act_one := by
    ext ⟨i⟩
    match i with
    | 0 => exact α₁
    | 1 => exact β₁
  act_mul σ τ := by
    ext ⟨i⟩
    match i with
    | 0 => exact hα σ τ
    | 1 => exact hβ σ τ

end Ends

end SatakeTheory.MainEquivalence

end
