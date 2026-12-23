import Canon.Lemmas.MainEquivalence.Families.ActedPoints

/-!
# Actions of a group on the source of two arrows

A group acts on the source of the first of two arrows in turn, by maps that this arrow does not see.
This is an action on the functor of the two arrows.

## Main definitions

* `SatakeTheory.MainEquivalence.Stages`: the three ends of two arrows in turn, a category.
* `SatakeTheory.MainEquivalence.Stages.arrows`: the functor of two arrows.
* `SatakeTheory.MainEquivalence.Stages.action`: actions on it.
-/

universe w

open CategoryTheory Limits

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The ends of two arrows in turn. -/
structure Stages : Type w where
  /-- The number of arrows before it. -/
  elem : Fin 3

namespace Stages

instance : Category.{0} Stages.{w} where
  Hom i j := i.elem ⟶ j.elem
  id i := 𝟙 i.elem
  comp f g := f ≫ g

/-- The first source is initial. -/
def isInitial : IsInitial (⟨0⟩ : Stages.{w}) :=
  IsInitial.ofUniqueHom (fun i => homOfLE (Fin.zero_le i.elem)) fun _ _ => Subsingleton.elim _ _

/-- The last target is terminal. -/
def isTerminal : IsTerminal (⟨2⟩ : Stages.{w}) :=
  IsTerminal.ofUniqueHom (fun i => homOfLE (Fin.le_last i.elem)) fun _ _ => Subsingleton.elim _ _

variable {O : Type w} [Category.{0} O] {a b c : O} (f : a ⟶ b) (g : b ⟶ c)

/-- The functor of two arrows. -/
def arrows : Stages.{w} ⥤ O where
  obj i := (ComposableArrows.mk₂ f g).obj i.elem
  map m := (ComposableArrows.mk₂ f g).map m
  map_id i := (ComposableArrows.mk₂ f g).map_id i.elem
  map_comp m n := (ComposableArrows.mk₂ f g).map_comp m n

variable {f} {G : Type} [Group G] {α : G → (a ⟶ a)} (h : ∀ σ, α σ ≫ f = f)

/-- **An action on the source** that the arrow does not see. -/
def action (α₁ : α 1 = 𝟙 a) (hα : ∀ σ τ, α (σ * τ) = α σ ≫ α τ) : Deck.Action G (arrows f g) where
  act σ :=
    { app i := (ComposableArrows.homMk₂ (f := .mk₂ f g) (g := .mk₂ f g) (α σ) (𝟙 b) (𝟙 c)
        ((Category.comp_id f).trans (h σ).symm) ((Category.comp_id g).trans
          (Category.id_comp g).symm)).app i.elem
      naturality _ _ m := (ComposableArrows.homMk₂ (f := .mk₂ f g) (g := .mk₂ f g) (α σ) (𝟙 b) (𝟙 c)
        ((Category.comp_id f).trans (h σ).symm) ((Category.comp_id g).trans
          (Category.id_comp g).symm)).naturality m }
  act_one := by
    ext ⟨i⟩
    match i with
    | 0 => exact α₁
    | 1 => rfl
    | 2 => rfl
  act_mul σ τ := by
    ext ⟨i⟩
    match i with
    | 0 => exact hα σ τ
    | 1 => exact (Category.comp_id _).symm
    | 2 => exact (Category.comp_id _).symm

end Stages

end SatakeTheory.MainEquivalence

end
