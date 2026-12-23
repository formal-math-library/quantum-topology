import Canon.HigherCat.NUple
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# Families of strict diagrams of spaces

A functor from a category `A` to diagrams of Kan complexes on the opposite of `Δⁿ` gives a family
of diagrams in the infinity-category of spaces over the nerve of `A`.

## Main definition

* `Supplements.strictFamily Φ h`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat

noncomputable section

namespace Supplements

variable {n : ℕ} {A : Type (u + 1)} [Category.{u} A]
  (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
  (h : ∀ a I, SSet.KanComplex ((Φ.obj a).obj I))

/-- The values of a functor to diagrams of Kan complexes. -/
def strictValues : A × (DeltaN.{u + 1} n)ᵒᵖ ⥤ Kan.{u} :=
  ObjectProperty.lift _ ((𝟭 A).prod (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙
    Functor.uncurry.obj Φ) fun _ => h _ _

/-- The family of diagrams of spaces over the nerve of `A` that a functor from `A` to diagrams of
Kan complexes gives. -/
def strictFamily : nerve A ⊗ NDelta.{u + 1} n ⟶ SimplicialNerve Kan.{u} :=
  { app _ := ↾fun x => Functor.prod' x.1 x.2 ⋙ strictValues Φ h
    naturality _ _ _ := rfl } ≫ CoherentNerve.ofNerve Kan.{u}

end Supplements

end
