/-
The maps that act on single letters of a word.
-/
import Canon.TensorCat.TensorWord

/-!
# Maps of letters

## Main results

* `RefinedNotions.InvariantStates.isIso_twistAt`: the twist of a letter is an isomorphism.
* `RefinedNotions.InvariantStates.isIso_braidAt`: the braiding of two neighbours is an isomorphism.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace RefinedNotions.InvariantStates

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- The twist of a letter is an isomorphism. -/
theorem isIso_twistAt (θ : 𝟭 B ≅ 𝟭 B) (A : List B) (X : B) (D : List B) :
    IsIso (twistAt θ A X D) := by
  induction A with
  | nil => exact (inferInstance : IsIso (θ.hom.app X ▷ tensorWord D))
  | cons U A ih => exact (inferInstance : IsIso (U ◁ twistAt θ A X D))

/-- The braiding of two neighbours is an isomorphism. -/
theorem isIso_braidAt [BraidedCategory B] (A : List B) (X Y : B) (D : List B) :
    IsIso (braidAt A X Y D) := by
  induction A with
  | nil =>
    exact (inferInstance : IsIso ((α_ X Y (tensorWord D)).inv ≫ (β_ X Y).hom ▷ tensorWord D ≫
      (α_ Y X (tensorWord D)).hom))
  | cons U A ih => exact (inferInstance : IsIso (U ◁ braidAt A X Y D))

end RefinedNotions.InvariantStates
