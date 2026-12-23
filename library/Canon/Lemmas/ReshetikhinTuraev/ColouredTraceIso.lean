/-
Coloured closed braids with isomorphic colours.
-/
import Canon.Lemmas.Dichromatic.CutTrace

/-!
# Coloured closed braids with isomorphic colours

## Main results

* `ReshetikhinTuraev.colouredTrace_congr_of_iso`: the invariant of a coloured closed braid depends
  only on the isomorphism classes of the colours of its components.
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C]

/-- The invariant of a coloured closed braid depends only on the isomorphism classes of the colours
of its components, and not on the families that these colours belong to. -/
theorem colouredTrace_congr_of_iso (θ : 𝟭 C ≅ 𝟭 C) {I J : Type*} (V : I → C) [HasBiproduct V]
    (V' : J → C) [HasBiproduct V'] {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → I)
    (col' : Component w → J) (e : ∀ c, V (col c) ≅ V' (col' c)) :
    braidClosureValue.colouredTrace θ V w col = braidClosureValue.colouredTrace θ V' w col' := by
  rw [colouredTrace_eq_cutTrace, colouredTrace_eq_cutTrace,
    cutTrace_congr_retract θ w (fun c => V (col c)) _ _ (fun c => biproduct.ι_π_self _ _)
      (fun c => (e c).hom ≫ biproduct.ι V' (col' c))
      (fun c => biproduct.π V' (col' c) ≫ (e c).inv) fun c => by simp]
  exact congrArg _ (funext fun c => by simp)

end ReshetikhinTuraev
