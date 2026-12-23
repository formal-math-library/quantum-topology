/-
The closed kink of an endomorphism in a braided monoidal category.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Pivotal.Mates
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The closed kink of an endomorphism

Let `(X, X')` be an exact pairing in a braided monoidal category. The closed kink of an
endomorphism `f` of `X` is the endomorphism

`𝟙 ⟶ X ⊗ X' ⟶ X ⊗ X' ⟶ X' ⊗ X ⟶ 𝟙`

of the unit object made of the coevaluation, `f` on the first strand, the braiding, and the
evaluation. No pivotal structure and no twist is involved, and only one pairing is used. In a
ribbon category the closed kink of the identity of a simple object is its dimension divided by
its twist.

* `TensorCat.kinkTrace X X' f`: the closed kink.
* `TensorCat.kinkTrace_comp_comm`: it is cyclic, `kinkTrace (f ≫ g) = kinkTrace (g ≫ f)` for
  `f : X ⟶ Y` and `g : Y ⟶ X`, for arbitrary pairings of `X` and of `Y`; in particular the
  closed kink of an identity does not depend on the dual and is the same for isomorphic objects
  (`TensorCat.kinkTrace_id_eq_of_iso`).
* `TensorCat.kinkTrace_add`, `TensorCat.kinkTrace_zero`: it is additive.
* `TensorCat.kinkTrace_map`: a braided monoidal functor carries closed kinks to closed kinks,
  between its unit comparisons.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace TensorCat

section Basic

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The closed kink of an endomorphism `f` of `X`, for an exact pairing `(X, X')` in a braided
monoidal category: the coevaluation `𝟙 ⟶ X ⊗ X'`, then `f` on the first strand, the braiding
`X ⊗ X' ⟶ X' ⊗ X`, and the evaluation `X' ⊗ X ⟶ 𝟙`. -/
def kinkTrace (X X' : C) [ExactPairing X X'] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X X' ≫ f ▷ X' ≫ (β_ X X').hom ≫ ε_ X X'

/-- **The closed kink is cyclic**, for arbitrary exact pairings of the two objects. -/
theorem kinkTrace_comp_comm (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']
    (f : X ⟶ Y) (g : Y ⟶ X) : kinkTrace X X' (f ≫ g) = kinkTrace Y Y' (g ≫ f) := by
  unfold kinkTrace
  calc η_ X X' ≫ (f ≫ g) ▷ X' ≫ (β_ X X').hom ≫ ε_ X X'
      = η_ X X' ≫ f ▷ X' ≫ (β_ Y X').hom ≫ X' ◁ g ≫ ε_ X X' := by
        rw [comp_whiskerRight, Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
    _ = η_ X X' ≫ f ▷ X' ≫ (β_ Y X').hom ≫
          Pivotal.rightMate Y Y' X X' g ▷ Y ≫ ε_ Y Y' := by
        rw [Pivotal.rightMate_evaluation Y Y' X X' g]
    _ = (η_ X X' ≫ X ◁ Pivotal.rightMate Y Y' X X' g) ≫ f ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y' := by
        rw [← BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
          Category.assoc]
    _ = η_ Y Y' ≫ (g ≫ f) ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y' := by
        rw [Pivotal.coevaluation_rightMate Y Y' X X' g, comp_whiskerRight, Category.assoc,
          Category.assoc]

/-- The closed kinks of the identities of isomorphic objects agree, whatever their duals. -/
theorem kinkTrace_id_eq_of_iso {X Y : C} (X' Y' : C) [ExactPairing X X'] [ExactPairing Y Y']
    (e : X ≅ Y) : kinkTrace X X' (𝟙 X) = kinkTrace Y Y' (𝟙 Y) := by
  rw [← e.hom_inv_id, kinkTrace_comp_comm X X' Y Y' e.hom e.inv, e.inv_hom_id]

end Basic

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] (X X' : C) [ExactPairing X X']

/-- The closed kink of a sum is the sum of the closed kinks. -/
theorem kinkTrace_add (f g : X ⟶ X) :
    kinkTrace X X' (f + g) = kinkTrace X X' f + kinkTrace X X' g := by
  unfold kinkTrace
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The closed kink of the zero endomorphism is zero. -/
theorem kinkTrace_zero : kinkTrace X X' (0 : X ⟶ X) = 0 := by
  unfold kinkTrace
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

end Preadditive

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- A braided monoidal functor carries the closed kink of `f`, for a pairing `(X, X')`, to the
closed kink of its image for the image pairing, between the unit comparisons of the functor. -/
theorem kinkTrace_map (F : C ⥤ D) [F.Braided] (X X' : C) [ExactPairing X X'] (f : X ⟶ X) :
    @kinkTrace D _ _ _ (F.obj X) (F.obj X') (Functor.Monoidal.mapExactPairing F X X')
      (F.map f) = ε F ≫ F.map (kinkTrace X X' f) ≫ η F := by
  let := Functor.Monoidal.mapExactPairing F X X'
  unfold kinkTrace
  change (ε F ≫ F.map (η_ X X') ≫ δ F X X') ≫ F.map f ▷ F.obj X' ≫
    (β_ (F.obj X) (F.obj X')).hom ≫ μ F X' X ≫ F.map (ε_ X X') ≫ η F = _
  simp only [Category.assoc, Functor.map_comp, Functor.map_braiding]
  rw [δ_natural_left_assoc]

end Functor

end TensorCat
