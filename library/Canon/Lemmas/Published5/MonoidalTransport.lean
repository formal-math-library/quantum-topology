/-
Monoidal structures on a functor that differ by a sign.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Monoidal structures that differ by a sign

* `Published5.transport_neg_μ`: transporting a monoidal structure along the automorphism `-1` of the
  functor changes the sign of the tensor isomorphisms.
-/

namespace Published5

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
  [Preadditive C] [MonoidalPreadditive C]

/-- The tensor product of the endomorphisms `-1` is the identity. -/
theorem neg_id_tensorHom_neg_id (X Y : C) : (-𝟙 X) ⊗ₘ (-𝟙 Y) = 𝟙 (X ⊗ Y) := by
  have h1 : (-𝟙 X) ▷ Y = -𝟙 _ := ((tensorRight Y).map_neg (f := 𝟙 X)).trans (by simp)
  have h2 : X ◁ (-𝟙 Y) = -𝟙 _ := ((tensorLeft X).map_neg (f := 𝟙 Y)).trans (by simp)
  rw [MonoidalCategory.tensorHom_def, h1, h2]
  simp

/-- Transporting a monoidal structure along the automorphism `-1` of the functor changes the sign of
the tensor isomorphisms. -/
theorem transport_neg_μ {F : C ⥤ E} [F.Monoidal] {i : F ≅ F}
    (hi : ∀ X, i.hom.app X = F.map (-𝟙 X)) (hi' : ∀ X, i.inv.app X = F.map (-𝟙 X)) (X Y : C) :
    (Functor.Monoidal.transport i).μ X Y = μ F X Y ≫ F.map (-𝟙 _) := by
  refine (Functor.Monoidal.transport_μ i X Y).trans ?_
  rw [hi, hi', hi', μ_natural_assoc, neg_id_tensorHom_neg_id, F.map_id, Category.id_comp]

end Published5
