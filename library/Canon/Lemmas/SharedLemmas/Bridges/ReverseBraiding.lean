import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup

/-!
# The reverse of a non-degenerate braided fusion category

In the proof that the Witt classes form a group, `TensorCat.NondegenerateBraidedFusionCat.reverse`
is the inverse of a class. Its braiding is the official reverse braiding
`CategoryTheory.reverseBraidedCategory`, and nothing else of the category changes.
-/

universe v

namespace SharedLemmas

open CategoryTheory TensorCat NondegenerateBraidedFusionCat

attribute [local instance] category monoidalCategory braidedCategory

/-- The reverse of a non-degenerate braided fusion category is the same linear monoidal category
with the reverse braiding. -/
theorem reverse_eq_reverseBraidedCategory {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    (C : NondegenerateBraidedFusionCat.{v, v} k) :
    ∃ h, C.reverse = ⟨C.Obj, C.category, C.preadditive, C.linear, C.monoidalCategory,
      reverseBraidedCategory C.Obj, h⟩ :=
  ⟨C.reverse.2.2.2.2.2.2, rfl⟩

end SharedLemmas
