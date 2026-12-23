/-
Braided functors preserve trivial self-braidings.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Trivial self-braidings under braided functors

An object `X` of a braided monoidal category has trivial self-braiding when the braiding of
`X` with itself is the identity of `X ⊗ X`. A braided monoidal functor carries such an object
to an object with trivial self-braiding; this is a cheap invariant separating braided
categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided monoidal functor sends an object with trivial self-braiding to an object with
trivial self-braiding. -/
theorem braiding_self_eq_id_of_braided {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (X : C) (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = 𝟙 (F.obj X ⊗ F.obj X) := by
  have h1 := F.map_braiding X X
  rw [h, F.map_id] at h1
  calc (β_ (F.obj X) (F.obj X)).hom
      = (Functor.LaxMonoidal.μ F X X ≫ Functor.OplaxMonoidal.δ F X X) ≫
          (β_ (F.obj X) (F.obj X)).hom ≫
            Functor.LaxMonoidal.μ F X X ≫ Functor.OplaxMonoidal.δ F X X := by
        rw [Functor.Monoidal.μ_δ, Category.id_comp, Category.comp_id]
    _ = Functor.LaxMonoidal.μ F X X ≫
          (Functor.OplaxMonoidal.δ F X X ≫ (β_ (F.obj X) (F.obj X)).hom ≫
            Functor.LaxMonoidal.μ F X X) ≫ Functor.OplaxMonoidal.δ F X X := by
        simp only [Category.assoc]
    _ = 𝟙 _ := by rw [← h1, Category.id_comp, Functor.Monoidal.μ_δ]

end TensorCat
