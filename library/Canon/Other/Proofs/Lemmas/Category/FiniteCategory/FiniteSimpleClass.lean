import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple

/-!
# Finitely many simple classes from finitely many test objects

If in a semisimple category every simple object receives a nonzero morphism from one of finitely
many objects, then there are only finitely many classes of simple objects.
-/

universe w v u

namespace Canon

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsSemisimpleCategory C]

theorem finite_simpleClass_of_family {J : Type w} [Finite J] (P : J → C)
    (h : ∀ X : C, Simple X → ∃ (j : J) (f : P j ⟶ X), f ≠ 0) : Finite (SimpleClass C) := by
  choose n T p s hT hsp htot using fun j =>
    (IsSemisimpleCategory.isSemisimpleObject (P j)).exists_total
  refine Finite.of_surjective
    (fun q : Σ j, Fin (n j) => haveI := hT q.1 q.2; SimpleClass.mk (T q.1 q.2)) fun c => ?_
  obtain ⟨X, hX, rfl⟩ := c.mk_surjective
  obtain ⟨j, f, hf⟩ := h X hX
  obtain ⟨i, hi⟩ : ∃ i, s j i ≫ f ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.id_comp f, ← htot j, Preadditive.sum_comp]
    simp [hall]
  have := hT j i
  have := isIso_of_hom_simple hi
  exact ⟨⟨j, i⟩, SimpleClass.mk_eq_mk_iff.2 ⟨asIso (s j i ≫ f)⟩⟩

end Canon
