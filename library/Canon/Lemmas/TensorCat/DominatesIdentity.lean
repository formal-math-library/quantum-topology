/-
Dominating families and decompositions of identities.
-/
import Canon.TensorCat.Dominates
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Domination in the sense of Turaev

## Main results

* `TensorCat.dominates_iff_exists_sum`: a family dominates a category exactly when every identity is
  a finite sum of morphisms that factor through its members.
-/

universe w v u

open CategoryTheory

namespace TensorCat

/-- **Domination in the sense of Turaev**: a family `S` dominates the category exactly when the
identity of every object is a finite sum of composites `X ⟶ S j ⟶ X`. -/
theorem dominates_iff_exists_sum {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {J : Type*} {S : J → C} :
    Dominates k S ↔ ∀ X : C, ∃ (n : ℕ) (j : Fin n → J) (a : ∀ r, X ⟶ S (j r))
      (b : ∀ r, S (j r) ⟶ X), 𝟙 X = ∑ r, a r ≫ b r := by
  refine ⟨fun h X => ?_, fun h X Y f => ?_⟩
  · obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 (h X X (𝟙 X))
    choose j a b hab using fun r => (g r).2
    refine ⟨n, j, fun r => c r • a r, b, hg.symm.trans (Finset.sum_congr rfl fun r _ => ?_)⟩
    rw [hab, Linear.smul_comp]
  · obtain ⟨n, j, a, b, hab⟩ := h X
    rw [← Category.id_comp f, hab, Preadditive.sum_comp]
    exact sum_mem fun r _ => Submodule.subset_span ⟨j r, a r, b r ≫ f, Category.assoc _ _ _⟩

end TensorCat
