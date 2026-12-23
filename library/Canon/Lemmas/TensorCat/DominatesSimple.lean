/-
Dominating families of objects and retracts, in semisimple categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Dominates
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Retract

/-!
# Dominating families in semisimple categories

Let `S` be a family of objects of a linear category.

* `TensorCat.dominates_of_retract`: in a semisimple category `S` dominates when every simple object
  is a retract of a member of `S`.
* `TensorCat.Dominates.exists_retract`: in a category with kernels every simple object is a retract
  of a member of a dominating family.
-/

universe w v u t

namespace TensorCat

open CategoryTheory Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {J : Type t} {S : J → C}

/-- In a semisimple category a family of objects dominates when every simple object is a retract of
one of its members. -/
theorem dominates_of_retract [IsSemisimple C]
    (h : ∀ X : C, Simple X → ∃ j, Nonempty (Retract X (S j))) : Dominates k S := by
  intro X Y f
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  have hf : f = ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv ≫ f := by
    calc f = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv ≫ f := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
      _ = _ := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  rw [hf]
  refine sum_mem fun i _ => Submodule.subset_span ?_
  obtain ⟨j, ⟨r⟩⟩ := h (T i) (hT i)
  exact ⟨j, (e.hom ≫ b.π i) ≫ r.i, r.r ≫ b.ι i ≫ e.inv ≫ f, by simp⟩

/-- Every simple object is a retract of a member of a dominating family. -/
theorem Dominates.exists_retract [HasKernels C] (hS : Dominates k S) (X : C) [Simple X] :
    ∃ j, Nonempty (Retract X (S j)) := by
  obtain ⟨j, a, b, hab⟩ : ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ X), a ≫ b ≠ 0 := by
    by_contra! h0
    have hle : Submodule.span k
        {g : X ⟶ X | ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ X), g = a ≫ b} ≤ ⊥ :=
      Submodule.span_le.2 fun g ⟨j, a, b, hg⟩ => by simp [hg, h0 j a b]
    exact id_nonzero X ((Submodule.mem_bot k).1 (hle (hS X X (𝟙 X))))
  have := isIso_of_hom_simple hab
  exact ⟨j, ⟨⟨a, b ≫ inv (a ≫ b), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩

end TensorCat
