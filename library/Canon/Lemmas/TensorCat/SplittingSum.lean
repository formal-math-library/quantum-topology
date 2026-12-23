/-
Finite sums of composites through the members of a family of objects.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Finite sums of composites through a family of objects

For a family `S` of objects of a preadditive category, the morphisms `X ⟶ Y` that are finite
sums `∑ m, p m ≫ q m` of composites through members of the family, `p m : X ⟶ S (j m)` and
`q m : S (j m) ⟶ Y`, contain the zero morphism and every composite through a member, and they
are closed under sums and under composition with arbitrary morphisms.  These are the steps by
which the identity of an object is written as such a sum, the completeness condition of a
splitting family (`CategoryTheory.isSplittingFamily_iff`).

* `CategoryTheory.Splitting.exists_sum_comp_eq_zero`, `exists_sum_comp_eq_comp`,
  `exists_sum_comp_eq_add`, `exists_sum_comp_eq_comp_comp`.
-/

universe v u

namespace CategoryTheory.Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] {J : Type*} (S : J → C)

/-- The zero morphism is the empty sum of composites through members of a family. -/
theorem exists_sum_comp_eq_zero (X Y : C) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)), ∑ m, (a m).2.1 ≫ (a m).2.2 = 0 :=
  ⟨0, Fin.elim0, by rw [Finset.univ_eq_empty, Finset.sum_empty]⟩

variable {S}

/-- A composite through a member of a family is a sum of composites through members, with one
term. -/
theorem exists_sum_comp_eq_comp {X Y : C} (j : J) (p : X ⟶ S j) (q : S j ⟶ Y) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)), ∑ m, (a m).2.1 ≫ (a m).2.2 = p ≫ q :=
  ⟨1, fun _ => ⟨j, p, q⟩, by rw [Fin.sum_univ_one]⟩

/-- The sum of two finite sums of composites through members of a family is such a sum. -/
theorem exists_sum_comp_eq_add {X Y : C} {f g : X ⟶ Y}
    (hf : ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = f)
    (hg : ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = g) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = f + g := by
  obtain ⟨n, a, rfl⟩ := hf
  obtain ⟨n', a', rfl⟩ := hg
  refine ⟨n + n', Fin.append a a', ?_⟩
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left]
  · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_right]

/-- Composing a finite sum of composites through members of a family with morphisms, before
and after, gives such a sum. -/
theorem exists_sum_comp_eq_comp_comp {X Y X' Y' : C} {f : X ⟶ Y} (u : X' ⟶ X) (v : Y ⟶ Y')
    (hf : ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ Y)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = f) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X' ⟶ S j) × (S j ⟶ Y')),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = u ≫ f ≫ v := by
  obtain ⟨n, a, rfl⟩ := hf
  refine ⟨n, fun m => ⟨(a m).1, u ≫ (a m).2.1, (a m).2.2 ≫ v⟩, ?_⟩
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun m _ => by simp only [Category.assoc]

end CategoryTheory.Splitting
