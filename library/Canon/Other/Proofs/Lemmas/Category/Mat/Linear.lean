import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The linear structure on formal direct sums

Matrices of morphisms of a linear category are scaled entry by entry.
-/

open CategoryTheory

namespace CategoryTheory.Mat_

variable {R C : Type*} [Semiring R] [Category* C] [Preadditive C] [Linear R C]

theorem scale_comp {M N P : Mat_ C} (r : R) (f : M ⟶ N) (g : N ⟶ P) :
    ((fun i j => r • f i j : M ⟶ N) ≫ g) = fun i k => r • (f ≫ g) i k := by
  funext i k
  refine (comp_apply _ _ i k).trans ?_
  rw [comp_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => Linear.smul_comp _ _ _ r (f i j) (g j k)

theorem comp_scale {M N P : Mat_ C} (f : M ⟶ N) (r : R) (g : N ⟶ P) :
    (f ≫ (fun j k => r • g j k : N ⟶ P)) = fun i k => r • (f ≫ g) i k := by
  funext i k
  refine (comp_apply _ _ i k).trans ?_
  rw [comp_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => Linear.comp_smul _ _ _ (f i j) r (g j k)

/-- The linear structure given entry by entry; use it as a local instance. -/
@[instance_reducible] def linear : Linear R (Mat_ C) where
  homModule M N := inferInstanceAs (Module R (∀ (i : M.ι) (j : N.ι), M.X i ⟶ N.X j))
  smul_comp _ _ _ := scale_comp
  comp_smul _ _ _ := comp_scale

attribute [local instance] linear

@[simp]
theorem smul_apply {M N : Mat_ C} (r : R) (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (r • f) i j = r • f i j :=
  rfl

end CategoryTheory.Mat_
