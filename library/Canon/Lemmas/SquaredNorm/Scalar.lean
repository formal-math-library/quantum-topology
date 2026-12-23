/-
Objects whose endomorphisms are scalars, and the scalar of an endomorphism.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs

/-!
# Split objects of a linear category

An object `S` of a `k`-linear category is split when `𝟙 S ≠ 0` and every endomorphism of `S` is
a scalar multiple of `𝟙 S`; then `SquaredNorm.coeff k f` is the scalar of `f : S ⟶ S`. Simple
objects of a linear category over an algebraically closed field with finite-dimensional
morphism spaces are split (Schur's lemma), and so is the unit of a tensor category.
-/

open CategoryTheory

universe v u

namespace SquaredNorm

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The object `S` is split over `k`: its identity is nonzero and every endomorphism is a scalar
multiple of the identity. -/
structure IsSplit (S : C) : Prop where
  id_ne_zero : 𝟙 S ≠ 0
  exists_smul (f : S ⟶ S) : ∃ c : k, f = c • 𝟙 S

/-- A scalar `c` with `f = c • 𝟙 S`, if there is one. For a split object it is the unique such
scalar. -/
noncomputable def coeff {S : C} (f : S ⟶ S) : k :=
  Classical.epsilon fun c : k => f = c • 𝟙 S

variable {k}

namespace IsSplit

variable {S : C} (h : IsSplit k S)

include h

/-- An endomorphism of a split object is its scalar times the identity. -/
theorem eq_smul (f : S ⟶ S) : f = coeff k f • 𝟙 S :=
  Classical.epsilon_spec (h.exists_smul f)

/-- On a split object, scalar multiples of the identity determine the scalar. -/
theorem smul_id_injective {a b : k} (hab : a • 𝟙 S = b • 𝟙 S) : a = b := by
  by_contra hne
  have h0 : (a - b) • 𝟙 S = 0 := by rw [sub_smul, hab, sub_self]
  apply h.id_ne_zero
  rw [← one_smul k (𝟙 S), ← inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_smul, h0, smul_zero]

/-- The scalar of `c • 𝟙 S` is `c`. -/
theorem coeff_smul_id (c : k) : coeff k (c • 𝟙 S) = c :=
  h.smul_id_injective (h.eq_smul (c • 𝟙 S)).symm

/-- The scalar of an endomorphism is `c` as soon as the endomorphism is `c • 𝟙 S`. -/
theorem coeff_eq {f : S ⟶ S} {c : k} (hf : f = c • 𝟙 S) : coeff k f = c := by
  rw [hf, h.coeff_smul_id]

theorem coeff_id : coeff k (𝟙 S) = 1 :=
  h.coeff_eq (one_smul k _).symm

theorem coeff_zero : coeff k (0 : S ⟶ S) = 0 :=
  h.coeff_eq (zero_smul k _).symm

theorem coeff_add (f g : S ⟶ S) : coeff k (f + g) = coeff k f + coeff k g :=
  h.coeff_eq (by rw [add_smul, ← h.eq_smul f, ← h.eq_smul g])

theorem coeff_smul (a : k) (f : S ⟶ S) : coeff k (a • f) = a * coeff k f :=
  h.coeff_eq (by rw [mul_smul, ← h.eq_smul f])

theorem coeff_sum {J : Type*} (s : Finset J) (f : J → (S ⟶ S)) :
    coeff k (∑ j ∈ s, f j) = ∑ j ∈ s, coeff k (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.coeff_add, ih]

/-- An endomorphism of a split object is zero exactly when its scalar is zero. -/
theorem coeff_eq_zero_iff (f : S ⟶ S) : coeff k f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    rw [h.eq_smul f, h0, zero_smul]
  · rintro rfl
    exact h.coeff_zero

end IsSplit

end SquaredNorm
