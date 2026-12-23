import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Families of invertible matrices with few free columns

We study families of invertible matrices all of whose columns outside of a set `K` are those of the
identity. If the entry `p` of the column `j` is invertible, the multiplication by an explicit family
of matrices removes the column `j` from `K`.

## Main definitions

* `EtaleCohomology.IsFrame K M`: the columns of `M` outside of `K` are those of the identity.
* `EtaleCohomology.pivot p j v`: a matrix with the column `v`.

## Main results

* `EtaleCohomology.isFrame_iff_pivot_mul`: the column `j` can be removed.
* `EtaleCohomology.IsFrame.span_eq_top`: the free entries of a free column generate the unit ideal.
-/

open Matrix

namespace Supplements.EtaleCohomology

variable {c : Type*} {n : c → Type*} [∀ i, DecidableEq (n i)] {B B' : Type*} [CommRing B]
  [CommRing B'] {i : c} {p j : n i} {v : n i → B}

section Frame

variable [∀ i, Fintype (n i)] {K : Set (Σ i, n i)} {M : ∀ i, Matrix (n i) (n i) B}

variable (K M) in
/-- Families of invertible matrices whose columns outside of `K` are those of the identity. -/
structure IsFrame : Prop where
  isUnit : IsUnit M
  col_eq : ∀ s ∉ K, (M s.1).col s.2 = (1 : Matrix (n s.1) (n s.1) B).col s.2

theorem IsFrame.map (h : IsFrame K M) (f : B →+* B') : IsFrame K fun i ↦ (M i).map f where
  isUnit := Pi.isUnit_iff.2 fun i ↦ (h.isUnit.apply i).map f.mapMatrix
  col_eq s hs := (congr_arg (f ∘ ·) (h.col_eq s hs)).trans
    (congr_arg (Matrix.col · s.2) (Matrix.map_one f f.map_zero f.map_one))

theorem IsFrame.span_eq_top (hM : IsFrame K M) (hj : ⟨i, j⟩ ∈ K) :
    Ideal.span ((M i · j) '' {p | ⟨i, p⟩ ∈ K}) = ⊤ := by
  have h := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hM.isUnit.apply i))
  rw [Ideal.eq_top_iff_one, ← one_apply_eq (α := B) j, ← h, mul_apply]
  refine sum_mem fun p _ ↦ ?_
  by_cases hp : ⟨i, p⟩ ∈ K
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, hp, rfl⟩)
  · have : (M i)⁻¹ j p = 0 := calc
      _ = ((M i)⁻¹ • (1 : Matrix (n i) (n i) B).col p) j :=
        congr_arg (Matrix.col · p j) (mul_one (M i)⁻¹).symm
      _ = ((M i)⁻¹ • (M i).col p) j := by rw [hM.col_eq _ hp]
      _ = (1 : Matrix (n i) (n i) B) j p := congr_arg (Matrix.col · p j) h
      _ = 0 := one_apply_ne fun h ↦ hp (h ▸ hj)
    rw [this, zero_mul]
    exact zero_mem _

end Frame

variable [DecidableEq c]

/-- A family of matrices with the column `v` at `j`. The other columns are those of the identity,
except for the column `p`. -/
def pivot (p j : n i) (v : n i → B) : ∀ i, Matrix (n i) (n i) B :=
  Function.update 1 i (((1 : Matrix (n i) (n i) B).updateCol p v).submatrix id (Equiv.swap p j))

theorem pivot_self : pivot p j v i =
    ((1 : Matrix (n i) (n i) B).updateCol p v).submatrix id (Equiv.swap p j) :=
  Function.update_self ..

theorem pivot_of_ne {i' : c} (h : i' ≠ i) : pivot p j v i' = 1 :=
  Function.update_of_ne h ..

theorem map_pivot (f : B →+* B') (i' : c) : (pivot p j v i').map f = pivot p j (f ∘ v) i' := by
  obtain rfl | h := eq_or_ne i' i
  · rw [pivot_self, pivot_self, ← submatrix_map, map_updateCol,
      Matrix.map_one _ f.map_zero f.map_one]
  · rw [pivot_of_ne h, pivot_of_ne h, Matrix.map_one _ f.map_zero f.map_one]

theorem col_pivot_self : (pivot p j v i).col j = v := by
  rw [pivot_self]
  ext a
  simp [Matrix.col_apply]

theorem col_pivot_of_ne {s : Σ i, n i} (hp : s ≠ ⟨i, p⟩) (hj : s ≠ ⟨i, j⟩) :
    (pivot p j v s.1).col s.2 = (1 : Matrix (n s.1) (n s.1) B).col s.2 := by
  obtain ⟨i', q⟩ := s
  obtain rfl | hi := eq_or_ne i' i
  · have hp : q ≠ p := fun h ↦ hp (by rw [h])
    have hj : q ≠ j := fun h ↦ hj (by rw [h])
    ext a
    rw [pivot_self, col_apply, submatrix_apply, Equiv.swap_apply_of_ne_of_ne hp hj, updateCol_ne hp]
    rfl
  · rw [pivot_of_ne hi]

variable [∀ i, Fintype (n i)]

theorem isUnit_pivot (h : IsUnit (v p)) : IsUnit (pivot p j v) := by
  refine Pi.isUnit_iff.2 fun i' ↦ ?_
  obtain rfl | hi := eq_or_ne i' i
  · rw [pivot_self]
    refine (isUnit_submatrix_equiv (.refl _) _).2 ((isUnit_iff_isUnit_det _).2 ?_)
    rwa [← cramer_apply, cramer_one]
  · rw [pivot_of_ne hi]
    exact isUnit_one

/-- The column `j` of the product with `pivot p j v` is `v` if and only if the column `j` of the
family is that of the identity. -/
theorem isFrame_iff_pivot_mul {K : Set (Σ i, n i)} (hj : ⟨i, j⟩ ∉ K)
    (hp : ⟨i, p⟩ ∈ insert ⟨i, j⟩ K) (hv : IsUnit (v p)) {M : ∀ i, Matrix (n i) (n i) B} :
    IsFrame K M ↔
      IsFrame (insert ⟨i, j⟩ K) (pivot p j v * M) ∧ ((pivot p j v * M) i).col j = v := by
  have hG := isUnit_pivot (j := j) hv
  have key (s : Σ i, n i) : (M s.1).col s.2 = (1 : Matrix (n s.1) (n s.1) B).col s.2 ↔
      ((pivot p j v * M) s.1).col s.2 = (pivot p j v s.1).col s.2 := by
    rw [← (hG.apply s.1).smul_left_cancel]
    exact .of_eq (congr_arg (_ = Matrix.col · s.2) (mul_one _))
  have hs {s : Σ i, n i} (hs : s ∉ insert ⟨i, j⟩ K) :
      (pivot p j v s.1).col s.2 = (1 : Matrix (n s.1) (n s.1) B).col s.2 :=
    col_pivot_of_ne (fun h ↦ hs (h ▸ hp)) fun h ↦ hs (.inl h)
  refine ⟨fun h ↦ ⟨⟨hG.mul h.isUnit, fun s hs' ↦ ?_⟩, ?_⟩, fun ⟨h, h'⟩ ↦ ⟨?_, fun s hs' ↦ ?_⟩⟩
  · exact ((key s).1 (h.col_eq s fun h ↦ hs' (.inr h))).trans (hs hs')
  · exact ((key ⟨i, j⟩).1 (h.col_eq _ hj)).trans col_pivot_self
  · obtain ⟨u, hu⟩ := hG
    exact (u.isUnit_units_mul _).1 (hu ▸ h.isUnit)
  · obtain rfl | hsj := eq_or_ne s ⟨i, j⟩
    · exact (key ⟨i, j⟩).2 (h'.trans col_pivot_self.symm)
    · have hs' : s ∉ insert ⟨i, j⟩ K := fun h ↦ h.elim hsj hs'
      exact (key s).2 ((h.col_eq s hs').trans (hs hs').symm)

end Supplements.EtaleCohomology
