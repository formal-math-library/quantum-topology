import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Invertibility of the `S`-matrix and transparent labels

The numerical core of the modularity criterion of Müger (a pre-modular category is modular if and
only if its global dimension is nonzero and its Müger centre is trivial; Müger, *From subfactors
to categories and topology II*, Corollary 7.11, and *On the structure of modular categories*,
Corollary 2.16), in the form given by Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.20.12.

On a finite label set `I` we are given structure constants `N : I → I → I → ℕ`, a duality
`dual : I → I`, a unit label `one : I`, a square matrix `S`, a function `d : I → k` and a
predicate `T` on labels (the transparent labels).  No invertibility of `S` is assumed: its place
is taken by the vanishing of `∑ x, d x * S x w` for non-transparent `w`, which in a pre-modular
category is a consequence of Lemma 8.20.3 of Etingof–Gelaki–Nikshych–Ostrik.
-/

namespace ModularData

open Finset Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

/-- The square of the `S`-matrix without assuming invertibility: if `∑ x, d x * S x w` vanishes
for `w ≠ one` and equals `D` for `w = one`, then the `(y, z)` entry of `S * S` is `D` when
`z = dual y` and `0` otherwise. -/
theorem S_mul_S_apply_of_sum_dim_mul_S {D : k}
    (hN1 : ∀ y z, N y z one = if z = dual y then 1 else 0)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x)
    (hv : ∀ w, ∑ x, d x * S x w = if w = one then D else 0) (y z : I) :
    (S * S) y z = if z = dual y then D else 0 := by
  rw [Matrix.mul_apply]
  calc ∑ x, S y x * S x z
      = ∑ x, ∑ w, (N y z w : k) * (d x * S x w) := by
        refine sum_congr rfl fun x _ => ?_
        rw [hsymm y x, hS x y z, mul_sum]
        exact sum_congr rfl fun w _ => by ring
    _ = ∑ w, (N y z w : k) * ∑ x, d x * S x w := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ => by rw [mul_sum]
    _ = (N y z one : k) * D := by
        simp_rw [hv]
        simp
    _ = if z = dual y then D else 0 := by
        rw [hN1]
        split_ifs <;> simp

/-- If `S * S` is `D` times the permutation matrix of an involution `dual` and `D ≠ 0`, then `S`
is invertible. -/
theorem isUnit_det_of_S_mul_S_apply {D : k} (hD : D ≠ 0) (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0) : IsUnit S.det := by
  have h4 : (S * S) * (S * S) = (D * D) • (1 : Matrix I I k) := by
    ext y z
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [hSS]
    rw [sum_eq_single (dual y)]
    · rw [hdual y]
      by_cases hyz : y = z
      · simp [hyz]
      · simp [hyz, Ne.symm hyz]
    · intro w _ hw
      simp [hw]
    · intro h
      exact absurd (mem_univ _) h
  have hdet : IsUnit ((S * S) * (S * S)).det := by
    rw [h4, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (IsUnit.mk0 _ (mul_ne_zero hD hD)).pow _
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hdet)

/-- **Modularity criterion, numerical form** (Müger; Etingof–Gelaki–Nikshych–Ostrik,
Proposition 8.20.12).  Let `T` be a predicate on labels such that `S x w = d x * d w` for all `x`
when `T w` holds, and `∑ x, d x * S x w = 0` when it does not.  Then `S` is invertible if and
only if `∑ x, d x ^ 2 ≠ 0` and the unit label is the only label satisfying `T`. -/
theorem isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one (T : I → Prop)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y z, N y z one = if z = dual y then 1 else 0)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x) (hd1 : d one = 1)
    (hT : ∀ w, T w → ∀ x, S x w = d x * d w)
    (hhaar : ∀ w, ¬ T w → ∑ x, d x * S x w = 0) :
    IsUnit S.det ↔ ∑ x, d x ^ 2 ≠ 0 ∧ ∀ w, T w → w = one := by
  constructor
  · intro hdet
    have hSunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hdet
    constructor
    · intro hD
      have hinj := Matrix.vecMul_injective_iff_isUnit.mpr hSunit
      have h0 : d ᵥ* S = (0 : I → k) ᵥ* S := by
        ext w
        rw [Matrix.zero_vecMul, Pi.zero_apply]
        change ∑ x, d x * S x w = 0
        by_cases hw : T w
        · calc ∑ x, d x * S x w = (∑ x, d x ^ 2) * d w := by
                rw [sum_mul]
                exact sum_congr rfl fun x _ => by rw [hT w hw x]; ring
            _ = 0 := by rw [hD, zero_mul]
        · exact hhaar w hw
      have h1 := congrFun (hinj h0) one
      rw [hd1] at h1
      exact one_ne_zero h1
    · intro w hw
      by_contra hne
      have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hSunit
      have h0 : S *ᵥ (Pi.single w 1 - d w • Pi.single one 1) = S *ᵥ (0 : I → k) := by
        ext x
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec_zero, Pi.zero_apply, MulOpposite.op_one,
          one_smul, Matrix.col_apply]
        rw [hT w hw x, hone]
        ring
      have h1 := congrFun (hinj h0) w
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [Pi.single_eq_of_ne hne, mul_zero, sub_zero] at h1
      exact one_ne_zero h1
  · rintro ⟨hD, hT1⟩
    refine isUnit_det_of_S_mul_S_apply hD hdual
      (S_mul_S_apply_of_sum_dim_mul_S hN1 hS hsymm fun w => ?_)
    split_ifs with hw
    · subst hw
      exact sum_congr rfl fun x _ => by rw [hone, sq]
    · exact hhaar w fun h => hw (hT1 w h)

end ModularData
