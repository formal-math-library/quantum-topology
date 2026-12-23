/-
Constant singular cochains.
-/
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Parity

/-!
# Constant singular cochains

The constant cochain of degree `n` with value `a` has the coboundary `0` if `n` is even and the
constant cochain with value `a` if `n` is odd, since the `n + 2` faces of a simplex enter with
alternating signs.  Hence a constant cocycle of positive degree is a coboundary.

* `AlgebraicTopology.sum_neg_one_pow_smul_const`: the alternating sum of `m` copies of `a`.
* `AlgebraicTopology.singularCoboundary_const`: the coboundary of a constant cochain.
* `AlgebraicTopology.const_mem_singularCoboundaries`: a constant cocycle of positive degree is
  a coboundary.
-/

universe u v

open CategoryTheory Simplicial

namespace AlgebraicTopology

/-- The alternating sum of `m` copies of an element `a` of a commutative group is `0` if `m` is
even and `a` if `m` is odd. -/
theorem sum_neg_one_pow_smul_const {B : Type*} [AddCommGroup B] (a : B) (m : ℕ) :
    ∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • a = if Even m then 0 else a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hm : Even m
    · rw [if_pos hm, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hm), hm.neg_one_pow,
        one_smul, zero_add]
    · rw [if_neg hm, if_pos (by rw [Nat.even_add_one]; exact hm),
        (Nat.not_even_iff_odd.1 hm).neg_one_pow, neg_one_smul, add_neg_cancel]

variable (X : Type u) [TopologicalSpace X] (B : Type v) [AddCommGroup B]

/-- The coboundary of the constant singular cochain of degree `n` with value `a`: the zero
cochain if `n` is even, the constant cochain with value `a` if `n` is odd. -/
theorem singularCoboundary_const (n : ℕ) (a : B) :
    singularCoboundary ℤ X B n (fun _ => a) = fun _ => if Even n then 0 else a := by
  funext σ
  rw [singularCoboundary_apply_eq_sum, sum_neg_one_pow_smul_const]
  have h : Even (n + 2) ↔ Even n := by
    rw [Nat.even_add]
    simp
  simp only [h]

/-- A constant singular cochain of positive degree that is a cocycle is a coboundary. -/
theorem const_mem_singularCoboundaries (n : ℕ) (a : B)
    (h : (fun _ => a : singularCochain X B (n + 1)) ∈ singularCocyclesB ℤ X B (n + 1)) :
    (fun _ => a : singularCochain X B (n + 1)) ∈ singularCoboundariesB ℤ X B (n + 1) := by
  rw [mem_singularCoboundaries_succ_iff]
  by_cases hn : Even n
  · have h' := mem_singularCocycles_iff.1 h
    rw [singularCoboundary_const, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hn)] at h'
    refine ⟨0, ?_⟩
    rw [map_zero]
    funext σ
    exact (congrFun h' ((TopCat.toSSet.obj (TopCat.of X)).σ 0 σ)).symm
  · refine ⟨fun _ => a, ?_⟩
    rw [singularCoboundary_const, if_neg hn]

end AlgebraicTopology
