/-
The determinant of hooks and its recursion in one variable.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant of hooks

Adding one variable `X` takes `h_k` to the sum of `X ^ j h_(k - j)` and `e_k` to
`e_k + X e_(k - 1)`.  The hook with `A` cells of content at least zero and `b` cells below has
`(-1) ^ b` times its Schur function, `∑ (-1) ^ k e_k h_(A + b - k)` over `k ≤ b`, as its value here;
with one variable more its difference with the hook one arm cell shorter is its difference with
the hook one leg cell shorter.  By multilinearity the determinant of these values satisfies the same
recursion in sets of rows and columns.

## Main definitions

* `SkeinStructure.PlaneCurve.shiftHom`: one variable more.
* `SkeinStructure.PlaneCurve.hookValue`, `SkeinStructure.PlaneCurve.hookDet`.

## Main results

* `SkeinStructure.PlaneCurve.sum_shiftHom_hookDet`: the recursion.
-/

open Finset MvPolynomial
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- One variable more: `h_k` goes to `∑ X ^ j h_(k - j)`. -/
def shiftHom : MvPolynomial ℕ ℤ →+* Polynomial (MvPolynomial ℕ ℤ) :=
  eval₂Hom (Int.castRingHom _) fun m =>
    ∑ j ∈ range (m + 2), Polynomial.C (complete ℤ ((m + 1 - j : ℕ) : ℤ)) * Polynomial.X ^ j

/-- `h_0 = 1`. -/
@[simp]
theorem complete_zero : complete ℤ 0 = 1 := by simp [complete]

/-- `h_(m + 1)` is a variable. -/
theorem complete_natCast_succ (m : ℕ) : complete ℤ ((m + 1 : ℕ) : ℤ) = X m := by
  have h : ¬ ((m + 1 : ℕ) : ℤ) < 0 := by omega
  rw [complete, if_neg h, if_neg (by omega)]
  congr 1

/-- `e_0 = 1`. -/
@[simp]
theorem elementary_zero : elementary 0 = 1 := by rw [elementary]

/-- The signed sum of `h_i e_(n - i)` vanishes in positive degree. -/
theorem sum_complete_mul_elementary (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1) ^ i * complete ℤ (i : ℤ) * elementary (n - i) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', if_neg n.succ_ne_zero]
    simp only [pow_zero, one_mul, Nat.cast_zero, complete_zero, Nat.sub_zero]
    rw [elementary, Fin.sum_univ_eq_sum_range
      (fun i => (-1) ^ i * complete ℤ ((i : ℤ) + 1) * elementary (n - i)), ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [Nat.succ_sub_succ, pow_succ]
    push_cast
    ring

/-- The value of a complete function with one variable more. -/
theorem shiftHom_complete (k : ℕ) :
    shiftHom (complete ℤ (k : ℤ)) =
      ∑ j ∈ range (k + 1), Polynomial.C (complete ℤ ((k - j : ℕ) : ℤ)) * Polynomial.X ^ j := by
  cases k with
  | zero => simp
  | succ k => rw [complete_natCast_succ, shiftHom, eval₂Hom_X']

/-- The recursion of the complete functions in the new variable. -/
theorem shiftHom_complete_succ (k : ℕ) :
    shiftHom (complete ℤ ((k + 1 : ℕ) : ℤ)) =
      Polynomial.C (complete ℤ ((k + 1 : ℕ) : ℤ)) +
        Polynomial.X * shiftHom (complete ℤ (k : ℤ)) := by
  rw [shiftHom_complete, shiftHom_complete, sum_range_succ', mul_sum, add_comm, pow_zero, mul_one,
    Nat.sub_zero]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [Nat.succ_sub_succ, pow_succ]
  ring

/-- The value of an elementary function with one variable more. -/
theorem shiftHom_elementary_succ (n : ℕ) :
    shiftHom (elementary (n + 1)) =
      Polynomial.C (elementary (n + 1)) + Polynomial.X * Polynomial.C (elementary n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h0 := congrArg shiftHom (sum_complete_mul_elementary (n + 1))
    rw [if_neg n.succ_ne_zero, map_zero, map_sum, sum_range_succ'] at h0
    simp only [pow_zero, one_mul, Nat.cast_zero, complete_zero, Nat.sub_zero,
      Nat.succ_sub_succ, map_mul, map_pow, map_neg, map_one, shiftHom_complete_succ] at h0
    rw [eq_neg_of_add_eq_zero_right h0, neg_eq_iff_eq_neg]
    simp only [mul_add, add_mul, sum_add_distrib]
    have hlow : ∑ i ∈ range (n + 1),
        (-1) ^ (i + 1) * (Polynomial.X * shiftHom (complete ℤ (i : ℤ))) *
        shiftHom (elementary (n - i)) =
        -(Polynomial.X * shiftHom (if n = 0 then 1 else 0)) := by
      rw [← sum_complete_mul_elementary n, map_sum, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [hlow, sum_range_succ]
    have hhigh : ∀ i ∈ range n, (-1) ^ (i + 1) *
        Polynomial.C (complete ℤ ((i + 1 : ℕ) : ℤ)) * shiftHom (elementary (n - i)) =
        Polynomial.C ((-1) ^ (i + 1) * complete ℤ ((i + 1 : ℕ) : ℤ) * elementary (n - i)) +
          Polynomial.X * Polynomial.C
            ((-1) ^ (i + 1) * complete ℤ ((i + 1 : ℕ) : ℤ) * elementary (n - 1 - i)) := by
      intro i hi
      have := mem_range.1 hi
      obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
      rw [hm, ih m (by omega), show n - 1 - i = m by omega]
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [sum_congr rfl hhigh, sum_add_distrib, ← mul_sum, ← map_sum, ← map_sum, Nat.sub_self,
      elementary_zero, map_one, mul_one]
    have h1 := sum_complete_mul_elementary (n + 1)
    rw [if_neg n.succ_ne_zero, sum_range_succ', sum_range_succ] at h1
    simp only [pow_zero, one_mul, Nat.cast_zero, complete_zero, Nat.sub_zero,
      Nat.succ_sub_succ, Nat.sub_self, elementary_zero, mul_one] at h1
    have h2 : (∑ i ∈ range n, (-1) ^ (i + 1) * complete ℤ ((i + 1 : ℕ) : ℤ) *
        elementary (n - 1 - i)) = -(elementary n - if n = 0 then 1 else 0) := by
      cases n with
      | zero => simp
      | succ m =>
        have h := sum_complete_mul_elementary (m + 1)
        rw [sum_range_succ', if_neg m.succ_ne_zero] at h
        simp only [pow_zero, one_mul, Nat.cast_zero, complete_zero, Nat.sub_zero,
          Nat.succ_sub_succ] at h
        simp only [if_neg m.succ_ne_zero, sub_zero, Nat.add_sub_cancel]
        exact eq_neg_of_add_eq_zero_left h
    rw [h2]
    have h3 := congrArg (Polynomial.C (R := MvPolynomial ℕ ℤ)) h1
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_zero] at h3
    simp only [map_neg, map_sub, apply_ite Polynomial.C, apply_ite shiftHom, map_one,
      map_zero]
    linear_combination h3

/-- `(-1) ^ b` times the Schur function of the hook with `A` cells of content at least zero and `b`
cells below, for positive `A` (`Published2.Links.PlaneCurve.hookValue_succ`). -/
def hookValue (A b : ℕ) : MvPolynomial ℕ ℤ :=
  ∑ k ∈ range (b + 1), (-1) ^ k * elementary k * complete ℤ ((A + b - k : ℕ) : ℤ)

/-- A hook with no cell of content at least zero. -/
theorem hookValue_zero (b : ℕ) : hookValue 0 b = if b = 0 then 1 else 0 := by
  rw [hookValue, ← sum_range_reflect]
  have h : ∀ i ∈ range (b + 1),
      (-1) ^ (b + 1 - 1 - i) * elementary (b + 1 - 1 - i) *
          complete ℤ ((0 + b - (b + 1 - 1 - i) : ℕ) : ℤ) =
        (-1) ^ b * ((-1) ^ i * complete ℤ (i : ℤ) * elementary (b - i)) := by
    intro i hi
    have hib : i ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show b + 1 - 1 - i = b - i by omega, show 0 + b - (b - i) = i by omega,
      (neg_one_pow_congr (by
        simp only [Nat.even_sub hib, Nat.even_add]) :
        (-1 : MvPolynomial ℕ ℤ) ^ (b - i) = (-1) ^ (b + i))]
    ring
  rw [sum_congr rfl h, ← mul_sum, sum_complete_mul_elementary]
  split_ifs with hb <;> simp [hb]

/-- The identity of hooks in one variable more. -/
theorem shiftHom_hookValue_sub (A b : ℕ) :
    shiftHom (hookValue (A + 1) b) - Polynomial.X * shiftHom (hookValue A b) =
      Polynomial.C (hookValue (A + 1) b) -
        Polynomial.X * if b = 0 then 0 else Polynomial.C (hookValue (A + 1) (b - 1)) := by
  have h : shiftHom (hookValue (A + 1) b) - Polynomial.X * shiftHom (hookValue A b) =
      ∑ k ∈ range (b + 1), shiftHom (elementary k) * Polynomial.C
        ((-1) ^ k * complete ℤ ((A + 1 + b - k : ℕ) : ℤ)) := by
    simp only [hookValue, map_sum, mul_sum, ← sum_sub_distrib, map_mul, map_pow, map_neg, map_one]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [show A + 1 + b - k = A + b - k + 1 by omega, shiftHom_complete_succ]
    ring
  rw [h, sum_range_succ']
  cases b with
  | zero => simp [hookValue]
  | succ b =>
    simp only [if_neg b.succ_ne_zero, Nat.add_sub_cancel, hookValue]
    rw [sum_range_succ' (fun k => (-1) ^ k * elementary k *
        complete ℤ ((A + 1 + (b + 1) - k : ℕ) : ℤ)) (b + 1)]
    simp only [map_add, map_sum, map_mul, map_pow, map_neg, map_one, elementary_zero, mul_sum,
      pow_zero, one_mul, Nat.sub_zero]
    rw [add_sub_right_comm, add_left_inj, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [shiftHom_elementary_succ, show A + 1 + (b + 1) - (k + 1) = A + 1 + b - k by omega,
      pow_succ]
    ring

variable {d : ℕ}

/-- The determinant of the signed values `hookValue` of two families of lengths. -/
def hookDet (A b : Fin d → ℕ) : MvPolynomial ℕ ℤ :=
  Matrix.det (Matrix.of fun i j => hookValue (A i) (b j))

/-- A determinant whose rows are sums, as a sum over sets of rows. -/
theorem det_add_smul {R : Type*} [CommRing R] (c : R) (P Q : Fin d → Fin d → R) :
    (Matrix.of fun i j => P i j + c * Q i j).det =
      ∑ S : Finset (Fin d), c ^ S.card * (Matrix.of (S.piecewise Q P)).det := by
  classical
  have h : (Matrix.of fun i j => P i j + c * Q i j).det = Matrix.detRowAlternating.toMultilinearMap
      ((fun i => c • Q i) + fun i => P i) :=
    congrArg Matrix.det (Matrix.ext fun i j => add_comm (P i j) (c * Q i j))
  rw [h, MultilinearMap.map_add_univ]
  refine sum_congr rfl fun S _ => ?_
  have hp : S.piecewise (fun i => c • Q i) (fun i => P i) =
      S.piecewise (fun i => c • S.piecewise Q P i) (S.piecewise Q P) := by
    funext i
    by_cases hi : i ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, Finset.piecewise_eq_of_mem _ _ _ hi]
      exact congrArg (c • ·) (Finset.piecewise_eq_of_mem (π := fun _ => Fin d → R) _ _ _ hi).symm
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi]
      exact (Finset.piecewise_eq_of_notMem (π := fun _ => Fin d → R) _ _ _ hi).symm
  rw [hp, MultilinearMap.map_piecewise_smul _ (fun _ => c) (S.piecewise Q P) S, prod_const,
    smul_eq_mul]
  rfl

/-- One cell less in the places of `S`. -/
def lowerOn (f : Fin d → ℕ) (S : Finset (Fin d)) (i : Fin d) : ℕ :=
  if i ∈ S then f i - 1 else f i

/-- **The recursion of the determinant of hooks.** -/
theorem sum_shiftHom_hookDet (A b : Fin d → ℕ) (hA : ∀ i, 0 < A i) :
    ∑ T : Finset (Fin d), (-Polynomial.X) ^ T.card * shiftHom (hookDet (lowerOn A T) b) =
      ∑ S ∈ (univ.filter fun j => 0 < b j).powerset,
        (-Polynomial.X) ^ S.card * Polynomial.C (hookDet A (lowerOn b S)) := by
  set c : Polynomial (MvPolynomial ℕ ℤ) := -Polynomial.X with hc
  have hl : ∀ T : Finset (Fin d), shiftHom (hookDet (lowerOn A T) b) =
      (Matrix.of (T.piecewise (fun i j => shiftHom (hookValue (A i - 1) (b j)))
        fun i j => shiftHom (hookValue (A i) (b j)))).det := fun T => by
    rw [hookDet, RingHom.map_det]
    congr 1
    ext i j
    by_cases hi : i ∈ T <;> simp [lowerOn, hi]
  let Q' : Fin d → Fin d → Polynomial (MvPolynomial ℕ ℤ) := fun j i =>
    if b j = 0 then 0 else Polynomial.C (hookValue (A i) (b j - 1))
  let P' : Fin d → Fin d → Polynomial (MvPolynomial ℕ ℤ) := fun j i =>
    Polynomial.C (hookValue (A i) (b j))
  have hr : ∀ S : Finset (Fin d), S ⊆ univ.filter (fun j => 0 < b j) →
      Polynomial.C (hookDet A (lowerOn b S)) = (Matrix.of (S.piecewise Q' P')).det := fun S hS => by
    rw [hookDet, RingHom.map_det, ← Matrix.det_transpose]
    congr 1
    ext j i
    by_cases hj : j ∈ S
    · have := (Finset.mem_filter.1 (hS hj)).2
      simp [lowerOn, hj, Q', this.ne']
    · simp [lowerOn, hj, P']
  have hz : ∀ S : Finset (Fin d), S ∉ (univ.filter fun j => 0 < b j).powerset →
      (Matrix.of (S.piecewise Q' P')).det = 0 := fun S hS => by
    obtain ⟨j, hjS, hj⟩ := Finset.not_subset.1 (mt Finset.mem_powerset.2 hS)
    refine Matrix.det_eq_zero_of_row_eq_zero j fun i => ?_
    have : b j = 0 := by simpa using hj
    simp [hjS, Q', this]
  have hrhs : ∑ S ∈ (univ.filter fun j => 0 < b j).powerset,
        c ^ S.card * Polynomial.C (hookDet A (lowerOn b S)) =
      ∑ S : Finset (Fin d), c ^ S.card * (Matrix.of (S.piecewise Q' P')).det := by
    rw [← sum_subset (subset_univ _) fun S _ hS => by rw [hz S hS, mul_zero]]
    exact sum_congr rfl fun S hS => by rw [hr S (mem_powerset.1 hS)]
  rw [hrhs, sum_congr rfl fun T _ => by rw [hl T]]
  refine (det_add_smul c _ _).symm.trans (Eq.trans ?_ (det_add_smul c P' Q'))
  rw [← Matrix.det_transpose]
  refine congrArg Matrix.det (Matrix.ext fun j i => ?_)
  obtain ⟨a, ha⟩ : ∃ a, A i = a + 1 := ⟨A i - 1, (Nat.succ_pred_eq_of_pos (hA i)).symm⟩
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  simp only [hc, P', Q', ha, Nat.add_sub_cancel]
  linear_combination shiftHom_hookValue_sub a (b j)

end SkeinStructure.PlaneCurve

end
