/-
Quadratic differential operators in terms of the logarithm of the function they act on.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic differential operators and logarithms

Let `L` be a differential operator that is quadratic in the variables `x j` and the `ħ ∂ⱼ`.  Then
`exp (-Ω / ħ) L (exp (Ω / ħ))` is a polynomial in the `x j`, in `ħ` and in the derivatives of `Ω`.
For two such operators `L` and `L'` the derivative of the first expression in the direction of the
second one is symmetric in `L` and `L'`, except for a part of lower order.

## Main definitions

* `TopologicalRecursion.Symmetry.quadratic`: the expression for `L`.
* `TopologicalRecursion.Symmetry.linearised`: its derivative in a direction.

## Main result

* `TopologicalRecursion.Symmetry.linearised_quadratic_sub`: the part that is not symmetric.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open MvPolynomial Finset

variable {I K : Type*} [CommRing K] (S : Finset I) (a a' : K) (P Q R P' Q' R' : I → I → K)
  (Ω : MvPolynomial (Option I) K)

/-- The quotient `exp (-Ω / ħ) L (exp (Ω / ħ))` for the operator `L` that is the sum of `a ħ` and of
`P j l ħ² ∂ⱼ ∂ₗ + 2 Q j l ħ x l ∂ⱼ + R j l x j x l` for the `j` and `l` in `S`.  The variable `none`
is `ħ`. -/
def quadratic : MvPolynomial (Option I) K :=
  C a * X none + ∑ j ∈ S, ∑ l ∈ S,
    (C (P j l) * (X none * pderiv (some j) (pderiv (some l) Ω) +
        pderiv (some j) Ω * pderiv (some l) Ω) +
      2 * C (Q j l) * (pderiv (some j) Ω * X (some l)) + C (R j l) * (X (some j) * X (some l)))

/-- Half the coefficient of the derivative by `x j` in `linearised`. -/
def drift (j : I) : MvPolynomial (Option I) K :=
  ∑ l ∈ S, (C (P j l) * pderiv (some l) Ω + C (Q j l) * X (some l))

/-- The derivative of `quadratic` at `Ω` in the direction `f`. -/
def linearised (f : MvPolynomial (Option I) K) : MvPolynomial (Option I) K :=
  X none * ∑ j ∈ S, ∑ l ∈ S, C (P j l) * pderiv (some j) (pderiv (some l) f) +
    2 * ∑ j ∈ S, drift S P Q Ω j * pderiv (some j) f

variable {S a a' P Q R P' Q' R' Ω}

theorem linearised_sub (f g : MvPolynomial (Option I) K) :
    linearised S P Q Ω (f - g) = linearised S P Q Ω f - linearised S P Q Ω g := by
  simp only [linearised, map_sub, mul_sub, sum_sub_distrib]
  ring

theorem linearised_mem {f : MvPolynomial (Option I) K} {V : Submodule K (MvPolynomial (Option I) K)}
    (h1 : ∀ j l, X none * pderiv (some j) (pderiv (some l) f) ∈ V)
    (h2 : ∀ j l, X (some l) * pderiv (some j) f ∈ V)
    (h3 : ∀ j l, pderiv (some l) Ω * pderiv (some j) f ∈ V) : linearised S P Q Ω f ∈ V := by
  have h4 : ∀ (r : K) {g : MvPolynomial (Option I) K}, g ∈ V → C r * g ∈ V := fun r g hg => by
    rw [C_mul']
    exact V.smul_mem r hg
  have h5 : ∑ j ∈ S, drift S P Q Ω j * pderiv (some j) f ∈ V := V.sum_mem fun j _ => by
    rw [drift, sum_mul]
    refine V.sum_mem fun l _ => ?_
    rw [add_mul, mul_assoc, mul_assoc]
    exact V.add_mem (h4 _ (h3 j l)) (h4 _ (h2 j l))
  rw [linearised, mul_sum, two_mul]
  refine V.add_mem (V.sum_mem fun j _ => ?_) (V.add_mem h5 h5)
  rw [mul_sum]
  refine V.sum_mem fun l _ => ?_
  rw [mul_left_comm]
  exact h4 _ (h1 j l)

variable [DecidableEq I]

theorem pderiv_quadratic (hP : ∀ j l, P j l = P l j) (hR : ∀ j l, R j l = R l j) (k : I) :
    pderiv (some k) (quadratic S a P Q R Ω) = linearised S P Q Ω (pderiv (some k) Ω) +
      if k ∈ S then 2 * drift S (fun j l => Q l j) R Ω k else 0 := by
  have h2 : pderiv (some k) (2 : MvPolynomial (Option I) K) = 0 := (pderiv _).map_natCast 2
  have hX : ∀ l, pderiv (some k) (X (some l) : MvPolynomial (Option I) K) =
      if l = k then 1 else 0 := fun l => by simp [pderiv_X, Pi.single_apply]
  have h0 : pderiv (some k) (X none : MvPolynomial (Option I) K) = 0 := pderiv_X_of_ne (by simp)
  have e1 : ∀ j l, pderiv (some k) (C (P j l) * (X none * pderiv (some j) (pderiv (some l) Ω) +
        pderiv (some j) Ω * pderiv (some l) Ω) +
      2 * C (Q j l) * (pderiv (some j) Ω * X (some l)) + C (R j l) * (X (some j) * X (some l))) =
      X none * (C (P j l) * pderiv (some j) (pderiv (some l) (pderiv (some k) Ω))) +
      C (P j l) * pderiv (some l) Ω * pderiv (some j) (pderiv (some k) Ω) +
        C (P l j) * pderiv (some j) Ω * pderiv (some l) (pderiv (some k) Ω) +
      2 * (C (Q j l) * X (some l) * pderiv (some j) (pderiv (some k) Ω)) +
        (if l = k then 2 * (C (Q j k) * pderiv (some j) Ω) else 0) +
      (if j = k then C (R l k) * X (some l) else 0) +
        if l = k then C (R j k) * X (some j) else 0 := by
    intro j l
    rw [pderiv_pderiv_swap (some l) (some k) Ω, pderiv_pderiv_swap (some j) (some k) Ω,
      pderiv_pderiv_swap (some j) (some k)]
    simp only [map_add, pderiv_mul, pderiv_C, h2, h0, hX]
    rw [hP l j]
    split_ifs with h3 h4 h4
    · subst h3; subst h4; ring
    · subst h3; ring
    · subst h4; rw [hR j l]; ring
    · ring
  have e2 : ∑ j ∈ S, ∑ l ∈ S, C (P l j) * pderiv (some j) Ω *
      pderiv (some l) (pderiv (some k) Ω) = ∑ j ∈ S, ∑ l ∈ S, C (P j l) * pderiv (some l) Ω *
        pderiv (some j) (pderiv (some k) Ω) := sum_comm
  have e3 : ∑ j ∈ S, ∑ l ∈ S, (if j = k then C (R l k) * X (some l) else 0 :
      MvPolynomial (Option I) K) = ∑ j ∈ S, ∑ l ∈ S, if l = k then C (R j k) * X (some j) else 0 :=
    sum_comm
  rw [quadratic, map_add, pderiv_C_mul, h0, mul_zero, zero_add, map_sum, sum_congr rfl fun j _ =>
    (map_sum (pderiv (some k)) _ S).trans (sum_congr rfl fun l _ => e1 j l)]
  simp only [sum_add_distrib, e2, e3, sum_ite_eq', linearised, drift, sum_mul, add_mul, mul_sum,
    mul_add]
  split_ifs with hk
  · simp only [sum_add_distrib, two_mul, hR k]
    ring
  · simp only [sum_const_zero, add_zero, two_mul, sum_add_distrib]
    ring

theorem pderiv_drift {k : I} (hk : k ∈ S) (j : I) : pderiv (some k) (drift S P Q Ω j) =
    ∑ l ∈ S, C (P j l) * pderiv (some k) (pderiv (some l) Ω) + C (Q j k) := by
  have hX : ∀ l, pderiv (some k) (X (some l) : MvPolynomial (Option I) K) =
      if l = k then 1 else 0 := fun l => by simp [pderiv_X, Pi.single_apply]
  simp only [drift, map_sum, map_add, pderiv_C_mul, hX, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq', if_pos hk]

theorem pderiv_linearised {k : I} (hk : k ∈ S) (f : MvPolynomial (Option I) K) :
    pderiv (some k) (linearised S P Q Ω f) = linearised S P Q Ω (pderiv (some k) f) +
      2 * ∑ j ∈ S, (∑ l ∈ S, C (P j l) * pderiv (some k) (pderiv (some l) Ω) + C (Q j k)) *
        pderiv (some j) f := by
  have h2 : pderiv (some k) (2 : MvPolynomial (Option I) K) = 0 := (pderiv _).map_natCast 2
  have h0 : pderiv (some k) (X none : MvPolynomial (Option I) K) = 0 := pderiv_X_of_ne (by simp)
  have e1 : pderiv (some k) (∑ j ∈ S, ∑ l ∈ S, C (P j l) * pderiv (some j) (pderiv (some l) f)) =
      ∑ j ∈ S, ∑ l ∈ S, C (P j l) * pderiv (some j) (pderiv (some l) (pderiv (some k) f)) := by
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [pderiv_C_mul, pderiv_pderiv_swap, pderiv_pderiv_swap (some k)]
  have e2 : pderiv (some k) (∑ j ∈ S, drift S P Q Ω j * pderiv (some j) f) =
      ∑ j ∈ S, drift S P Q Ω j * pderiv (some j) (pderiv (some k) f) +
        ∑ j ∈ S, (∑ l ∈ S, C (P j l) * pderiv (some k) (pderiv (some l) Ω) + C (Q j k)) *
          pderiv (some j) f := by
    rw [map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [pderiv_mul, pderiv_drift hk, pderiv_pderiv_swap (some k)]
    ring
  rw [linearised, map_add, pderiv_mul, pderiv_mul, h0, h2, e1, e2, linearised]
  ring

omit [CommRing K] [DecidableEq I] in
theorem sum_pair_comm [AddCommMonoid K] (S : Finset I) (f : I → I → I → I → K) :
    ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, f j l m n =
      ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, f m n j l := by
  have h (g : I → I → I → K) : ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, g j l m =
      ∑ m ∈ S, ∑ j ∈ S, ∑ l ∈ S, g j l m := (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  exact (h _).trans (sum_congr rfl fun _ _ => h _)

/-- The derivative in the direction of another such expression.  The first four summands are
symmetric in the two operators. -/
theorem linearised_quadratic (hP : ∀ j l, P j l = P l j) (hP' : ∀ j l, P' j l = P' l j)
    (hR' : ∀ j l, R' j l = R' l j) :
    linearised S P Q Ω (quadratic S a' P' Q' R' Ω) =
      X none * (X none * ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P j l) * (C (P' m n) *
        pderiv (some m) (pderiv (some n) (pderiv (some j) (pderiv (some l) Ω))))) +
      2 * X none * (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P j l) * (C (P' m n) *
        (pderiv (some j) (pderiv (some n) Ω) * pderiv (some m) (pderiv (some l) Ω)))) +
      2 * X none * (∑ m ∈ S, drift S P' Q' Ω m * ∑ j ∈ S, ∑ l ∈ S, C (P j l) *
          pderiv (some j) (pderiv (some l) (pderiv (some m) Ω)) +
        ∑ m ∈ S, drift S P Q Ω m * ∑ j ∈ S, ∑ l ∈ S, C (P' j l) *
          pderiv (some j) (pderiv (some l) (pderiv (some m) Ω))) +
      4 * (∑ j ∈ S, ∑ m ∈ S, drift S P Q Ω j * (drift S P' Q' Ω m *
        pderiv (some m) (pderiv (some j) Ω))) +
      4 * (∑ j ∈ S, drift S P Q Ω j * drift S (fun j l => Q' l j) R' Ω j) +
      4 * X none * (∑ j ∈ S, ∑ m ∈ S, pderiv (some j) (pderiv (some m) Ω) *
        ∑ l ∈ S, C (P j l * Q' m l)) +
      2 * X none * ∑ j ∈ S, ∑ l ∈ S, C (P j l * R' j l) := by
  have e1 : ∀ j ∈ S, pderiv (some j) (quadratic S a' P' Q' R' Ω) =
      linearised S P' Q' Ω (pderiv (some j) Ω) + 2 * drift S (fun j l => Q' l j) R' Ω j :=
    fun j hj => by rw [pderiv_quadratic hP' hR', if_pos hj]
  have h2 : ∀ j, pderiv (some j) (2 : MvPolynomial (Option I) K) = 0 := fun j =>
    (pderiv _).map_natCast 2
  have e2 : ∀ j ∈ S, ∀ l ∈ S, pderiv (some j) (pderiv (some l) (quadratic S a' P' Q' R' Ω)) =
      linearised S P' Q' Ω (pderiv (some j) (pderiv (some l) Ω)) +
      2 * ∑ m ∈ S, (∑ n ∈ S, C (P' m n) * pderiv (some j) (pderiv (some n) Ω) + C (Q' m j)) *
        pderiv (some m) (pderiv (some l) Ω) +
      2 * (∑ m ∈ S, C (Q' m l) * pderiv (some j) (pderiv (some m) Ω) + C (R' l j)) :=
    fun j hj l hl => by
      rw [e1 l hl, map_add, pderiv_linearised hj, pderiv_mul, h2, pderiv_drift hj]
      ring
  rw [linearised, sum_congr rfl fun j hj => sum_congr rfl fun l hl => congrArg (C (P j l) * ·)
    (e2 j hj l hl), sum_congr rfl fun j hj => congrArg (drift S P Q Ω j * ·) (e1 j hj)]
  have g1 : ∑ j ∈ S, ∑ l ∈ S, C (P j l) * linearised S P' Q' Ω
      (pderiv (some j) (pderiv (some l) Ω)) =
      X none * (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P j l) * (C (P' m n) *
        pderiv (some m) (pderiv (some n) (pderiv (some j) (pderiv (some l) Ω))))) +
      2 * ∑ m ∈ S, drift S P' Q' Ω m * ∑ j ∈ S, ∑ l ∈ S, C (P j l) *
          pderiv (some j) (pderiv (some l) (pderiv (some m) Ω)) := by
    have h : ∑ m ∈ S, drift S P' Q' Ω m * ∑ j ∈ S, ∑ l ∈ S, C (P j l) *
        pderiv (some j) (pderiv (some l) (pderiv (some m) Ω)) =
        ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, C (P j l) * (drift S P' Q' Ω m *
          pderiv (some m) (pderiv (some j) (pderiv (some l) Ω))) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_comm.trans (sum_congr rfl fun l _ =>
        sum_congr rfl fun m _ => ?_)
      rw [pderiv_pderiv_swap (some l) (some m), pderiv_pderiv_swap (some j) (some m)]
      ring
    rw [h]
    simp only [linearised, mul_add, sum_add_distrib, mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    · exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
    · exact sum_congr rfl fun m _ => by ring
  have g2 : ∑ j ∈ S, ∑ l ∈ S, C (P j l) * (2 * ∑ m ∈ S,
      (∑ n ∈ S, C (P' m n) * pderiv (some j) (pderiv (some n) Ω) + C (Q' m j)) *
        pderiv (some m) (pderiv (some l) Ω)) =
      2 * (∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P j l) * (C (P' m n) *
        (pderiv (some j) (pderiv (some n) Ω) * pderiv (some m) (pderiv (some l) Ω)))) +
      2 * (∑ j ∈ S, ∑ m ∈ S, pderiv (some j) (pderiv (some m) Ω) *
        ∑ l ∈ S, C (P j l * Q' m l)) := by
    have h : ∑ j ∈ S, ∑ m ∈ S, pderiv (some j) (pderiv (some m) Ω) * ∑ l ∈ S, C (P j l * Q' m l) =
        ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, C (P j l) * (C (Q' m j) *
          pderiv (some m) (pderiv (some l) Ω)) := by
      rw [sum_comm (f := fun j l => ∑ m ∈ S, C (P j l) * (C (Q' m j) *
          pderiv (some m) (pderiv (some l) Ω)))]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [hP l j, pderiv_pderiv_swap (some m), C_mul]
      ring
    rw [h]
    simp only [add_mul, sum_add_distrib, mul_add, mul_sum, sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    · exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
    · exact sum_congr rfl fun m _ => by ring
  have g3 : ∑ j ∈ S, ∑ l ∈ S, C (P j l) * (2 * (∑ m ∈ S, C (Q' m l) *
      pderiv (some j) (pderiv (some m) Ω) + C (R' l j))) =
      2 * (∑ j ∈ S, ∑ m ∈ S, pderiv (some j) (pderiv (some m) Ω) *
        ∑ l ∈ S, C (P j l * Q' m l)) + 2 * ∑ j ∈ S, ∑ l ∈ S, C (P j l * R' j l) := by
    have h : ∑ j ∈ S, ∑ m ∈ S, pderiv (some j) (pderiv (some m) Ω) * ∑ l ∈ S, C (P j l * Q' m l) =
        ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, C (P j l) * (C (Q' m l) *
          pderiv (some j) (pderiv (some m) Ω)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [C_mul]
      ring
    rw [h]
    simp only [sum_add_distrib, mul_add, mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    · exact sum_congr rfl fun m _ => by ring
    · rw [hR' l j, C_mul]
      ring
  have g4 : ∑ j ∈ S, drift S P Q Ω j * linearised S P' Q' Ω (pderiv (some j) Ω) =
      X none * (∑ m ∈ S, drift S P Q Ω m * ∑ j ∈ S, ∑ l ∈ S, C (P' j l) *
          pderiv (some j) (pderiv (some l) (pderiv (some m) Ω))) +
      2 * ∑ j ∈ S, ∑ m ∈ S, drift S P Q Ω j * (drift S P' Q' Ω m *
        pderiv (some m) (pderiv (some j) Ω)) := by
    simp only [linearised, mul_add, sum_add_distrib, mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun j _ => ?_
    · exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
    · exact sum_congr rfl fun m _ => by ring
  have g5 : ∑ j ∈ S, drift S P Q Ω j * (2 * drift S (fun j l => Q' l j) R' Ω j) =
      2 * ∑ j ∈ S, drift S P Q Ω j * drift S (fun j l => Q' l j) R' Ω j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [mul_add, sum_add_distrib] at g1 g2 g3 g4 g5 ⊢
  rw [g1, g2, g4, g5]
  linear_combination X none * g3

/-- **The commutator of two quadratic operators**, in terms of the logarithm. -/
theorem linearised_quadratic_sub (hP : ∀ j l, P j l = P l j) (hR : ∀ j l, R j l = R l j)
    (hP' : ∀ j l, P' j l = P' l j) (hR' : ∀ j l, R' j l = R' l j) :
    linearised S P Q Ω (quadratic S a' P' Q' R' Ω) - linearised S P' Q' Ω (quadratic S a P Q R Ω) =
      4 * (∑ j ∈ S, (drift S P Q Ω j * drift S (fun j l => Q' l j) R' Ω j -
        drift S P' Q' Ω j * drift S (fun j l => Q l j) R Ω j)) +
      4 * X none * (∑ j ∈ S, ∑ m ∈ S, pderiv (some j) (pderiv (some m) Ω) *
        ∑ l ∈ S, C (P j l * Q' m l - P' j l * Q m l)) +
      2 * X none * ∑ j ∈ S, ∑ l ∈ S, C (P j l * R' j l - P' j l * R j l) := by
  have h1 : ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P' j l) * (C (P m n) *
      pderiv (some m) (pderiv (some n) (pderiv (some j) (pderiv (some l) Ω)))) =
      ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P j l) * (C (P' m n) *
        pderiv (some m) (pderiv (some n) (pderiv (some j) (pderiv (some l) Ω)))) := by
    rw [sum_pair_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun m _ =>
      sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, pderiv_pderiv_swap (some l) (some m), pderiv_pderiv_swap (some j) (some m),
      pderiv_pderiv_swap (some l) (some n), pderiv_pderiv_swap (some j) (some n)]
  have h2 : ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P' j l) * (C (P m n) *
      (pderiv (some j) (pderiv (some n) Ω) * pderiv (some m) (pderiv (some l) Ω))) =
      ∑ j ∈ S, ∑ l ∈ S, ∑ m ∈ S, ∑ n ∈ S, C (P j l) * (C (P' m n) *
        (pderiv (some j) (pderiv (some n) Ω) * pderiv (some m) (pderiv (some l) Ω))) := by
    rw [sum_pair_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun m _ =>
      sum_congr rfl fun n _ => by ring
  have h3 : ∑ j ∈ S, ∑ m ∈ S, drift S P' Q' Ω j * (drift S P Q Ω m *
      pderiv (some m) (pderiv (some j) Ω)) = ∑ j ∈ S, ∑ m ∈ S, drift S P Q Ω j *
        (drift S P' Q' Ω m * pderiv (some m) (pderiv (some j) Ω)) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun m _ => by
      rw [mul_left_comm, pderiv_pderiv_swap (some j)]
  rw [linearised_quadratic hP hP' hR', linearised_quadratic hP' hP hR, h1, h2, h3]
  simp only [C_sub, sum_sub_distrib, mul_sub]
  ring

end TopologicalRecursion.Symmetry
