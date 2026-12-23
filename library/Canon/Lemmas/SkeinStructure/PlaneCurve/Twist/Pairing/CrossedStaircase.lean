/-
The series of a crossed staircase, by recursion on its length.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.Twist
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.LinearPower
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Product
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Crossed staircases

A crossed staircase with a first branch of depth `c + 1` is the `c`-th twist of the line `y = 1`
beside a crossed staircase, and these two have no common point at `x = 0`.

## Main statements

* `SkeinStructure.PlaneCurve.symSeries_crossedStaircase_nil`.
* `SkeinStructure.PlaneCurve.symSeries_crossedStaircase_cons`.
-/

open Polynomial
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The first branch of a crossed staircase is a factor. -/
theorem crossedStaircase_cons (N : ℕ) (Ns : List ℕ) :
    crossedStaircase (N :: Ns) =
      (Polynomial.X - Polynomial.C (PowerSeries.X ^ (N - 1))) * crossedStaircase Ns := by
  simp [crossedStaircase]

/-- A crossed staircase is monic. -/
theorem monic_crossedStaircase (Ns : List ℕ) : (crossedStaircase Ns).Monic := by
  induction Ns with
  | nil => simp [crossedStaircase]
  | cons N Ns ih =>
    rw [crossedStaircase_cons]
    exact (monic_X_sub_C _).mul ih

/-- The twist of a crossed staircase is one step deeper. -/
theorem twistPoly_crossedStaircase {Ns : List ℕ} (h : ∀ M ∈ Ns, 1 ≤ M) :
    twistPoly (crossedStaircase Ns) = crossedStaircase (Ns.map (· + 1)) := by
  induction Ns with
  | nil => simp [twistPoly, crossedStaircase]
  | cons N Ns ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, crossedStaircase_cons, crossedStaircase_cons, ← ih h.2, twistPoly,
      mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, twistPoly, ← pow_succ]
    rw [show N - 1 + 1 = N + 1 - 1 by omega]

/-- The crossed staircase with no branch has the series `1`. -/
theorem symSeries_crossedStaircase_nil : symSeries (crossedStaircase []) = PowerSeries.C 1 := by
  simpa [crossedStaircase, complete] using symSeries_linear_pow 0 0

/-- At `x = 0` a crossed staircase with deep branches is a power of `y`. -/
theorem map_constantCoeff_crossedStaircase {Ns : List ℕ} (h : ∀ M ∈ Ns, 1 < M) :
    (crossedStaircase Ns).map PowerSeries.constantCoeff = Polynomial.X ^ Ns.length := by
  induction Ns with
  | nil => simp [crossedStaircase]
  | cons N Ns ih =>
    rw [List.forall_mem_cons] at h
    simp [crossedStaircase_cons, ih h.2, show N - 1 ≠ 0 by omega, pow_succ']

/-- The series of a crossed staircase is made from that of the later branches by `h₁` and the
twist. -/
theorem symSeries_crossedStaircase_cons (c : ℕ) (Ns : List ℕ) (h : ∀ M ∈ Ns, 1 < M) :
    symSeries (crossedStaircase ((c + 1) :: Ns.map (· + c))) = twistSeries^[c]
      (PowerSeries.C (complete ℤ 1) * symSeries (crossedStaircase Ns)) := by
  induction c with
  | zero =>
    have hC : IsCoprime ((Polynomial.X - Polynomial.C (PowerSeries.C (1 : ℂ))).map
        PowerSeries.constantCoeff) ((crossedStaircase Ns).map PowerSeries.constantCoeff) := by
      rw [map_constantCoeff_crossedStaircase h]
      refine IsCoprime.pow_right ?_
      simpa using isCoprime_X_sub_C_of_isUnit_sub (a := (1 : ℂ)) (b := 0) (by simp)
    have h1 := symSeries_linear_pow 1 1
    rw [pow_one, Nat.cast_one] at h1
    rw [Function.iterate_zero_apply, ← h1,
      ← symSeries_mul _ _ (monic_X_sub_C _) (monic_crossedStaircase Ns) hC]
    simp [crossedStaircase_cons]
  | succ c ih =>
    have hone : ∀ M ∈ (c + 1) :: Ns.map (· + c), 1 ≤ M := by
      simp only [List.forall_mem_cons, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact ⟨by omega, fun M hM => by have := h M hM; omega⟩
    rw [Function.iterate_succ_apply', ← ih, ← twistSeries_symSeries _ (monic_crossedStaircase _),
      twistPoly_crossedStaircase hone, List.map_cons, List.map_map]
    simp [Function.comp_def, Nat.add_assoc]

end SkeinStructure.PlaneCurve

end
