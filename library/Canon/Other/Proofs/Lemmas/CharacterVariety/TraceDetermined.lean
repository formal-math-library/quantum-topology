import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.AlgebraicHull
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Matrices determined by their traces against an irreducible pair

When the determinant of `X Y - Y X` is not zero, the traces of `Z`, `Z X`, `Z Y` and `Z X Y`
determine a `2 × 2` matrix `Z` by Cramer's rule. So over a field containing these traces the
entries of `Z` are rational in those of `X` and `Y`, which are algebraic over three of them once
the traces of `X`, `Y` and `X Y` are given.

## Main results

* `entry_mem_of_trace_mul_mem`: the entries of `Z` from its traces and the entries of the pair.
* `entries_mem_algebraicHull_of_traces`: the entries of the pair from three of them.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Cramer's rule: traces against a pair with invertible commutator determine a matrix over any
field containing them and the pair. -/
theorem entry_mem_of_trace_mul_mem {F : IntermediateField k K} {X Y Z : Matrix (Fin 2) (Fin 2) K}
    (hX : ∀ i j, X i j ∈ F) (hY : ∀ i j, Y i j ∈ F) (hXY : (X * Y - Y * X).det ≠ 0)
    (h1 : Z.trace ∈ F) (h2 : (Z * X).trace ∈ F) (h3 : (Z * Y).trace ∈ F)
    (h4 : (Z * (X * Y)).trace ∈ F) (i j : Fin 2) : Z i j ∈ F := by
  set P := X * Y
  have hP : ∀ i j, P i j ∈ F := fun i j => by
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hX _ _) (hY _ _)) (mul_mem (hX _ _) (hY _ _))
  set a₁ := X 0 0 - X 1 1
  set b₁ := Y 0 0 - Y 1 1
  set c₁ := P 0 0 - P 1 1
  set D := a₁ * (Y 1 0 * P 0 1 - Y 0 1 * P 1 0) - b₁ * (X 1 0 * P 0 1 - X 0 1 * P 1 0) +
    c₁ * (X 1 0 * Y 0 1 - X 0 1 * Y 1 0) with hDdef
  have hD : D ≠ 0 := fun h => hXY <| by
    rw [hDdef] at h
    simp only [Matrix.det_fin_two, Matrix.sub_apply, P, a₁, b₁, c₁, Matrix.mul_apply,
      Fin.sum_univ_two] at h ⊢
    linear_combination h
  have he : ∀ M : Matrix (Fin 2) (Fin 2) K, (∀ i j, M i j ∈ F) → (Z * M).trace ∈ F →
      Z 0 0 * (M 0 0 - M 1 1) + Z 0 1 * M 1 0 + Z 1 0 * M 0 1 ∈ F := fun M hM h => by
    have : Z 0 0 * (M 0 0 - M 1 1) + Z 0 1 * M 1 0 + Z 1 0 * M 0 1 =
        (Z * M).trace - Z.trace * M 1 1 := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    exact this ▸ sub_mem h (mul_mem h1 (hM 1 1))
  have e₁ := he X hX h2
  have e₂ := he Y hY h3
  have e₃ := he P hP h4
  have ha : a₁ ∈ F := sub_mem (hX _ _) (hX _ _)
  have hb : b₁ ∈ F := sub_mem (hY _ _) (hY _ _)
  have hc : c₁ ∈ F := sub_mem (hP _ _) (hP _ _)
  have hDF : D ∈ F :=
    add_mem (sub_mem (mul_mem ha (sub_mem (mul_mem (hY _ _) (hP _ _)) (mul_mem (hY _ _) (hP _ _))))
        (mul_mem hb (sub_mem (mul_mem (hX _ _) (hP _ _)) (mul_mem (hX _ _) (hP _ _)))))
      (mul_mem hc (sub_mem (mul_mem (hX _ _) (hY _ _)) (mul_mem (hX _ _) (hY _ _))))
  have hdiv : ∀ {z w}, D * z = w → w ∈ F → z ∈ F := fun {z w} h hw => by
    rw [eq_div_iff hD |>.2 (mul_comm z D ▸ h : z * D = w)]
    exact div_mem hw hDF
  have z00 : Z 0 0 ∈ F := hdiv
    (w := (Y 1 0 * P 0 1 - Y 0 1 * P 1 0) * (Z 0 0 * a₁ + Z 0 1 * X 1 0 + Z 1 0 * X 0 1) -
      (X 1 0 * P 0 1 - X 0 1 * P 1 0) * (Z 0 0 * b₁ + Z 0 1 * Y 1 0 + Z 1 0 * Y 0 1) +
      (X 1 0 * Y 0 1 - X 0 1 * Y 1 0) * (Z 0 0 * c₁ + Z 0 1 * P 1 0 + Z 1 0 * P 0 1))
    (by ring)
    (add_mem (sub_mem
      (mul_mem (sub_mem (mul_mem (hY _ _) (hP _ _)) (mul_mem (hY _ _) (hP _ _))) e₁)
      (mul_mem (sub_mem (mul_mem (hX _ _) (hP _ _)) (mul_mem (hX _ _) (hP _ _))) e₂))
      (mul_mem (sub_mem (mul_mem (hX _ _) (hY _ _)) (mul_mem (hX _ _) (hY _ _))) e₃))
  have z01 : Z 0 1 ∈ F := hdiv
    (w := (c₁ * Y 0 1 - b₁ * P 0 1) * (Z 0 0 * a₁ + Z 0 1 * X 1 0 + Z 1 0 * X 0 1) +
      (a₁ * P 0 1 - c₁ * X 0 1) * (Z 0 0 * b₁ + Z 0 1 * Y 1 0 + Z 1 0 * Y 0 1) +
      (b₁ * X 0 1 - a₁ * Y 0 1) * (Z 0 0 * c₁ + Z 0 1 * P 1 0 + Z 1 0 * P 0 1))
    (by ring)
    (add_mem (add_mem
      (mul_mem (sub_mem (mul_mem hc (hY _ _)) (mul_mem hb (hP _ _))) e₁)
      (mul_mem (sub_mem (mul_mem ha (hP _ _)) (mul_mem hc (hX _ _))) e₂))
      (mul_mem (sub_mem (mul_mem hb (hX _ _)) (mul_mem ha (hY _ _))) e₃))
  have z10 : Z 1 0 ∈ F := hdiv
    (w := (b₁ * P 1 0 - c₁ * Y 1 0) * (Z 0 0 * a₁ + Z 0 1 * X 1 0 + Z 1 0 * X 0 1) +
      (c₁ * X 1 0 - a₁ * P 1 0) * (Z 0 0 * b₁ + Z 0 1 * Y 1 0 + Z 1 0 * Y 0 1) +
      (a₁ * Y 1 0 - b₁ * X 1 0) * (Z 0 0 * c₁ + Z 0 1 * P 1 0 + Z 1 0 * P 0 1))
    (by ring)
    (add_mem (add_mem
      (mul_mem (sub_mem (mul_mem hb (hP _ _)) (mul_mem hc (hY _ _))) e₁)
      (mul_mem (sub_mem (mul_mem hc (hX _ _)) (mul_mem ha (hP _ _))) e₂))
      (mul_mem (sub_mem (mul_mem ha (hY _ _)) (mul_mem hb (hX _ _))) e₃))
  have z11 : Z 1 1 ∈ F := by
    rw [Matrix.trace_fin_two] at h1
    simpa using sub_mem h1 z00
  fin_cases i <;> fin_cases j <;> assumption

/-- Given the three traces of an irreducible pair, its entries are algebraic over three of them. -/
theorem entries_mem_algebraicHull_of_traces {X Y : SL(2, K)} {S : Set K}
    (hXY : ((X : Matrix (Fin 2) (Fin 2) K) * Y - Y * X).det ≠ 0)
    (hX01 : (X : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0)
    (hS : {(X : Matrix (Fin 2) (Fin 2) K) 0 0, (X : Matrix (Fin 2) (Fin 2) K) 0 1,
      (Y : Matrix (Fin 2) (Fin 2) K) 0 0} ⊆ S)
    (ha : (X : Matrix (Fin 2) (Fin 2) K).trace ∈ algebraicHull k S)
    (hb : (Y : Matrix (Fin 2) (Fin 2) K).trace ∈ algebraicHull k S)
    (hc : ((X : Matrix (Fin 2) (Fin 2) K) * Y).trace ∈ algebraicHull k S) :
    (∀ i j, (X : Matrix (Fin 2) (Fin 2) K) i j ∈ algebraicHull k S) ∧
      ∀ i j, (Y : Matrix (Fin 2) (Fin 2) K) i j ∈ algebraicHull k S := by
  set F := algebraicHull k S
  set x := (X : Matrix (Fin 2) (Fin 2) K)
  set y := (Y : Matrix (Fin 2) (Fin 2) K)
  have x00 : x 0 0 ∈ F := subset_algebraicHull S (hS (Or.inl rfl))
  have x01 : x 0 1 ∈ F := subset_algebraicHull S (hS (Or.inr (Or.inl rfl)))
  have y00 : y 0 0 ∈ F := subset_algebraicHull S (hS (Or.inr (Or.inr rfl)))
  have hdx : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := (Matrix.det_fin_two x).symm.trans X.2
  have hdy : y 0 0 * y 1 1 - y 0 1 * y 1 0 = 1 := (Matrix.det_fin_two y).symm.trans Y.2
  rw [Matrix.trace_fin_two] at ha hb hc
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hc
  have x11 : x 1 1 ∈ F := by simpa using sub_mem ha x00
  have x10 : x 1 0 ∈ F := by
    rw [show x 1 0 = (x 0 0 * x 1 1 - 1) / x 0 1 by
      rw [eq_div_iff hX01]; linear_combination -hdx]
    exact div_mem (sub_mem (mul_mem x00 x11) (one_mem _)) x01
  have y11 : y 1 1 ∈ F := by simpa using sub_mem hb y00
  set w := x 0 1 * y 1 0 + x 1 0 * y 0 1 with hw
  have hwF : w ∈ F := by
    rw [show w = (x 0 0 * y 0 0 + x 0 1 * y 1 0 + (x 1 0 * y 0 1 + x 1 1 * y 1 1)) -
      x 0 0 * y 0 0 - x 1 1 * y 1 1 by rw [hw]; ring]
    exact sub_mem (sub_mem hc (mul_mem x00 y00)) (mul_mem x11 y11)
  set m := y 0 0 * y 1 1 - 1 with hm
  have hmF : m ∈ F := sub_mem (mul_mem y00 y11) (one_mem _)
  have hy10' : y 1 0 = (w - x 1 0 * y 0 1) / x 0 1 := by
    rw [eq_div_iff hX01, hw]; ring
  have y01 : y 0 1 ∈ F := by
    rcases eq_or_ne (x 1 0) 0 with h0 | h0
    · have hne : y 1 0 ≠ 0 := fun h => hXY (by
        simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h0, h]
        ring)
      rw [show y 0 1 = m / y 1 0 by rw [eq_div_iff hne, hm]; linear_combination -hdy]
      refine div_mem hmF ?_
      rw [hy10', h0, zero_mul, sub_zero]
      exact div_mem hwF x01
    · refine mem_algebraicHull_of_isRoot
        (p := Polynomial.C (x 1 0) * Polynomial.X ^ 2 - Polynomial.C w * Polynomial.X +
          Polynomial.C (x 0 1 * m)) (fun h => h0 ?_) (fun n => ?_) ?_
      · simpa [Polynomial.coeff_C] using congrArg (Polynomial.coeff · 2) h
      · match n with
        | 0 => simpa [Polynomial.coeff_C] using mul_mem x01 hmF
        | 1 => simpa [Polynomial.coeff_C] using neg_mem hwF
        | 2 => simpa [Polynomial.coeff_C] using x10
        | n + 3 => simp
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hw, hm]
        linear_combination x 0 1 * hdy
  have y10 : y 1 0 ∈ F := hy10' ▸ div_mem (sub_mem hwF (mul_mem x10 y01)) x01
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> assumption

end Canon.CharacterVariety

end
