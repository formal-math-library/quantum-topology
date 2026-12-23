import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open Polynomial

namespace TrianglePair

/-- `p` lies on the circle of radius `5` about `A`. -/
def OnCirc (A p : ℝ × ℝ) : Prop := (p.1 - A.1) ^ 2 + (p.2 - A.2) ^ 2 = 25

/-- Two circles of radius `5` whose centres are neither equal nor `10` apart cross transversally:
the radii to a common point are not parallel. -/
lemma onCirc_cross_ne {A B p : ℝ × ℝ} (hA : OnCirc A p) (hB : OnCirc B p)
    (h0 : (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 ≠ 0)
    (h100 : (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 ≠ 100) :
    (p.1 - A.1) * (p.2 - B.2) - (p.2 - A.2) * (p.1 - B.1) ≠ 0 := by
  intro h
  unfold OnCirc at hA hB
  have key : ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2) * ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 - 100) =
      0 := by
    linear_combination (-4 * ((p.1 - A.1) * (p.2 - B.2) - (p.2 - A.2) * (p.1 - B.1))) * h +
      (4 * ((p.1 - B.1) ^ 2 + (p.2 - B.2) ^ 2) +
        ((p.1 - A.1) ^ 2 + (p.2 - A.2) ^ 2 + (p.1 - B.1) ^ 2 + (p.2 - B.2) ^ 2 - 50 -
          4 * ((p.1 - A.1) * (p.1 - B.1) + (p.2 - A.2) * (p.2 - B.2)))) * hA +
      (100 + ((p.1 - A.1) ^ 2 + (p.2 - A.2) ^ 2 + (p.1 - B.1) ^ 2 + (p.2 - B.2) ^ 2 - 50 -
          4 * ((p.1 - A.1) * (p.1 - B.1) + (p.2 - A.2) * (p.2 - B.2)))) * hB
  rcases mul_eq_zero.1 key with h1 | h1
  · exact h0 h1
  · exact h100 (by linarith)

/-- Two circles of radius `5` whose centres have different abscissae meet in finitely many
points: on the common chord the abscissa is affine in the ordinate, which solves a quadratic. -/
lemma finite_onCirc_inter {A B : ℝ × ℝ} (hAB : A.1 ≠ B.1) :
    {p : ℝ × ℝ | OnCirc A p ∧ OnCirc B p}.Finite := by
  have hd : B.1 - A.1 ≠ 0 := sub_ne_zero.2 hAB.symm
  obtain ⟨α, hα⟩ : ∃ α : ℝ, 2 * (B.1 - A.1) * α =
      (B.1 ^ 2 + B.2 ^ 2) - (A.1 ^ 2 + A.2 ^ 2) :=
    ⟨((B.1 ^ 2 + B.2 ^ 2) - (A.1 ^ 2 + A.2 ^ 2)) / (2 * (B.1 - A.1)), by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, (B.1 - A.1) * β = -(B.2 - A.2) :=
    ⟨-(B.2 - A.2) / (B.1 - A.1), by field_simp⟩
  let P : ℝ[X] := C (β ^ 2 + 1) * X ^ 2 + C (2 * (β * (α - A.1) - A.2)) * X +
    C ((α - A.1) ^ 2 + A.2 ^ 2 - 25)
  have hP : P ≠ 0 := by
    intro h
    have h2 := congrArg (fun q : ℝ[X] => q.coeff 2) h
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero,
      if_true, mul_one, OfNat.ofNat_ne_zero, if_false,
      add_zero] at h2
    rw [coeff_X_of_ne_one (by norm_num), mul_zero, add_zero] at h2
    nlinarith [sq_nonneg β]
  refine ((finite_setOfPred_isRoot hP).image fun y => (α + β * y, y)).subset ?_
  rintro p ⟨hA, hB⟩
  unfold OnCirc at hA hB
  have hl : 2 * (B.1 - A.1) * p.1 =
      (B.1 ^ 2 + B.2 ^ 2) - (A.1 ^ 2 + A.2 ^ 2) - 2 * (B.2 - A.2) * p.2 := by
    linear_combination hA - hB
  have hx : p.1 = α + β * p.2 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hd)
    linear_combination hl - hα - 2 * p.2 * hβ
  refine ⟨p.2, ?_, ?_⟩
  · change P.IsRoot p.2
    rw [IsRoot.def]
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [hx] at hA
    linear_combination hA
  · exact Prod.ext hx.symm rfl

end TrianglePair
