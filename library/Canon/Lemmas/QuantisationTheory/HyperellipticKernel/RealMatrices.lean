/-
Four elements of SL(2, ℝ) whose product equals the product in the reversed order.
-/
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.SpecialUnitaryTriples
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FieldSimp

/-!
# Real matrices inverting four elements of `SL(2, ℝ)`

The trace-free parts of real unimodular matrices behave as the axis vectors of rotations do.  When
`A B C D = D C B A` a trace-free matrix other than zero is perpendicular to all four, and turns
each into its inverse.  It is invertible unless the four have a common eigenvector, and elements
with a common eigenvector generate a metabelian group.

## Main results

* `QuantisationTheory.HyperellipticKernel.exists_mul_eq_inv_mul`
* `QuantisationTheory.HyperellipticKernel.commutator_commutator_eq_one`
-/

open Matrix
open scoped MatrixGroups commutatorElement

noncomputable section

namespace QuantisationTheory.HyperellipticKernel

/-- Three coordinates of the trace-free part of a real unimodular matrix. -/
def traceFreePart (X : SL(2, ℝ)) : Fin 3 → ℝ := ![X.1 0 0 - X.1 1 1, X.1 0 1, X.1 1 0]

/-- The inverse has the opposite trace-free part. -/
theorem traceFreePart_inv (X : SL(2, ℝ)) : traceFreePart X⁻¹ = -traceFreePart X := by
  ext i
  fin_cases i <;> simp [traceFreePart, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]

/-- A pair of conjugate reversed triples has trace-free parts in one plane. -/
theorem tripleProduct_traceFreePart (A B C D : SL(2, ℝ)) (h : A * B * C * D = D * (C * B * A)) :
    traceFreePart A ⬝ᵥ crossProduct (traceFreePart B) (traceFreePart C) = 0 := by
  have e : A * B * C = D * (C * B * A) * D⁻¹ := by rw [← h, mul_inv_cancel_right]
  have ht : (A * B * C).1.trace = (C * B * A).1.trace := by
    rw [e, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, trace_mul_cycle,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mul]
  have hr : (A * B * C).1.trace - (C * B * A).1.trace =
      traceFreePart A ⬝ᵥ crossProduct (traceFreePart B) (traceFreePart C) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, trace_fin_two, mul_apply, Fin.sum_univ_two]
    simp [traceFreePart, cross_apply]
    ring
  rw [← hr, ht, sub_self]

/-- The elements of `SL(2, ℝ)` with the eigenvector `u`. -/
def lineStabilizer (u : Fin 2 → ℝ) : Subgroup SL(2, ℝ) where
  carrier := {X | ∃ a : ℝ, X.1 *ᵥ u = a • u}
  one_mem' := ⟨1, by rw [Matrix.SpecialLinearGroup.coe_one, one_mulVec, one_smul]⟩
  mul_mem' := by
    rintro X Y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b * a, by
      rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hb, mulVec_smul, ha, smul_smul]⟩
  inv_mem' := by
    rintro X ⟨a, ha⟩
    have e : (X⁻¹).1 = X.1.trace • 1 - X.1 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [trace_fin_two]
    exact ⟨X.1.trace - a, by rw [e, sub_mulVec, smul_mulVec, one_mulVec, ha, sub_smul]⟩

/-- **A matrix inverting four elements.**  If `A B C D = D C B A` in `SL(2, ℝ)`, either one
invertible matrix turns all four into their inverses, or the four have a common eigenvector. -/
theorem exists_mul_eq_inv_mul {A B C D : SL(2, ℝ)} (h : A * B * C * D = D * C * B * A) :
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 ∧
      ∀ X ∈ ({A, B, C, D} : Set SL(2, ℝ)), M * X.1 = (X⁻¹).1 * M) ∨
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ {A, B, C, D} ⊆ (lineStabilizer u : Set SL(2, ℝ)) := by
  obtain ⟨v, hv, hperp⟩ := exists_perpendicular_of_palindrome traceFreePart traceFreePart_inv
    tripleProduct_traceFreePart h
  have hdot : ∀ X ∈ ({A, B, C, D} : Set SL(2, ℝ)),
      v 0 * (X.1 0 0 - X.1 1 1) + v 1 * X.1 0 1 + v 2 * X.1 1 0 = 0 := fun X hX =>
    (vec3_dotProduct _ _).symm.trans (hperp X hX)
  by_cases hdet : v 0 * v 0 + v 1 * v 2 = 0
  · refine Or.inr ?_
    by_cases h1 : v 1 = 0
    · have h0 : v 0 = 0 := by simpa [h1] using hdet
      have h2 : v 2 ≠ 0 := fun h2 => hv (by ext i; fin_cases i <;> assumption)
      refine ⟨![1, 0], fun e => one_ne_zero (congrFun e 0), fun X hX => ⟨X.1 0 0, ?_⟩⟩
      have := hdot X hX
      rw [h0, h1] at this
      have hc : X.1 1 0 = 0 := by simpa [h2] using this
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, hc]
    · refine ⟨![v 0, v 1], fun e => h1 (congrFun e 1), fun X hX =>
        ⟨(X.1 1 0 * v 0 + X.1 1 1 * v 1) / v 1, ?_⟩⟩
      ext i
      fin_cases i <;> simp [mulVec, dotProduct] <;> field_simp
      linear_combination v 1 * hdot X hX - X.1 1 0 * hdet
  · refine Or.inl ⟨!![v 0, v 2; v 1, -v 0], fun e => hdet ?_, fun X hX => ?_⟩
    · rw [det_fin_two_of] at e
      linear_combination -e
    · rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
      have := hdot X hX
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> linarith

/-- Elements of `SL(2, ℝ)` that fix one vector other than zero commute. -/
theorem commute_of_mulVec_eq {u : Fin 2 → ℝ} (hu : u ≠ 0) {P Q : SL(2, ℝ)}
    (hP : P.1 *ᵥ u = u) (hQ : Q.1 *ᵥ u = u) : Commute P Q := by
  have hr : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := fun e => hu (by
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  have key : ∀ R : SL(2, ℝ), R.1 *ᵥ u = u → ∃ t : ℝ,
      R.1 = 1 + t • !![-(u 0 * u 1), u 0 ^ 2; -u 1 ^ 2, u 0 * u 1] := fun R hR => by
    have h0 : R.1 0 0 * u 0 + R.1 0 1 * u 1 = u 0 := by
      simpa [mulVec, dotProduct] using congrFun hR 0
    have h1 : R.1 1 0 * u 0 + R.1 1 1 * u 1 = u 1 := by
      simpa [mulVec, dotProduct] using congrFun hR 1
    have hd := R.2
    rw [det_fin_two] at hd
    have ht : R.1 1 1 = 2 - R.1 0 0 := mul_left_cancel₀ hr <| by
      linear_combination (u 1 * R.1 1 0 - u 0 * (R.1 1 1 - 1)) * h0 +
        (u 0 * R.1 0 1 - u 1 * (R.1 0 0 - 1)) * h1 + (u 0 ^ 2 + u 1 ^ 2) * hd
    rw [ht] at h1
    refine ⟨(R.1 0 1 - R.1 1 0) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ht] <;> field_simp
    · linear_combination u 0 * h0 - u 1 * h1
    · linear_combination u 1 * h0 + u 0 * h1
    · linear_combination u 1 * h0 + u 0 * h1
    · linear_combination u 1 * h1 - u 0 * h0
  obtain ⟨t, ht⟩ := key P hP
  obtain ⟨t', ht'⟩ := key Q hQ
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ht, ht']
  exact ((Commute.one_left _).add_left ((Commute.one_right _).add_right
    (((Commute.refl _).smul_right _).smul_left _))).eq

/-- Elements of `SL(2, ℝ)` with a common eigenvector generate a metabelian group. -/
theorem commutator_commutator_eq_one {u : Fin 2 → ℝ} (hu : u ≠ 0) {X Y Z W : SL(2, ℝ)}
    (hX : X ∈ lineStabilizer u) (hY : Y ∈ lineStabilizer u) (hZ : Z ∈ lineStabilizer u)
    (hW : W ∈ lineStabilizer u) : ⁅⁅X, Y⁆, ⁅Z, W⁆⁆ = 1 := by
  have key : ∀ {R T : SL(2, ℝ)}, R ∈ lineStabilizer u → T ∈ lineStabilizer u →
      (⁅R, T⁆).1 *ᵥ u = u := by
    rintro R T ⟨a, ha⟩ ⟨b, hb⟩
    have h : (T * R).1 *ᵥ u = (a * b) • u := by
      rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ha, mulVec_smul, hb, smul_smul]
    have h0 : a * b ≠ 0 := fun h0 => hu <| by
      rw [← one_mulVec u, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel (T * R),
        Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h, h0, zero_smul, mulVec_zero]
    refine smul_right_injective _ h0 ?_
    change (a * b) • _ = (a * b) • u
    rw [← mulVec_smul, ← h, mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      show ⁅R, T⁆ * (T * R) = R * T by rw [commutatorElement_def]; group,
      Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hb, mulVec_smul, ha, smul_smul, h,
      mul_comm]
  exact commutatorElement_eq_one_iff_commute.2 (commute_of_mulVec_eq hu (key hX hY) (key hZ hW))

end QuantisationTheory.HyperellipticKernel

end
