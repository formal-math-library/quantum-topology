import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.PointDerivation

/-!
# Matrices that span all matrices

Two matrices of determinant one whose commutator has trace other than two generate all matrices:
with the identity and their product they are a basis.

## Main results

* `span_pair_eq_top`, `span_subgroup_eq_top`: the span.
-/

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Tangent

universe u

variable {π : Type u} [Group π] {σ : π →* SL(2, ℂ)}

/-- Two matrices with a commutator of trace other than two span all matrices with one and their
product. -/
theorem span_pair_eq_top {A B : SL(2, ℂ)} (h : (⁅A, B⁆ : SL(2, ℂ)).1.trace ≠ 2) :
    Submodule.span ℂ (Set.range ![(1 : M₂), A.1, B.1, A.1 * B.1]) = ⊤ := by
  have hA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := (Matrix.det_fin_two _).symm.trans A.2
  have hB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := (Matrix.det_fin_two _).symm.trans B.2
  have hd : (A.1 * B.1 - B.1 * A.1).det ≠ 0 := fun h0 => h <| by
    rw [commutatorElement_def]
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h0 ⊢
    linear_combination -h0 + 2 * (B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0) * hA + 2 * hB
  let w : Fin 4 → M₂ := ![(1 : M₂), A.1, B.1, A.1 * B.1]
  have hu : IsUnit (A.1 * B.1 - B.1 * A.1) := (isUnit_iff_isUnit_det _).2 hd.isUnit
  have hscal : ∀ r s : ℂ, r • (1 : M₂) + s • A.1 = 0 → r = 0 ∧ s = 0 := fun r s hrs => by
    have hs : s = 0 := by
      have : s • (A.1 * B.1 - B.1 * A.1) = 0 := by
        have e1 : (r • (1 : M₂) + s • A.1) * B.1 - B.1 * (r • (1 : M₂) + s • A.1) = 0 := by
          rw [hrs, zero_mul, mul_zero, sub_zero]
        simpa [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub] using e1
      exact (smul_eq_zero.1 this).resolve_right hu.ne_zero
    rw [hs, zero_smul, add_zero] at hrs
    exact ⟨(smul_eq_zero.1 hrs).resolve_right one_ne_zero, hs⟩
  have hli : LinearIndependent ℂ w := Fintype.linearIndependent_iff.2 fun c hc => by
    simp only [w, Fin.sum_univ_four, Matrix.cons_val] at hc
    have e : (c 2 • (1 : M₂) + c 3 • A.1) * (A.1 * B.1 - B.1 * A.1) = 0 := by
      have := congrArg (fun X => A.1 * X - X * A.1) hc
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_zero,
        zero_mul, sub_zero] at this
      rw [← this]
      simp only [add_mul, mul_sub, smul_mul_assoc, one_mul, ← mul_assoc]
      abel
    obtain ⟨h2, h3⟩ := hscal _ _ ((hu.mul_left_eq_zero).1 e)
    simp only [h2, h3, zero_smul, add_zero] at hc
    obtain ⟨h0, h1⟩ := hscal _ _ hc
    exact Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_succ.2 ⟨h1, Fin.forall_fin_two.2 ⟨h2, h3⟩⟩⟩
  exact hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix])

/-- A subgroup with such a pair spans all matrices. -/
theorem span_subgroup_eq_top {H : Subgroup π} {x y : π} (hx : x ∈ H) (hy : y ∈ H)
    (h : (⁅σ x, σ y⁆ : SL(2, ℂ)).1.trace ≠ 2) :
    Submodule.span ℂ (Set.range fun z : H => (σ z : M₂)) = ⊤ := by
  refine eq_top_iff.2 ((span_pair_eq_top h).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> refine Submodule.subset_span ?_
  exacts [⟨1, by simp⟩, ⟨⟨x, hx⟩, rfl⟩, ⟨⟨y, hy⟩, rfl⟩, ⟨⟨x, hx⟩ * ⟨y, hy⟩, by simp⟩]

end Canon.CharacterVariety.Tangent
