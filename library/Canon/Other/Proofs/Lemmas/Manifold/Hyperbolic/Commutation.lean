import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientOrientation

/-!
# Commuting isometries

Commutation of isometries of hyperbolic three-space is transitive once squares are taken and
isometries of order at most four are set aside.

## Main results

* `Canon.UpperHalfSpace3.commute_sq_of_commute`
-/

noncomputable section

open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

variable {A B C : SL(2, ℂ)}

/-- Matrices whose Poincaré extensions commute commute up to sign. -/
theorem mul_eq_or_eq_neg_of_commute (h : Commute (toIsometryEquiv A) (toIsometryEquiv B)) :
    A * B = B * A ∨ A * B = -(B * A) := by
  have hk : ∀ p : UpperHalfSpace3, ((B * A)⁻¹ * (A * B)) • p = p := fun p => by
    rw [mul_smul, inv_smul_eq_iff]
    show toIsometryEquiv (A * B) p = toIsometryEquiv (B * A) p
    rw [map_mul, map_mul, h.eq]
  rcases eq_one_or_eq_neg_one_of_forall_smul_eq hk with h1 | h1
  · exact Or.inl (inv_mul_eq_one.1 h1).symm
  · exact Or.inr (by rw [eq_mul_of_inv_mul_eq h1, mul_neg, mul_one])

/-- Matrices that commute with a common non-scalar matrix commute. -/
theorem mul_comm_of_commute_of_ne (hB : B ≠ 1) (hB' : B ≠ -1) (hAB : A * B = B * A)
    (hCB : C * B = B * C) : A * C = C * A := by
  have ha := fun i j => congrArg (fun M : SL(2, ℂ) => M i j) hAB
  have hc := fun i j => congrArg (fun M : SL(2, ℂ) => M i j) hCB
  have a00 := ha 0 0
  have a01 := ha 0 1
  have a10 := ha 1 0
  have c00 := hc 0 0
  have c01 := hc 0 1
  have c10 := hc 1 0
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    at a00 a01 a10 c00 c01 c10
  have hs : B 0 1 ≠ 0 ∨ B 1 0 ≠ 0 ∨ B 0 0 ≠ B 1 1 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2, h3⟩ := h
    have hdet := B.det_coe
    rw [Matrix.det_fin_two, h1, h2, h3, mul_zero, sub_zero] at hdet
    rcases mul_self_eq_one_iff.1 hdet with hu | hu
    · exact hB (by ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, hu])
    · exact hB' (by ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, hu])
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rcases hs with hb | hb | hb
  · refine mul_left_cancel₀ hb ?_
    fin_cases i <;> fin_cases j <;> grind
  · refine mul_left_cancel₀ hb ?_
    fin_cases i <;> fin_cases j <;> grind
  · refine mul_left_cancel₀ (sub_ne_zero.2 hb) ?_
    fin_cases i <;> fin_cases j <;> grind

/-- A matrix of trace zero squares to `-1`. -/
theorem mul_self_eq_neg_one_of_trace (h : A 0 0 + A 1 1 = 0) : A * A = -1 := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- A matrix of non-zero trace that commutes with another up to sign commutes with it. -/
theorem mul_comm_of_trace_ne_zero (hB : B 0 0 + B 1 1 ≠ 0)
    (h : A * B = B * A ∨ A * B = -(B * A)) : A * B = B * A := by
  refine h.resolve_right fun hn => hB ?_
  have h00 := congrArg (fun M : SL(2, ℂ) => M 0 0) hn
  have h01 := congrArg (fun M : SL(2, ℂ) => M 0 1) hn
  have h10 := congrArg (fun M : SL(2, ℂ) => M 1 0) hn
  have h11 := congrArg (fun M : SL(2, ℂ) => M 1 1) hn
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  grind

/-- Two isometries that commute with a third of order above four have commuting squares. -/
theorem commute_sq_of_commute {a b c : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hab : Commute a b)
    (hcb : Commute c b) (hb : b ^ 4 ≠ 1) : Commute (a ^ 2) (c ^ 2) := by
  obtain ⟨A, hA⟩ := exists_sq_eq_toIsometryEquiv a
  obtain ⟨B, hB⟩ := exists_sq_eq_toIsometryEquiv b
  obtain ⟨C, hC⟩ := exists_sq_eq_toIsometryEquiv c
  have hsq : toIsometryEquiv (B * B) ≠ 1 := by
    rw [map_mul, ← hB, ← pow_add]
    exact hb
  have hneg : toIsometryEquiv (-1 : SL(2, ℂ)) = 1 := IsometryEquiv.ext fun p => by
    show (-1 : SL(2, ℂ)) • p = p
    ext1 <;> simp [smul_def, poincareExtension, heightFactor]
  have htr : B 0 0 + B 1 1 ≠ 0 := fun h => hsq (by rw [mul_self_eq_neg_one_of_trace h, hneg])
  have h1 := mul_comm_of_trace_ne_zero htr
    (mul_eq_or_eq_neg_of_commute (hA ▸ hB ▸ hab.pow_pow 2 2))
  have h2 := mul_comm_of_trace_ne_zero htr
    (mul_eq_or_eq_neg_of_commute (hC ▸ hB ▸ hcb.pow_pow 2 2))
  have hne : B ≠ 1 := fun h => hsq (by rw [h, mul_one, map_one])
  have hne' : B ≠ -1 := fun h => hsq (by rw [map_mul, h, hneg, mul_one])
  rw [hA, hC]
  exact (show Commute A C from mul_comm_of_commute_of_ne hne hne' h1 h2).map toIsometryEquiv

end Canon.UpperHalfSpace3

end
