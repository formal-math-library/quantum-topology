/-
Vectors of the plane moved by elements of `PSL(2, ℂ)`.
-/
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Vectors moved by elements of `PSL(2, ℂ)`

The chosen lift of an element of `PSL(2, ℂ)` is multiplicative up to sign and keeps the
determinant of two vectors, so squared determinants of moved vectors do not depend on lifts.

## Main results

* `QuantumHyperbolic.moveVec_mul`, `QuantumHyperbolic.moveVec_one`: multiplicative up to sign.
* `QuantumHyperbolic.det2_moveVec`: the determinant is kept.
-/

noncomputable section

open Matrix

namespace QuantumHyperbolic

/-- Two matrices of determinant one with the same class differ by a sign. -/
theorem exists_sq_eq_one_coe_eq_smul {A B : SpecialLinearGroup (Fin 2) ℂ}
    (h : (QuotientGroup.mk A : PSL2) = QuotientGroup.mk B) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ (B : Matrix (Fin 2) (Fin 2) ℂ) = ε • (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨r, hr, hr'⟩ := SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  refine ⟨r, by simpa using hr, ?_⟩
  have e : B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
  conv_lhs => rw [e, SpecialLinearGroup.coe_mul, ← hr', scalar_apply, ← smul_one_eq_diagonal,
    mul_smul_comm, mul_one]

/-- The lift of a product moves a vector as the product of the lifts, up to sign. -/
theorem moveVec_mul (g h : PSL2) (q : Fin 2 → ℂ) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ moveVec (g * h) q = ε • moveVec g (moveVec h q) := by
  obtain ⟨ε, hε, e⟩ := exists_sq_eq_one_coe_eq_smul (A := Quotient.out g * Quotient.out h)
    (B := Quotient.out (g * h)) (by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq',
        QuotientGroup.out_eq'])
  refine ⟨ε, hε, ?_⟩
  simp only [moveVec, e, SpecialLinearGroup.coe_mul, smul_mulVec, mulVec_mulVec]

/-- The lift of the neutral element moves a vector by a sign. -/
theorem moveVec_one (q : Fin 2 → ℂ) : ∃ ε : ℂ, ε ^ 2 = 1 ∧ moveVec 1 q = ε • q := by
  obtain ⟨ε, hε, e⟩ := exists_sq_eq_one_coe_eq_smul (A := 1) (B := Quotient.out (1 : PSL2))
    (by rw [QuotientGroup.out_eq', QuotientGroup.mk_one])
  exact ⟨ε, hε, by simp [moveVec, e, smul_mulVec]⟩

/-- A matrix of determinant one keeps the determinant. -/
theorem det2_mulVec (M : SpecialLinearGroup (Fin 2) ℂ) (v w : Fin 2 → ℂ) :
    det2 ((M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) ((M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) =
      det2 v w := by
  have h := M.2
  rw [det_fin_two] at h
  simp only [det2, mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

/-- A moved determinant is kept. -/
theorem det2_moveVec (g : PSL2) (v w : Fin 2 → ℂ) :
    det2 (moveVec g v) (moveVec g w) = det2 v w :=
  det2_mulVec _ v w

/-- The determinant is bilinear in scalars. -/
theorem det2_smul_smul (c d : ℂ) (v w : Fin 2 → ℂ) : det2 (c • v) (d • w) = c * d * det2 v w := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

/-- The determinant changes its sign with the order of the vectors. -/
theorem det2_comm (v w : Fin 2 → ℂ) : det2 w v = -det2 v w := by
  simp only [det2]
  ring

/-- The three products of determinants of four vectors. -/
theorem det2_plucker (a b c d : Fin 2 → ℂ) :
    det2 a b * det2 c d + det2 b c * det2 a d = det2 a c * det2 b d := by
  simp only [det2]
  ring

/-- The squared determinant does not see whether a product is moved in one step or in two. -/
theorem sq_det2_moveVec_mul (g h : PSL2) (v q : Fin 2 → ℂ) :
    det2 v (moveVec (g * h) q) ^ 2 = det2 v (moveVec g (moveVec h q)) ^ 2 := by
  obtain ⟨ε, hε, e⟩ := moveVec_mul g h q
  rw [e, ← one_smul ℂ v, det2_smul_smul, one_smul, one_mul, mul_pow, hε, one_mul]

/-- The squared determinant of a vector with a moved one, seen from the other end. -/
theorem sq_det2_moveVec_inv (g : PSL2) (u w : Fin 2 → ℂ) :
    det2 w (moveVec g⁻¹ u) ^ 2 = det2 u (moveVec g w) ^ 2 := by
  obtain ⟨ε, hε, e⟩ := moveVec_mul g g⁻¹ u
  obtain ⟨η, hη, e'⟩ := moveVec_one u
  rw [mul_inv_cancel, e'] at e
  rw [← det2_moveVec g w (moveVec g⁻¹ u), ← neg_sq, ← det2_comm]
  have h := congrArg (fun x => det2 x ((1 : ℂ) • moveVec g w) ^ 2) e
  simp only [det2_smul_smul, mul_one, mul_pow, hε, hη, one_mul] at h
  exact h.symm

end QuantumHyperbolic

end
