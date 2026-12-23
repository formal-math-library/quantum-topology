import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientOrientation

/-!
# Conjugation of special linear matrices by isometries

Every isometry `γ` of hyperbolic space conjugates Poincaré extensions to Poincaré extensions. The
induced automorphism of `SL(2, ℂ)` is real-linear on entries; it is the derivative of `γ` on the
Lie algebra of the isometry group, kept on the double cover.

## Main results

* `Canon.UpperHalfSpace3.twist`
* `Canon.UpperHalfSpace3.twist_mul`
-/

noncomputable section

open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

/-- An isometry is a Poincaré extension, after the conjugation when `ε` holds. -/
theorem exists_matrix_smul (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ∃ (A : SL(2, ℂ)) (ε : Bool), ∀ p, γ p = A • cond ε (conjugation p) p := by
  obtain ⟨A, hA | hA⟩ := exists_eq_smul_or_eq_smul_conjugation γ.isometry
  exacts [⟨A, false, hA⟩, ⟨A, true, hA⟩]

/-- The automorphism of `SL(2, ℂ)` that conjugation by the isometry `γ` induces. -/
def twist (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) : SL(2, ℂ) →* SL(2, ℂ) :=
  (MulAut.conj (exists_matrix_smul γ).choose).toMonoidHom.comp
    (cond (exists_matrix_smul γ).choose_spec.choose
      (Matrix.SpecialLinearGroup.map (starRingEnd ℂ)) (MonoidHom.id _))

/-- The twist is conjugation by the isometry, on Poincaré extensions. -/
theorem twist_smul (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (C : SL(2, ℂ)) (p : UpperHalfSpace3) :
    twist γ C • γ p = γ (C • p) := by
  have h := (exists_matrix_smul γ).choose_spec.choose_spec
  rw [h, h, twist]
  cases (exists_matrix_smul γ).choose_spec.choose <;>
    simp [mul_smul, conjugation_smul, MulAut.conj_apply]

/-- A special linear matrix of trace other than `-2` is a square. -/
theorem exists_sq_eq_of_trace_ne {C : SL(2, ℂ)} (h : C 0 0 + C 1 1 ≠ -2) :
    ∃ D : SL(2, ℂ), D * D = C := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (C 0 0 + C 1 1 + 2) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h (by linear_combination -hs)
  have hC : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans C.2
  let D : SL(2, ℂ) := ⟨!![(C 0 0 + 1) / s, C 0 1 / s; C 1 0 / s, (C 1 1 + 1) / s], by
    rw [Matrix.det_fin_two_of]
    field_simp
    linear_combination hC - hs⟩
  refine ⟨D, Subtype.ext ?_⟩
  show !![(C 0 0 + 1) / s, C 0 1 / s; C 1 0 / s, (C 1 1 + 1) / s] *
    !![(C 0 0 + 1) / s, C 0 1 / s; C 1 0 / s, (C 1 1 + 1) / s] = C.1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · linear_combination -(C 0 0) * hs - hC
  · linear_combination -(C 0 1) * hs
  · linear_combination -(C 1 0) * hs
  · linear_combination -(C 1 1) * hs - hC

/-- An endomorphism of `SL(2, ℂ)` is determined by the Poincaré extensions of its values. -/
theorem hom_ext_smul {φ ψ : SL(2, ℂ) →* SL(2, ℂ)}
    (h : ∀ C, ∀ p : UpperHalfSpace3, φ C • p = ψ C • p) : φ = ψ := by
  have hsign : ∀ C, φ C = ψ C ∨ φ C = -ψ C := fun C => by
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq (a := (ψ C)⁻¹ * φ C) (fun p => by
      rw [mul_smul, h, inv_smul_smul]) with h1 | h1
    · exact .inl (by rw [← mul_one (ψ C), ← h1, mul_inv_cancel_left])
    · exact .inr (by rw [← mul_inv_cancel_left (ψ C) (φ C), h1, mul_neg, mul_one])
  have hsq : ∀ D, φ (D * D) = ψ (D * D) := fun D => by
    rcases hsign D with h' | h' <;> simp [map_mul, h']
  ext C : 1
  by_cases hC : C 0 0 + C 1 1 = -2
  · have hJ : inversionMatrix * inversionMatrix = -1 := by
      refine Subtype.ext ?_
      show !![(0 : ℂ), -1; 1, 0] * !![0, -1; 1, 0] = -(1 : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    obtain ⟨D, hD⟩ := exists_sq_eq_of_trace_ne (C := -C) (by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      intro h'
      exact absurd (show (2 : ℂ) = -2 by linear_combination hC + h') (by norm_num))
    have hCD : C = inversionMatrix * inversionMatrix * (D * D) := by
      rw [hD, hJ, neg_one_mul, neg_neg]
    rw [hCD, map_mul φ (_ * _) (_ * _), map_mul ψ (_ * _) (_ * _), hsq, hsq]
  · obtain ⟨D, rfl⟩ := exists_sq_eq_of_trace_ne hC
    exact hsq D

/-- Twists compose. -/
theorem twist_mul (γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    twist (γ * δ) = (twist γ).comp (twist δ) := by
  refine hom_ext_smul fun C p => ?_
  obtain ⟨q, rfl⟩ := (γ * δ).surjective p
  rw [twist_smul]
  show γ (δ (C • q)) = twist γ (twist δ C) • γ (δ q)
  rw [twist_smul, twist_smul]

/-- The twist of a Poincaré extension is conjugation. -/
theorem twist_toIsometryEquiv (A : SL(2, ℂ)) :
    twist (toIsometryEquiv A) = (MulAut.conj A).toMonoidHom := by
  refine hom_ext_smul fun C p => ?_
  obtain ⟨q, rfl⟩ := (toIsometryEquiv A).surjective p
  rw [twist_smul]
  simp [toIsometryEquiv_apply, MulAut.conj_apply, mul_smul]

/-- The twist of the identity is the identity. -/
theorem twist_one : twist 1 = MonoidHom.id _ :=
  hom_ext_smul fun C p => twist_smul 1 C p

end Canon.UpperHalfSpace3

end
