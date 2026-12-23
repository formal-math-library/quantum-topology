/-
S-equivalent matrices have Witt equivalent forms.
-/
import Canon.Lemmas.AlgebraicConcordance.Metabolic
import Canon.Lemmas.SEquivalence.Closed
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# S-equivalent Seifert matrices are algebraically concordant

The two enlargements that generate S-equivalence, and congruences, keep the class of the rational
form up to metabolic forms, as long as the skew part is nondegenerate, a property which they keep.

## Main results

* `MixedLemmas.Levine.isSEquivClosed_witt`
-/

open Matrix Module AlgConc

namespace MixedLemmas.Levine

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The rational form `(x, y) ↦ xᵀ A y` of an integer matrix. -/
def rationalForm (A : Matrix ι ι ℤ) : LinearMap.BilinForm ℚ (ι → ℚ) :=
  Matrix.toBilin'Aux (A.map (Int.castRingHom ℚ))

/-- The values of the form. -/
theorem rationalForm_apply (A : Matrix ι ι ℤ) (x y : ι → ℚ) :
    rationalForm A x y = x ⬝ᵥ A.map (Int.castRingHom ℚ) *ᵥ y := by
  classical
  exact Matrix.toBilin'_apply' _ x y

/-- Isometric forms with nondegenerate skew part are Witt equivalent. -/
theorem isSkewUnimodular_and_witt_of_equiv {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (e : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ)) (h : ∀ x y, rationalForm B (e x) (e y) = rationalForm A x y) :
    (IsSkewUnimodular (rationalForm A) ↔ IsSkewUnimodular (rationalForm B)) ∧
      Witt (rationalForm A) (rationalForm B) := by
  refine ⟨⟨fun hA x hx => ?_, fun hB x hx => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [hA x fun y => by rw [← h, ← h, hx], map_zero]
  · refine e.map_eq_zero_iff.1 (hB _ fun y => ?_)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [h, h, hx]
  · exact (Witt.refl (rationalForm A)).of_equiv ((LinearEquiv.refl ℚ _).prodCongr e)
      fun x y => by simp [h]

/-- The form of the transposed matrix. -/
theorem rationalForm_transpose (A : Matrix ι ι ℤ) (x y : ι → ℚ) :
    rationalForm A.transpose x y = rationalForm A y x := by
  rw [rationalForm_apply, rationalForm_apply, transpose_map, mulVec_transpose, dotProduct_comm,
    dotProduct_mulVec]

/-- Transposition keeps the skew part up to sign. -/
theorem isSkewUnimodular_transpose (A : Matrix ι ι ℤ) :
    IsSkewUnimodular (rationalForm A.transpose) ↔ IsSkewUnimodular (rationalForm A) := by
  simp only [IsSkewUnimodular, rationalForm_transpose, eq_comm]

/-- A metaboliser is one of the transposed forms. -/
theorem witt_transpose {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (h : Witt (rationalForm A.transpose) (rationalForm B)) :
    Witt (rationalForm A) (rationalForm B.transpose) := by
  obtain ⟨L, hL, hd⟩ := h
  refine ⟨L, fun x hx y hy => ?_, hd⟩
  simpa [rationalForm_transpose] using hL y hy x hx

/-- The form of an enlargement by a column. -/
theorem rationalForm_enlargeCol (A : Matrix ι ι ℤ) (ξ : ι → ℤ) (x y : ι ⊕ Fin 2 → ℚ) :
    rationalForm (enlargeCol A ξ) x y =
      rationalForm A (x ∘ Sum.inl) (y ∘ Sum.inl) +
        (∑ i, x (Sum.inl i) * ξ i) * y (Sum.inr 0) + x (Sum.inr 0) * y (Sum.inr 1) := by
  simp only [rationalForm_apply, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    enlargeCol, map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Function.comp_apply]
  simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- An enlargement by a column keeps the class of the form. -/
theorem isSkewUnimodular_and_witt_enlargeCol (A : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    (IsSkewUnimodular (rationalForm A) ↔ IsSkewUnimodular (rationalForm (enlargeCol A ξ))) ∧
      Witt (rationalForm A) (rationalForm (enlargeCol A ξ)) := by
  classical
  refine ⟨⟨fun hA x hx => ?_, fun hB x hx => ?_⟩, ?_⟩
  · have h0 : x (Sum.inr 0) = 0 := by
      simpa [rationalForm_enlargeCol] using hx (Sum.elim 0 ![0, 1])
    have hl : x ∘ Sum.inl = 0 := hA _ fun y => by
      simpa [rationalForm_enlargeCol, h0] using hx (Sum.elim y 0)
    have h1 : x (Sum.inr 1) = 0 := by
      have h := hx (Sum.elim 0 ![1, 0])
      have hz : ∀ i, x (Sum.inl i) = 0 := congrFun hl
      simpa [rationalForm_enlargeCol, h0, hl, hz, eq_comm] using h
    funext j
    rcases j with i | i
    · exact congrFun hl i
    · fin_cases i
      exacts [h0, h1]
  · have h := hB (Sum.elim x ![0, ∑ i, x i * ξ i]) fun y => by
      simp [rationalForm_enlargeCol, Function.comp_def, hx]
      ring
    exact funext fun i => congrFun h (Sum.inl i)
  · let f : (ι → ℚ) × ℚ →ₗ[ℚ] (ι → ℚ) × (ι ⊕ Fin 2 → ℚ) :=
      { toFun := fun p => (p.1, Sum.elim p.1 ![0, p.2])
        map_add' := fun p q => Prod.ext rfl (funext fun j => by
          rcases j with i | i
          · rfl
          · fin_cases i <;> simp)
        map_smul' := fun c p => Prod.ext rfl (funext fun j => by
          rcases j with i | i
          · rfl
          · fin_cases i <;> simp) }
    have hf : Function.Injective f := fun p q h => Prod.ext
      (congrArg (fun r : (ι → ℚ) × (ι ⊕ Fin 2 → ℚ) => r.1) h)
      (congrArg (fun r : (ι → ℚ) × (ι ⊕ Fin 2 → ℚ) => r.2 (Sum.inr 1)) h)
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      simp [f, rationalForm_enlargeCol, Function.comp_def]
    · rw [LinearMap.finrank_range_of_inj hf]
      simp
      ring

/-- **Nondegeneracy of the skew part and the class of the form are kept by S-equivalence**, as
a relation closed under its moves. -/
theorem isSEquivClosed_witt : IsSEquivClosed fun ι κ [Fintype ι] [Fintype κ] A B =>
    (IsSkewUnimodular (rationalForm A) ↔ IsSkewUnimodular (rationalForm B)) ∧
      (IsSkewUnimodular (rationalForm A) → Witt (rationalForm A) (rationalForm B)) where
  symm h := ⟨h.1.symm, fun hB => (h.2 (h.1.2 hB)).symm⟩
  trans h h' := ⟨h.1.trans h'.1, fun hA => (h.2 hA).trans hA (h.1.1 hA) (h'.1.1 (h.1.1 hA))
    (h'.2 (h.1.1 hA))⟩
  congr {ι κ} _ _ _ _ A P Q hPQ hQP := by
    have hPQ' : P.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) = 1 := by
      rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
    have hQP' : Q.map (Int.castRingHom ℚ) * P.map (Int.castRingHom ℚ) = 1 := by
      rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
    have h := isSkewUnimodular_and_witt_of_equiv (A := P.transpose * A * P) (B := A)
      (Matrix.toLin'OfInv hQP' hPQ') fun x y => by
        show rationalForm A (P.map (Int.castRingHom ℚ) *ᵥ x) (P.map (Int.castRingHom ℚ) *ᵥ y) = _
        have e : (P.transpose * A * P).map (Int.castRingHom ℚ) =
            (P.map (Int.castRingHom ℚ)).transpose * A.map (Int.castRingHom ℚ) *
              P.map (Int.castRingHom ℚ) := by
          rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
        rw [rationalForm_apply, rationalForm_apply, e, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec x, vecMul_transpose]
    exact ⟨h.1.symm, fun _ => h.2.symm⟩
  col A ξ := ⟨(isSkewUnimodular_and_witt_enlargeCol A ξ).1,
    fun _ => (isSkewUnimodular_and_witt_enlargeCol A ξ).2⟩
  row A ξ := by
    have h := isSkewUnimodular_and_witt_enlargeCol A.transpose ξ
    rw [isSkewUnimodular_transpose] at h
    exact ⟨h.1.trans (isSkewUnimodular_transpose _).symm, fun _ => witt_transpose h.2⟩

end MixedLemmas.Levine
