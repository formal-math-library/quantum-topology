/-
Gaussian factors of block diagonal data.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FrameChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Torsion
import Canon.FieldTheoryResults.BVBFV.FibreIntegral

/-!
# Gaussian factors multiply over blocks

For lines made of two families that do not meet in the quadratic exponent, with evenly many even
lines and a nondegenerate exponent in each family, the Gaussian factor is the product of those of
the families, and so is the Berezinian of a block diagonal matrix.

## Main results

* `QuantisationTheory.BVBFV.parityBerezinian_fromBlocks`: the Berezinians multiply.
* `QuantisationTheory.BVBFV.gaussianFactor_fromBlocks`: the Gaussian factors multiply.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
/-- A part of a block diagonal matrix is block diagonal. -/
theorem submatrix_part_fromBlocks (p : α ⊕ β → Prop) [DecidablePred p] (A : Matrix α α ℝ) (D :
    Matrix β β ℝ) :
    ((fromBlocks A 0 0 D).submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).submatrix
        (Equiv.subtypeSum (p := p)).symm (Equiv.subtypeSum (p := p)).symm =
      fromBlocks (A.submatrix (fun a : {a // p (Sum.inl a)} => a.1) (fun a => a.1)) 0 0
        (D.submatrix (fun b : {b // p (Sum.inr b)} => b.1) (fun b => b.1)) := by
  ext (a | a) (b | b) <;> simp [Equiv.subtypeSum]

/-- The determinant of a part of a block diagonal matrix. -/
theorem det_part_fromBlocks (p : α ⊕ β → Prop) [DecidablePred p] (A : Matrix α α ℝ) (D : Matrix β β
    ℝ) :
    ((fromBlocks A 0 0 D).submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det =
      (A.submatrix (fun a : {a // p (Sum.inl a)} => a.1) (fun a => a.1)).det *
        (D.submatrix (fun b : {b // p (Sum.inr b)} => b.1) (fun b => b.1)).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeSum (p := p)).symm,
    submatrix_part_fromBlocks, Matrix.det_fromBlocks_zero₁₂]

/-- The signature of a part of a block diagonal matrix. -/
theorem signature_part_fromBlocks (p : α ⊕ β → Prop) [DecidablePred p] (A : Matrix α α ℝ) (D :
    Matrix β β ℝ) :
    ((fromBlocks A 0 0 D).submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).signature =
      (A.submatrix (fun a : {a // p (Sum.inl a)} => a.1) (fun a => a.1)).signature +
        (D.submatrix (fun b : {b // p (Sum.inr b)} => b.1) (fun b => b.1)).signature := by
  rw [← _root_.BVBFV.signature_submatrix_equiv _ (Equiv.subtypeSum (p := p)).symm,
    submatrix_part_fromBlocks]
  simp only [Matrix.signature, posInertia_fromBlocks_zero, negInertia_fromBlocks_zero]
  push_cast
  ring

/-- **The Berezinian of a block diagonal matrix.** -/
theorem parityBerezinian_fromBlocks (d : α ⊕ β → ℤ) (A : Matrix α α ℝ) (D : Matrix β β ℝ) :
    parityBerezinian d (fromBlocks A 0 0 D) =
      parityBerezinian (fun a => d (Sum.inl a)) A * parityBerezinian (fun b => d (Sum.inr b)) D :=
          by
  rw [parityBerezinian, parityBerezinian, parityBerezinian,
    det_part_fromBlocks (fun x => Even (d x)), det_part_fromBlocks (fun x => Odd (d x)),
    abs_mul, abs_mul, div_mul_div_comm]

/-- The Berezinian does not see how the indices are named. -/
theorem parityBerezinian_submatrix_equiv (e : α ≃ β) (d : β → ℤ) (G : Matrix β β ℝ) :
    parityBerezinian (d ∘ e) (G.submatrix e e) = parityBerezinian d G := by
  let e₀ : {a // Even ((d ∘ e) a)} ≃ {b // Even (d b)} := e.subtypeEquiv fun _ => Iff.rfl
  let e₁ : {a // Odd ((d ∘ e) a)} ≃ {b // Odd (d b)} := e.subtypeEquiv fun _ => Iff.rfl
  rw [parityBerezinian, parityBerezinian]
  exact congrArg₂ (fun x y : ℝ => |x| / |y|)
    (Matrix.det_submatrix_equiv_self e₀
      (G.submatrix (fun b : {b // Even (d b)} => b.1) (fun b => b.1)))
    (Matrix.det_submatrix_equiv_self e₁
      (G.submatrix (fun b : {b // Odd (d b)} => b.1) (fun b => b.1)))

/-- **A nondegenerate graded symmetric exponent has evenly many odd lines.** -/
theorem even_card_odd {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hdet : q.det ≠ 0) : Even (Fintype.card {r // Odd (de r)}) := by
  rw [det_eq_mul_parity de q fun r s hrs => (hq r s).2 fun h0 => hrs (by
    rw [show de s = -de r by omega, even_neg])] at hdet
  let A : Matrix {r // Odd (de r)} {r // Odd (de r)} ℝ :=
    q.submatrix (fun r => r.1) (fun r => r.1)
  have hA : A.transpose = -A := by
    ext r s
    have h := (hq s.1 r.1).1
    have h' : koszulSign ℝ (de s.1) (de r.1) = -1 := by
      simp [koszulSign, Int.negOnePow_odd _ (s.2.mul r.2)]
    simp [A, h, h']
  by_contra hne
  refine right_ne_zero_of_mul hdet ?_
  have h := congrArg Matrix.det hA
  rw [Matrix.det_transpose, Matrix.det_neg, (Nat.not_even_iff_odd.1 hne).neg_one_pow] at h
  linarith

variable {m₁ m₂ m : ℕ} (e : Fin m₁ ⊕ Fin m₂ ≃ Fin m) {de : Fin m → ℤ}
  {q : Matrix (Fin m) (Fin m) ℝ} {q₁ : Matrix (Fin m₁) (Fin m₁) ℝ}
  {q₂ : Matrix (Fin m₂) (Fin m₂) ℝ}

/-- The lines of one parity are those of the two families. -/
theorem card_part_sum (Q : ℤ → Prop) [DecidablePred Q] :
    Fintype.card {r // Q (de r)} = Fintype.card {a // Q (de (e (Sum.inl a)))} +
      Fintype.card {b // Q (de (e (Sum.inr b)))} := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr ((e.subtypeEquiv (p := fun x => Q (de (e x))) (q := fun r => Q (de r))
    fun _ => Iff.rfl).symm.trans Equiv.subtypeSum)

/-- **The Gaussian factor of two families of lines is the product.** -/
theorem gaussianFactor_fromBlocks (hq : q.submatrix e e = fromBlocks q₁ 0 0 q₂)
    (h₁ : Even (Fintype.card {a // Even (de (e (Sum.inl a)))}) ∧
      Even (Fintype.card {a // Odd (de (e (Sum.inl a)))}))
    (h₂ : Even (Fintype.card {b // Even (de (e (Sum.inr b)))}) ∧
      Even (Fintype.card {b // Odd (de (e (Sum.inr b)))}))
    {B₁ B₂ : ℝ} (hB : 0 ≤ B₁) :
    gaussianFactor de q (B₁ * B₂) = gaussianFactor (fun a => de (e (Sum.inl a))) q₁ B₁ *
      gaussianFactor (fun b => de (e (Sum.inr b))) q₂ B₂ := by
  have hpart : ∀ (Q : ℤ → Prop) [DecidablePred Q],
      (q.submatrix (fun r : {r // Q (de r)} => r.1) (fun r => r.1)).det =
          (q₁.submatrix (fun a : {a // Q (de (e (Sum.inl a)))} => a.1) (fun a => a.1)).det *
            (q₂.submatrix (fun b : {b // Q (de (e (Sum.inr b)))} => b.1) (fun b => b.1)).det ∧
        (q.submatrix (fun r : {r // Q (de r)} => r.1) (fun r => r.1)).signature =
          (q₁.submatrix (fun a : {a // Q (de (e (Sum.inl a)))} => a.1) (fun a => a.1)).signature +
            (q₂.submatrix (fun b : {b // Q (de (e (Sum.inr b)))} => b.1)
              (fun b => b.1)).signature := fun Q _ => by
    let τ : {x // Q (de (e x))} ≃ {r // Q (de r)} := e.subtypeEquiv fun _ => Iff.rfl
    have hτ : (q.submatrix (fun r : {r // Q (de r)} => r.1) (fun r => r.1)).submatrix τ τ =
        (fromBlocks q₁ 0 0 q₂).submatrix (fun x : {x // Q (de (e x))} => x.1) (fun x => x.1) := by
      rw [← hq]; rfl
    constructor
    · rw [← Matrix.det_submatrix_equiv_self τ, hτ]
      convert det_part_fromBlocks (fun x => Q (de (e x))) q₁ q₂ using 3
    · rw [← _root_.BVBFV.signature_submatrix_equiv _ τ, hτ]
      convert signature_part_fromBlocks (fun x => Q (de (e x))) q₁ q₂ using 3
  have hcE := card_part_sum e (de := de) fun z => Even z
  have hcO := card_part_sum e (de := de) fun z => Odd z
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := h₁
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := h₂
  rw [gaussianFactor, gaussianFactor, gaussianFactor, HahnSeries.single_mul_single, hcE, hcO, ha,
    ha', hb, hb']
  congr 1
  · refine congrArg _ ?_
    omega
  rw [gaussianNormalisation, gaussianNormalisation, gaussianNormalisation, (hpart fun z => Even
      z).1,
    (hpart fun z => Even z).2, (hpart fun z => Odd z).1, hcE, hcO, ha, ha', hb, hb',
    abs_mul, abs_mul, Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul hB,
    show (a' + a' + (b' + b')) / 2 = (a' + a') / 2 + (b' + b') / 2 by omega, pow_add]
  push_cast
  rw [add_div, Complex.cpow_add _ _ (by simp [Real.pi_ne_zero]), mul_add, Complex.exp_add,
    mul_inv]
  ring

end QuantisationTheory.BVBFV
