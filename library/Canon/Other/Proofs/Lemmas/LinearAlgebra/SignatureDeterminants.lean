import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaEigenvalues
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Signatures read off from determinants

For a non-singular symmetric matrix the signature exceeds that of a principal block by that of the
complementary block of the inverse. Adding a multiple of the identity to the complementary block
multiplies the determinant by a value of the characteristic polynomial of that block of the
inverse, so the squares of these determinants fix the excess.

## Main results

* `Canon.IntegralForm.signature_eq_add_inverse_block`
* `Canon.IntegralForm.signature_sub_eq_of_sq_det_eq`
-/

open Matrix Polynomial

namespace Canon.IntegralForm

variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ] [DecidableEq κ]

/-- The complementary block of the inverse over the reals. -/
private noncomputable abbrev inverseBlock (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : Matrix κ κ ℝ :=
  ((A.map (Int.cast : ℤ → ℝ))⁻¹).toBlocks₂₂

private lemma isUnit_det_map {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ}
    (h : A.det ≠ 0) : IsUnit (A.map (Int.cast : ℤ → ℝ)).det := by
  rw [show A.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix A from rfl, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.2 (by simpa using h)

/-- For a non-singular symmetric matrix the signature is that of a principal block plus that of
the complementary block of the inverse. -/
theorem signature_eq_add_inverse_block {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hA : A.IsSymm)
    (h0 : A.det ≠ 0) :
    signature A = signature A.toBlocks₁₁ +
      ((sigPos ((A.map (Int.cast : ℤ → ℝ))⁻¹).toBlocks₂₂.toQuadraticForm' : ℤ) -
        sigNeg ((A.map (Int.cast : ℤ → ℝ))⁻¹).toBlocks₂₂.toQuadraticForm') := by
  set s : Finset (ι ⊕ κ) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hl : ∀ i, Sum.inl i ∈ s := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have hr : ∀ k, Sum.inr k ∉ s := fun k h => by simp [s] at h
  rw [signature_eq_add_polar hA s]
  have hbij : Function.Bijective fun i => (⟨Sum.inl i, hl i⟩ : s) :=
    ⟨fun a b e => Sum.inl_injective (congrArg Subtype.val e), fun ⟨x, hx⟩ => by
      rcases x with i | k
      exacts [⟨i, rfl⟩, absurd hx (hr k)]⟩
  congr 1
  · rw [← signature_submatrix_equiv (Equiv.ofBijective _ hbij), submatrix_submatrix]
    rfl
  set B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hu := isUnit_det_map h0
  let f : (κ → ℝ) ≃ₗ[ℝ] polarSubspace A s :=
    { toFun := fun y => ⟨B⁻¹ *ᵥ Sum.elim 0 y, fun x hx => by
        rcases x with i | k
        · rw [mulVec_mulVec, mul_nonsing_inv B hu, one_mulVec]; rfl
        · exact absurd hx (hr k)⟩
      invFun := fun x k => (B *ᵥ x.1) (.inr k)
      map_add' := fun y z => Subtype.ext (by
        show B⁻¹ *ᵥ Sum.elim 0 (y + z) = B⁻¹ *ᵥ Sum.elim 0 y + B⁻¹ *ᵥ Sum.elim 0 z
        rw [← mulVec_add]
        exact congrArg _ (funext (by rintro (i | k) <;> simp)))
      map_smul' := fun c y => Subtype.ext (by
        show B⁻¹ *ᵥ Sum.elim 0 (c • y) = c • (B⁻¹ *ᵥ Sum.elim 0 y)
        rw [← mulVec_smul]
        exact congrArg _ (funext (by rintro (i | k) <;> simp)))
      left_inv := fun y => funext fun k => by
        simp only [mulVec_mulVec, mul_nonsing_inv B hu, one_mulVec, Sum.elim_inr]
      right_inv := fun x => Subtype.ext (by
        show B⁻¹ *ᵥ Sum.elim 0 (fun k => (B *ᵥ x.1) (.inr k)) = x.1
        rw [show Sum.elim (0 : ι → ℝ) (fun k => (B *ᵥ x.1) (.inr k)) = B *ᵥ x.1 from funext (by
          rintro (i | k)
          exacts [(x.2 _ (hl i)).symm, rfl]), mulVec_mulVec, nonsing_inv_mul B hu, one_mulVec]) }
  have heq : QuadraticMap.Equivalent B⁻¹.toBlocks₂₂.toQuadraticForm'
      ((realForm A).restrict (polarSubspace A s)) := ⟨⟨f, fun y => by
    show realForm A (B⁻¹ *ᵥ Sum.elim 0 y) = _
    rw [realForm_eq_dotProduct, mulVec_mulVec, mul_nonsing_inv B hu, one_mulVec,
      Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', dotProduct_comm]
    simp [dotProduct, mulVec, toBlocks₂₂, Fintype.sum_sum_type]⟩⟩
  rw [heq.sigPos_eq, heq.sigNeg_eq]

private lemma det_add_eq {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (h0 : A.det ≠ 0) (t : ℤ) :
    ((A + diagonal (Sum.elim 0 fun _ => t)).det : ℝ) =
      A.det * (1 + (t : ℝ) • inverseBlock A).det := by
  set B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := A.map (Int.cast : ℤ → ℝ) with hB
  have hu : IsUnit B.det := isUnit_det_map h0
  have hm : ∀ X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ, (X.det : ℝ) = (X.map (Int.cast : ℤ → ℝ)).det :=
    fun X => RingHom.map_det (Int.castRingHom ℝ) X
  let R : Matrix (ι ⊕ κ) κ ℝ := fromRows 0 1
  let C : Matrix κ (ι ⊕ κ) ℝ := fromCols 0 ((t : ℝ) • 1)
  have hsum : (A + diagonal (Sum.elim 0 fun _ => t)).map (Int.cast : ℤ → ℝ) =
      B * (1 + B⁻¹ * R * C) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv B hu,
      Matrix.one_mul, Matrix.map_add _ (fun a b => Int.cast_add a b)]
    congr 1
    ext (i | k) (j | l) <;> simp [R, C, Matrix.mul_apply, one_apply, diagonal_apply]
  rw [hm, hm, hsum, det_mul, det_one_add_mul_comm]
  refine congrArg (fun X : Matrix κ κ ℝ => B.det * X.det) ?_
  congr 1
  ext k l
  simp [R, C, inverseBlock, toBlocks₂₂, ← hB, Matrix.mul_apply, one_apply, Fintype.sum_sum_type]

private lemma isHermitian_inverseBlock {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hA : A.IsSymm) :
    (inverseBlock A).IsHermitian := by
  have h : (A.map (Int.cast : ℤ → ℝ))⁻¹.IsHermitian := by
    refine IsHermitian.inv ?_
    ext i j
    simpa using congrArg (Int.cast : ℤ → ℝ) (hA.apply i j)
  ext k l
  exact congrFun (congrFun h.eq (Sum.inr k)) (Sum.inr l)

private lemma eval_charpoly_neg_inv {W : Matrix κ κ ℝ} {t : ℝ} (ht : t ≠ 0) :
    W.charpoly.eval (-t⁻¹) = (-t⁻¹) ^ Fintype.card κ * (1 + t • W).det := by
  rw [Matrix.eval_charpoly, ← det_smul]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.smul_apply, Matrix.add_apply,
    diagonal_apply, one_apply, smul_eq_mul]
  split_ifs <;> field_simp <;> ring

/-- Two non-singular symmetric matrices whose determinants have equal squares after the same
multiple of the identity is added to the second blocks have the same excess of the signature over
that of the first block. -/
theorem signature_sub_eq_of_sq_det_eq {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ}
    {A' : Matrix (ι' ⊕ κ) (ι' ⊕ κ) ℤ} (hA : A.IsSymm) (hA' : A'.IsSymm) (h0 : A.det ≠ 0)
    (h0' : A'.det ≠ 0)
    (h : ∀ t : ℤ, (A + diagonal (Sum.elim 0 fun _ => t)).det ^ 2 =
      (A' + diagonal (Sum.elim 0 fun _ => t)).det ^ 2) :
    signature A - signature A.toBlocks₁₁ = signature A' - signature A'.toBlocks₁₁ := by
  have key : ∀ (n : ℕ), (inverseBlock A).charpoly.eval (-((n : ℝ) + 1)⁻¹) ^ 2 =
      (inverseBlock A').charpoly.eval (-((n : ℝ) + 1)⁻¹) ^ 2 := fun n => by
    have h₁ := congrArg (Int.cast : ℤ → ℝ) (h ((n : ℤ) + 1))
    have h₂ := congrArg (Int.cast : ℤ → ℝ) (h 0)
    push_cast [det_add_eq h0, det_add_eq h0', zero_smul, add_zero, det_one, mul_one] at h₁ h₂
    simp only [mul_pow, h₂] at h₁
    have hne : (A'.map (Int.cast : ℤ → ℝ)).det ^ 2 ≠ 0 :=
      pow_ne_zero _ (isUnit_det_map h0').ne_zero
    have ht : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₃ := mul_left_cancel₀ hne h₁
    rw [eval_charpoly_neg_inv ht, eval_charpoly_neg_inv ht, mul_pow, mul_pow, h₃]
  have hsq : (inverseBlock A).charpoly ^ 2 = (inverseBlock A').charpoly ^ 2 := by
    refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
      (f := fun n : ℕ => -((n : ℝ) + 1)⁻¹) fun a b e => by simpa using e))
    rintro _ ⟨n, rfl⟩
    simpa only [Set.mem_ofPred_eq, eval_pow] using key n
  have hp : (inverseBlock A).charpoly = (inverseBlock A').charpoly := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with e | e
    · exact e
    · have := congrArg (fun p : ℝ[X] => p.coeff (Fintype.card κ)) e
      simp only [coeff_neg] at this
      rw [show Fintype.card κ = (inverseBlock A).charpoly.natDegree from
        (charpoly_natDegree_eq_dim _).symm, (charpoly_monic _).coeff_natDegree,
        charpoly_natDegree_eq_dim, ← charpoly_natDegree_eq_dim (inverseBlock A'),
        (charpoly_monic _).coeff_natDegree] at this
      norm_num at this
  have hW : (inverseBlock A).IsHermitian := isHermitian_inverseBlock hA
  have hW' : (inverseBlock A').IsHermitian := isHermitian_inverseBlock hA'
  have hroots := congrArg Polynomial.roots hp
  rw [hW.roots_charpoly_eq_eigenvalues, hW'.roots_charpoly_eq_eigenvalues] at hroots
  have hcount : ∀ (P : ℝ → Prop), {i | P (hW.eigenvalues i)}.ncard =
      {i | P (hW'.eigenvalues i)}.ncard := fun P => by
    classical
    have e : ∀ f : κ → ℝ, {i | P (f i)}.ncard = (Finset.univ.val.map f).countP P := fun f => by
      rw [Set.ncard_eq_toFinset_card', Multiset.countP_map]
      simp [Finset.card_def]
    rw [e, e]
    exact congrArg _ (by simpa using hroots)
  have hsig : (sigPos (inverseBlock A).toQuadraticForm' : ℤ) -
      sigNeg (inverseBlock A).toQuadraticForm' = (sigPos (inverseBlock A').toQuadraticForm' : ℤ) -
        sigNeg (inverseBlock A').toQuadraticForm' := by
    rw [(sigPos_sigNeg_eq_ncard_eigenvalues hW).1, (sigPos_sigNeg_eq_ncard_eigenvalues hW).2,
      (sigPos_sigNeg_eq_ncard_eigenvalues hW').1, (sigPos_sigNeg_eq_ncard_eigenvalues hW').2,
      hcount (0 < ·), hcount (· < 0)]
  rw [signature_eq_add_inverse_block hA h0, signature_eq_add_inverse_block hA' h0',
    add_sub_cancel_left, add_sub_cancel_left]
  exact hsig

end Canon.IntegralForm
