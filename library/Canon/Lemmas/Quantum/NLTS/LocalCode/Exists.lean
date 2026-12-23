import Canon.Lemmas.Quantum.NLTS.LocalCode.FromRigidity
import Canon.Lemmas.Quantum.NLTS.LocalCode.Witness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Product-expanding pairs of local codes over finite fields of characteristic two

For every large `r` there are codes of length `4 r` and dimensions `r` and `3 r` over a finite
field of characteristic `2` that are product-expanding, together with their orthogonal
complements, for an absolute constant. A code and its complement are read off a square matrix and
its adjugate; rigidity is an open condition on the two square matrices, so a point over the
algebraic closure of the field with two elements has all of it at once, and its coordinates
generate a finite field.

## Main results

* `Quantum.NLTS.exists_productExpanding_codes`: the local codes.
-/

open Finset Matrix MvPolynomial

namespace Quantum.NLTS

variable {ρ ρ' ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two matrices cut out of an invertible matrix and of the transpose of its adjugate, at
complementary rows, form a dual pair with right inverses. -/
theorem isDualPair_submatrix {F : Type*} [Field F] [Fintype ρ] [Fintype ρ'] [DecidableEq ρ]
    [DecidableEq ρ'] (Q : Matrix ι ι F) (hQ : Q.det ≠ 0) (e : ρ ⊕ ρ' ≃ ι) :
    IsDualPair (Q.submatrix (e ∘ Sum.inl) id) (Q.adjugateᵀ.submatrix (e ∘ Sum.inr) id) ∧
      (∃ R : Matrix ι ρ F, Q.submatrix (e ∘ Sum.inl) id * R = 1) ∧
      ∃ R : Matrix ι ρ' F, Q.adjugateᵀ.submatrix (e ∘ Sum.inr) id * R = 1 := by
  have hQT : Qᵀ * Q.adjugateᵀ = Q.det • (1 : Matrix ι ι F) := by
    rw [← transpose_mul, adjugate_mul, transpose_smul, transpose_one]
  have hl : Function.Injective (e ∘ Sum.inl) := e.injective.comp Sum.inl_injective
  have hr : Function.Injective (e ∘ Sum.inr) := e.injective.comp Sum.inr_injective
  refine ⟨⟨?_, fun v hv => ?_, fun v hv => ?_⟩, ⟨Q.det⁻¹ • Q.adjugate.submatrix id (e ∘ Sum.inl),
    ?_⟩, ⟨Q.det⁻¹ • Qᵀ.submatrix id (e ∘ Sum.inr), ?_⟩⟩
  · ext p q
    have h := congrFun (congrFun (mul_adjugate Q) (e (.inl p))) (e (.inr q))
    simpa [Matrix.mul_apply] using h
  · refine ⟨fun q => Q.det⁻¹ * (Q *ᵥ v) (e (.inr q)), ?_⟩
    have hw : ∀ p, (Q *ᵥ v) (e (.inl p)) = 0 := fun p => congrFun hv p
    have hadj : Q.adjugate *ᵥ (Q *ᵥ v) = Q.det • v := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    ext i
    have h := congrFun hadj i
    simp only [mulVec, dotProduct] at h
    rw [← e.sum_comp, Fintype.sum_sum_type, sum_eq_zero (fun p _ => by
      rw [show ∑ j, Q (e (.inl p)) j * v j = 0 from hw p, mul_zero]), zero_add] at h
    simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, Function.comp_apply, id]
    calc ∑ q, Q.adjugate i (e (.inr q)) * (Q.det⁻¹ * ∑ j, Q (e (.inr q)) j * v j)
        = Q.det⁻¹ * ∑ q, Q.adjugate i (e (.inr q)) * ∑ j, Q (e (.inr q)) j * v j := by
          rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
      _ = v i := by rw [h, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hQ]
  · refine ⟨fun p => Q.det⁻¹ * (Q.adjugateᵀ *ᵥ v) (e (.inl p)), ?_⟩
    have hw : ∀ q, (Q.adjugateᵀ *ᵥ v) (e (.inr q)) = 0 := fun q => congrFun hv q
    have hadj : Qᵀ *ᵥ (Q.adjugateᵀ *ᵥ v) = Q.det • v := by
      rw [mulVec_mulVec, hQT, smul_mulVec, one_mulVec]
    ext i
    have h := congrFun hadj i
    simp only [mulVec, dotProduct] at h
    rw [← e.sum_comp, Fintype.sum_sum_type] at h
    have h0 : ∀ q, ∑ j, Q.adjugateᵀ (e (.inr q)) j * v j = 0 := hw
    simp only [h0, mul_zero, sum_const_zero, add_zero] at h
    simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, Function.comp_apply, id] at h ⊢
    calc ∑ p, Q (e (.inl p)) i * (Q.det⁻¹ * ∑ j, Q.adjugate j (e (.inl p)) * v j)
        = Q.det⁻¹ * ∑ p, Q (e (.inl p)) i * ∑ j, Q.adjugate j (e (.inl p)) * v j := by
          rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
      _ = v i := by rw [h, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hQ]
  · rw [Matrix.mul_smul, ← submatrix_mul _ _ _ id _ Function.bijective_id, mul_adjugate,
      submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      submatrix_one _ hl, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  · have h' : Q.adjugateᵀ * Qᵀ = Q.det • (1 : Matrix ι ι F) := by
      rw [← transpose_mul, mul_adjugate, transpose_smul, transpose_one]
    rw [Matrix.mul_smul, ← submatrix_mul _ _ _ id _ Function.bijective_id, h', submatrix_smul,
      Pi.smul_apply, Pi.smul_apply,
      submatrix_one _ hr, smul_smul, inv_mul_cancel₀ hQ, one_smul]

variable {K : Type*} [Field K] {σ : Type*}

omit [DecidableEq ι] in
/-- Column independence is unchanged when a matrix is scaled by a nonzero scalar. -/
theorem ColsIndep.smul {H : Matrix ρ ι K} {X : Finset ι} (h : ColsIndep H X) {a : K} (ha : a ≠ 0) :
    ColsIndep (a • H) X := fun c hc hzero => h c hc <| by
  rw [smul_mulVec] at hzero
  simpa [ha] using hzero

omit [DecidableEq ι] in
/-- Rigidity is unchanged when the matrices are scaled by nonzero scalars. -/
theorem LinesRigid.smul {ρ₂ : Type*} {H : Matrix ρ ι K} {G : Matrix ρ₂ ι K} {A B : Finset ι}
    {S : Finset (ι × ι)} (h : LinesRigid H G A B S) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinesRigid (a • H) (b • G) A B S := fun c hc hzero => h c hc <| by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hzero
  simpa [ha, hb] using hzero

/-- A point of the parameter space of two square matrices realises prescribed rows, up to scale,
as rows of a matrix or of the transpose of its adjugate, with both determinants nonzero. -/
theorem exists_det_ne_zero_adjugate_submatrix_eq {κ : Type*} (f : κ → ι)
    (hf : Function.Injective f) (H : Matrix κ ι K) (hH : LinearIndependent K fun q => H q) :
    ∃ (Q : Matrix ι ι K) (a : K), Q.det ≠ 0 ∧ a ≠ 0 ∧ Q.adjugateᵀ.submatrix f id = a • H := by
  obtain ⟨P, hP, hPH⟩ := exists_det_ne_zero_submatrix_eq f hf H hH
  have hPT : IsUnit Pᵀ.det := by rw [det_transpose]; exact hP.isUnit
  refine ⟨Pᵀ⁻¹, Pᵀ⁻¹.det, ?_, ?_, ?_⟩
  · exact (isUnit_nonsing_inv_det _ hPT).ne_zero
  · exact (isUnit_nonsing_inv_det _ hPT).ne_zero
  · have h : (Pᵀ⁻¹).adjugate = (Pᵀ⁻¹).det • Pᵀ := by
      calc (Pᵀ⁻¹).adjugate = (Pᵀ⁻¹).adjugate * (Pᵀ⁻¹ * Pᵀ) := by
            rw [nonsing_inv_mul _ hPT, Matrix.mul_one]
        _ = (Pᵀ⁻¹).det • Pᵀ := by
            rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [h, transpose_smul, transpose_transpose, submatrix_smul, Pi.smul_apply, Pi.smul_apply, hPH]

/-- Rigidity at all lines is open for a parametrised pair of matrices that takes, up to scale,
every value with independent rows. -/
theorem exists_polynomial_isRigid [Infinite K] {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂]
    (H : Matrix ρ₁ ι (MvPolynomial σ K)) (G : Matrix ρ₂ ι (MvPolynomial σ K))
    (hreal : ∀ (H₀ : Matrix ρ₁ ι K) (G₀ : Matrix ρ₂ ι K), (LinearIndependent K fun q => H₀ q) →
      (LinearIndependent K fun q => G₀ q) → ∃ (x : σ → K) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧
        H.map (eval x) = a • H₀ ∧ G.map (eval x) = b • G₀)
    {a D : ℕ} (h₁ : Fintype.card ρ₁ ≤ Fintype.card ι) (h₁' : a + 18 * D ≤ Fintype.card ρ₁)
    (h₂ : Fintype.card ρ₂ ≤ Fintype.card ι) (h₂' : a < Fintype.card ρ₂)
    (h₂'' : Fintype.card ι - a ≤ 6 * (Fintype.card ρ₂ - a))
    (hD : 50000 * D ≤ Fintype.card ι - a) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧
      ∀ x, eval x p ≠ 0 → IsRigid (H.map (eval x)) (G.map (eval x)) a D := by
  classical
  let T := {ABS : Finset ι × Finset ι × Finset (ι × ι) // ABS.1.card = a ∧ ABS.2.1.card = a ∧
    (∀ i, ∃ U : Finset ι, U.card ≤ D ∧ ∀ j, (i, j) ∈ ABS.2.2 → j ∈ U) ∧
    ∀ j, ∃ U : Finset ι, U.card ≤ D ∧ ∀ i, (i, j) ∈ ABS.2.2 → i ∈ U}
  have hT : ∀ t : T, ∃ p : MvPolynomial σ K, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 →
      ColsIndep (H.map (eval x)) t.1.1 ∧ ColsIndep (G.map (eval x)) t.1.2.1 ∧
        LinesRigid (H.map (eval x)) (G.map (eval x)) t.1.1 t.1.2.1 t.1.2.2 := by
    rintro ⟨⟨A, B, S⟩, hA, hB, hrow, hcol⟩
    obtain ⟨H₀, G₀, I, J, hAI, hBJ, hI, hJ, hHI, hGJ, hH₀, hG₀, hS⟩ :=
      exists_linesRigid_witness (K := K) (ρ₁ := ρ₁) (ρ₂ := ρ₂) h₁ h₁' h₂ h₂' h₂'' hD A B hA hB
    obtain ⟨x₀, c, d, hc, hd, hHx, hGx⟩ := hreal H₀ G₀ hH₀ hG₀
    exact exists_polynomial_linesRigid H G x₀ hAI hBJ hI hJ S (hHx ▸ hHI.smul hc)
      (hGx ▸ hGJ.smul hd) (hHx ▸ hGx ▸ (hS S hrow hcol).smul hc hd)
  choose p hp hp' using hT
  refine ⟨∏ t : T, p t, prod_ne_zero_iff.2 fun t _ => hp t,
    fun x hx A B S hA hB hrow hcol => ?_⟩
  rw [map_prod, prod_ne_zero_iff] at hx
  exact hp' ⟨(A, B, S), hA, hB, hrow, hcol⟩ x (hx _ (mem_univ _))

/-- **Product-expanding local codes.** For an absolute `κ > 0` and every large `r` there is a
finite field of characteristic `2` with two dual pairs of check matrices of codes of length `4 r`,
the first codes having dimensions `r` and `3 r`, such that the pair of first codes and the pair of
second codes are `κ`-product-expanding. -/
theorem exists_productExpanding_codes :
    ∃ κ : ℝ, 0 < κ ∧ ∃ R : ℕ, ∀ r, R ≤ r →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 2)
        (HA : Matrix (Fin (3 * r)) (Fin (4 * r)) F) (HA' : Matrix (Fin r) (Fin (4 * r)) F)
        (HB : Matrix (Fin r) (Fin (4 * r)) F) (HB' : Matrix (Fin (3 * r)) (Fin (4 * r)) F),
        IsDualPair HA HA' ∧ IsDualPair HB HB' ∧ IsProductExpanding κ HA HB ∧
          IsProductExpanding κ HA' HB' := by
  classical
  refine ⟨1 / 4000000, by norm_num, 14000, fun r hr => ?_⟩
  set a := r / 4 with ha
  set D := r / 14000 with hDdef
  have hcard : Fintype.card (Fin (4 * r)) = 4 * r := Fintype.card_fin _
  have hκa : 2 * (1 / 4000000 : ℝ) * (Fintype.card (Fin (4 * r)) : ℝ) ^ 2 ≤
      ((D + 1) * a : ℕ) := by
    rw [hcard]
    have h1 : (r : ℝ) ≤ 14000 * ((D : ℝ) + 1) := by
      exact_mod_cast (by omega : r ≤ 14000 * (D + 1))
    have h2 : (r : ℝ) ≤ 8 * (a : ℝ) := by exact_mod_cast (by omega : r ≤ 8 * a)
    have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg r) (by positivity)
    push_cast
    nlinarith
  let eA : Fin (3 * r) ⊕ Fin r ≃ Fin (4 * r) := finSumFinEquiv.trans (finCongr (by omega))
  let eB : Fin r ⊕ Fin (3 * r) ≃ Fin (4 * r) := finSumFinEquiv.trans (finCongr (by omega))
  let K := AlgebraicClosure (ZMod 2)
  let σ := Bool × Fin (4 * r) × Fin (4 * r)
  let QA : Matrix (Fin (4 * r)) (Fin (4 * r)) (MvPolynomial σ K) :=
    Matrix.of fun i j => MvPolynomial.X (false, i, j)
  let QB : Matrix (Fin (4 * r)) (Fin (4 * r)) (MvPolynomial σ K) :=
    Matrix.of fun i j => MvPolynomial.X (true, i, j)
  let pt : Matrix (Fin (4 * r)) (Fin (4 * r)) K → Matrix (Fin (4 * r)) (Fin (4 * r)) K → σ → K :=
    fun M N s => cond s.1 (N s.2.1 s.2.2) (M s.2.1 s.2.2)
  have hptA : ∀ M N, QA.map (eval (pt M N)) = M := fun M N => by ext i j; simp [QA, pt]
  have hptB : ∀ M N, QB.map (eval (pt M N)) = N := fun M N => by ext i j; simp [QB, pt]
  have hadj : ∀ (Q : Matrix (Fin (4 * r)) (Fin (4 * r)) (MvPolynomial σ K)) (x : σ → K),
      Q.adjugate.map (eval x) = (Q.map (eval x)).adjugate := fun Q x => by
    simpa [RingHom.mapMatrix_apply] using RingHom.map_adjugate (eval x) Q
  obtain ⟨p₁, hp₁, hp₁'⟩ := exists_polynomial_isRigid (QA.submatrix (eA ∘ Sum.inl) id)
    (QB.submatrix (eB ∘ Sum.inl) id) (fun H₀ G₀ hH hG => by
      obtain ⟨M, -, hM⟩ := exists_det_ne_zero_submatrix_eq _
        (eA.injective.comp Sum.inl_injective) H₀ hH
      obtain ⟨N, -, hN⟩ := exists_det_ne_zero_submatrix_eq _
        (eB.injective.comp Sum.inl_injective) G₀ hG
      exact ⟨pt M N, 1, 1, one_ne_zero, one_ne_zero,
        by rw [← submatrix_map, hptA, hM, one_smul],
        by rw [← submatrix_map, hptB, hN, one_smul]⟩)
    (a := a) (D := D) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)
  obtain ⟨p₂, hp₂, hp₂'⟩ := exists_polynomial_isRigid (QA.adjugateᵀ.submatrix (eA ∘ Sum.inr) id)
    (QB.adjugateᵀ.submatrix (eB ∘ Sum.inr) id) (fun H₀ G₀ hH hG => by
      obtain ⟨M, c, -, hc, hM⟩ := exists_det_ne_zero_adjugate_submatrix_eq _
        (eA.injective.comp Sum.inr_injective) H₀ hH
      obtain ⟨N, d, -, hd, hN⟩ := exists_det_ne_zero_adjugate_submatrix_eq _
        (eB.injective.comp Sum.inr_injective) G₀ hG
      exact ⟨pt M N, c, d, hc, hd,
        by rw [← submatrix_map, transpose_map, hadj, hptA, hM],
        by rw [← submatrix_map, transpose_map, hadj, hptB, hN]⟩)
    (a := a) (D := D) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)
  have hdetA : QA.det ≠ 0 := fun h => by
    have := congrArg (eval (pt 1 1)) h
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hptA, det_one, map_zero] at this
    exact one_ne_zero this
  have hdetB : QB.det ≠ 0 := fun h => by
    have := congrArg (eval (pt 1 1)) h
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hptB, det_one, map_zero] at this
    exact one_ne_zero this
  obtain ⟨x, hx⟩ := exists_eval_forall_ne_zero ![p₁, p₂, QA.det, QB.det] (by
    intro k; fin_cases k <;> simp [hp₁, hp₂, hdetA, hdetB])
  let L : IntermediateField (ZMod 2) K := IntermediateField.adjoin (ZMod 2) (Set.range x)
  have hfin : FiniteDimensional (ZMod 2) L :=
    IntermediateField.finiteDimensional_adjoin fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let xL : σ → L := fun s => ⟨x s, IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩⟩
  let MA : Matrix (Fin (4 * r)) (Fin (4 * r)) L := Matrix.of fun i j => xL (false, i, j)
  let MB : Matrix (Fin (4 * r)) (Fin (4 * r)) L := Matrix.of fun i j => xL (true, i, j)
  have hMA : MA.map (algebraMap L K) = QA.map (eval x) := by
    ext i j; simp [MA, QA, xL]
  have hMB : MB.map (algebraMap L K) = QB.map (eval x) := by
    ext i j; simp [MB, QB, xL]
  have hMA' : MA.adjugate.map (algebraMap L K) = QA.adjugate.map (eval x) := by
    rw [hadj, ← hMA]
    simpa [RingHom.mapMatrix_apply] using RingHom.map_adjugate (algebraMap L K) MA
  have hMB' : MB.adjugate.map (algebraMap L K) = QB.adjugate.map (eval x) := by
    rw [hadj, ← hMB]
    simpa [RingHom.mapMatrix_apply] using RingHom.map_adjugate (algebraMap L K) MB
  have hdA : MA.det ≠ 0 := fun h => by
    have h2 := hx 2
    simp only [Matrix.cons_val] at h2
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← hMA, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, h, map_zero] at h2
    exact h2 rfl
  have hdB : MB.det ≠ 0 := fun h => by
    have h3 := hx 3
    simp only [Matrix.cons_val] at h3
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← hMB, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, h, map_zero] at h3
    exact h3 rfl
  obtain ⟨hdualA, ⟨RA, hRA⟩, ⟨RA', hRA'⟩⟩ := isDualPair_submatrix MA hdA eA
  obtain ⟨hdualB, -, -⟩ := isDualPair_submatrix MB hdB eB
  refine ⟨L, inferInstance, Fintype.ofFinite L, Classical.decEq L,
    charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2,
    _, _, _, _, hdualA, hdualB, ?_, ?_⟩
  · refine isProductExpanding_of_isRigid (by norm_num) (by simp; omega) hκa hRA
      (IsRigid.of_map (algebraMap L K) ?_)
    rw [← submatrix_map, ← submatrix_map, hMA, hMB, submatrix_map, submatrix_map]
    exact hp₁' x (hx 0)
  · refine isProductExpanding_of_isRigid (by norm_num) (by simp; omega) hκa hRA'
      (IsRigid.of_map (algebraMap L K) ?_)
    rw [← submatrix_map, ← submatrix_map, transpose_map, transpose_map, hMA', hMB',
      ← transpose_map, ← transpose_map, submatrix_map, submatrix_map]
    exact hp₂' x (hx 1)

end Quantum.NLTS
