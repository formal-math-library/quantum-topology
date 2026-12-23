/-
Seifert matrices with trivial Alexander polynomial have metabolisers.
-/
import Canon.Knot.SeifertAlexander
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.SEquivalence.Step
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Seifert matrices with trivial Alexander polynomial

Let `V` be an integer matrix with `V - Vᵀ` unimodular and `det (V - T Vᵀ)` a unit of `ℤ[T;T⁻¹]`.
Then in some basis `(a, b)` the form vanishes on the `a`, and the blocks `A = V (a, b)` and
`B = V (b, a)ᵀ` satisfy `A - B = 1` and `det (T A - B)` is a unit.  In particular the form is
metabolic, and no enlargement of `V` is needed for this.

The constant coefficient of `det (V - T Vᵀ)` is `det V` and so is the top one, up to sign, so `V`
is singular unless it is empty; a primitive vector of the kernel is the first vector of the
metaboliser, and what remains is a smaller matrix of the same kind.

## Main results

* `Matrix.det_eq_zero_of_isUnit_seifertAlexander`: such a matrix is singular unless it is empty.
* `Matrix.exists_metabolic_of_isUnit_seifertAlexander`: the adapted basis.
-/

open scoped LaurentPolynomial Matrix

namespace Matrix

open Sum LaurentPolynomial

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A matrix whose first row is the second unit vector and whose first column has a single entry
`b`, in the second place, has determinant `-b` times that of the remaining block. -/
theorem det_eq_neg_mul_of_row_col {R : Type*} [CommRing R] (N : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) R)
    (b : R) (hrow : ∀ j, N (inl 0) j = if j = inl 1 then 1 else 0)
    (hcol : ∀ i, N i (inl 0) = if i = inl 1 then b else 0) :
    N.det = -b * N.toBlocks₂₂.det := by
  let E : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) R :=
    fromBlocks !![1, 0; -N (inl 1) (inl 1), 1] 0
      (of fun i j => ![-N (inr i) (inl 1), 0] j) 1
  have hE : E.det = 1 := by
    simp [E, det_fin_two]
  have hEN : E * N = fromBlocks !![0, 1; b, 0]
      (of fun i j => ![0, N (inl 1) (inr j)] i) 0 N.toBlocks₂₂ := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [E, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hrow, hcol, one_apply,
        toBlocks₂₂]
  have h := congrArg det hEN
  rw [det_mul, hE, one_mul, det_fromBlocks_zero₂₁, det_fin_two] at h
  simpa using h

/-- A nonempty integer matrix with unit Alexander determinant is singular. -/
theorem det_eq_zero_of_isUnit_seifertAlexander [Nonempty ι] {V : Matrix ι ι ℤ}
    (h : IsUnit V.seifertAlexander) : V.det = 0 := by
  set p : Polynomial ℤ :=
    ((Polynomial.X : Polynomial ℤ) • (-Vᵀ).map Polynomial.C + V.map Polynomial.C).det with hp
  have hp' : Polynomial.toLaurent p = V.seifertAlexander := by
    rw [hp, RingHom.map_det, seifertAlexander]
    congr 1
    ext i j
    simp [sub_eq_add_neg, add_comm]
  rw [← hp', isUnit_iff_exists_C_mul_T] at h
  obtain ⟨k, c, -, hk⟩ := h
  have hcoeff : ∀ n : ℕ, p.coeff n = if k = (n : ℤ) then c else 0 := fun n => by
    have hn : (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
      rw [LaurentPolynomial.coeff_toLaurent]
      exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ _
    rw [← hn, hk, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_contra hd
  have h0 : p.coeff 0 = V.det := Polynomial.coeff_det_X_add_C_zero _ _
  have hr : p.coeff (Fintype.card ι) = (-1) ^ Fintype.card ι * V.det := by
    rw [hp, Polynomial.coeff_det_X_add_C_card, det_neg, det_transpose]
  rw [hcoeff] at h0 hr
  have hr0 : (Fintype.card ι : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs at h0 hr with h₁ h₂ <;> simp_all

/-- The Alexander determinant is unchanged up to a square of a determinant by a congruence. -/
theorem seifertAlexander_congr_of_mul_eq_one (V : Matrix ι ι ℤ) (P : Matrix ι κ ℤ)
    (Q : Matrix κ ι ℤ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Associated (Pᵀ * V * P).seifertAlexander V.seifertAlexander := by
  let e : (κ → ℤ) ≃ₗ[ℤ] (ι → ℤ) := LinearEquiv.ofLinearMap (toLin' P) (toLin' Q)
    (by rw [← toLin'_mul, hPQ, toLin'_one]) (by rw [← toLin'_mul, hQP, toLin'_one])
  have hcard : Fintype.card κ = Fintype.card ι := by simpa using e.finrank_eq
  let f : κ ≃ ι := Fintype.equivOfCardEq hcard
  have hu : IsUnit (P.submatrix id f.symm).det :=
    isUnit_det_of_right_inverse (B := Q.submatrix f.symm id)
      (by rw [submatrix_mul_equiv, hPQ, submatrix_id_id])
  have hu' : IsUnit ((P.submatrix id f.symm).map (C : ℤ →+* ℤ[T;T⁻¹])).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hu.map _
  set M := V.map (C : ℤ →+* ℤ[T;T⁻¹]) - (T 1 : ℤ[T;T⁻¹]) • Vᵀ.map (C : ℤ →+* ℤ[T;T⁻¹])
  have key : ((Pᵀ * V * P).map (C : ℤ →+* ℤ[T;T⁻¹]) -
      (T 1 : ℤ[T;T⁻¹]) • (Pᵀ * V * P)ᵀ.map (C : ℤ →+* ℤ[T;T⁻¹])).submatrix f.symm f.symm =
      ((P.submatrix id f.symm).map (C : ℤ →+* ℤ[T;T⁻¹]))ᵀ * M *
        (P.submatrix id f.symm).map (C : ℤ →+* ℤ[T;T⁻¹]) := by
    simp only [M, transpose_mul, transpose_transpose, Matrix.map_mul, transpose_map,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply]
    rfl
  have h := congrArg det key
  rw [det_submatrix_equiv_self, det_mul, det_mul, det_transpose] at h
  change Associated (det _) M.det
  rw [h, mul_comm (det _) M.det]
  exact (associated_mul_unit_left _ _ hu').trans (associated_mul_unit_left _ _ hu')

/-- **The metaboliser**, in a form stable under the induction: a basis in which the form vanishes
on the first half, with `det (T A - B)` a unit for the two mixed blocks. -/
theorem exists_isotropic_of_isUnit_seifertAlexander (n : ℕ) (V Si : Matrix (Fin n) (Fin n) ℤ)
    (hSi : (V - Vᵀ) * Si = 1) (h : IsUnit V.seifertAlexander) :
    ∃ (g : ℕ) (P : Matrix (Fin n) (Fin g ⊕ Fin g) ℤ) (Q : Matrix (Fin g ⊕ Fin g) (Fin n) ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ (Pᵀ * V * P).toBlocks₁₁ = 0 ∧
        IsUnit ((T 1 : ℤ[T;T⁻¹]) • (Pᵀ * V * P).toBlocks₁₂.map (C : ℤ →+* ℤ[T;T⁻¹]) -
          ((Pᵀ * V * P).toBlocks₂₁)ᵀ.map (C : ℤ →+* ℤ[T;T⁻¹])).det := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
        by simp⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨w, hw, hVw⟩ := exists_mulVec_eq_zero_iff.2 (det_eq_zero_of_isUnit_seifertAlexander h)
    obtain ⟨c, v, γ, hc, rfl, hγ⟩ := exists_primitive hw
    have hVv : V *ᵥ v = 0 := by
      rw [mulVec_smul] at hVw
      exact (smul_eq_zero.1 hVw).resolve_left hc
    obtain ⟨m, P, Q, hPQ, hQP, hv, hS⟩ := exists_adapted_basis V Si hSi v γ hγ
    set B := Pᵀ * V * P with hB
    have hcol : ∀ i, B i (inl 0) = 0 := fun i => by
      rw [hB, transpose_mul_mul_apply, funext hv, hVv, dotProduct_zero]
    have hrow : ∀ j, B (inl 0) j = if j = inl 1 then 1 else 0 := fun j => by
      rw [hB, congr_adapted V P v hv hS, ← hB, hcol, zero_add]
    -- the skew form and the determinant of the remaining block
    set V₀ := B.toBlocks₂₂ with hV₀
    have hskew : IsUnit (B - Bᵀ).det :=
      isUnit_det_of_right_inverse (congr_skew_mul hSi P Q hPQ hQP)
    rw [det_eq_neg_mul_of_row_col (B - Bᵀ) (-1) (fun j => by simp [hrow, hcol])
      (fun i => by simp [hrow, hcol, apply_ite (fun z : ℤ => -z)])] at hskew
    have hS₀ : IsUnit (V₀ - V₀ᵀ).det := isUnit_of_mul_isUnit_right hskew
    have hB' : IsUnit B.seifertAlexander :=
      (seifertAlexander_congr_of_mul_eq_one V P Q hPQ hQP).symm.isUnit h
    rw [seifertAlexander, det_eq_neg_mul_of_row_col _ (-T 1 : ℤ[T;T⁻¹])
      (fun j => by simp [hrow, hcol, apply_ite (C : ℤ →+* ℤ[T;T⁻¹])])
      (fun i => by simp [hrow, hcol, apply_ite (C : ℤ →+* ℤ[T;T⁻¹]), mul_ite,
        apply_ite (fun z : ℤ[T;T⁻¹] => -z)])] at hB'
    have hΔ₀ : IsUnit V₀.seifertAlexander := isUnit_of_mul_isUnit_right hB'
    have hlt : m < n := by
      let e : (Fin 2 ⊕ Fin m → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
        LinearEquiv.ofLinearMap (toLin' P) (toLin' Q) (by rw [← toLin'_mul, hPQ, toLin'_one])
          (by rw [← toLin'_mul, hQP, toLin'_one])
      have : n = 2 + m := by simpa using e.finrank_eq.symm
      omega
    obtain ⟨g, P₀, Q₀, hPQ₀, hQP₀, h₀, hdet₀⟩ :=
      ih m hlt V₀ (V₀ - V₀ᵀ)⁻¹ (mul_nonsing_inv _ hS₀) hΔ₀
    -- the new basis: the kernel vector in front of the first half, its dual before the second
    let D : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ (Fin g ⊕ Fin g)) ℤ := fromBlocks 1 0 0 P₀
    let D' : Matrix (Fin 2 ⊕ (Fin g ⊕ Fin g)) (Fin 2 ⊕ Fin m) ℤ := fromBlocks 1 0 0 Q₀
    let f : (Fin 1 ⊕ Fin g) ⊕ (Fin 1 ⊕ Fin g) ≃ Fin 2 ⊕ (Fin g ⊕ Fin g) :=
      (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
    let e : Fin (1 + g) ⊕ Fin (1 + g) ≃ Fin 2 ⊕ (Fin g ⊕ Fin g) :=
      (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans f
    have hD : D * D' = 1 := by simp [D, D', fromBlocks_multiply, hPQ₀, fromBlocks_one]
    have hD' : D' * D = 1 := by simp [D, D', fromBlocks_multiply, hQP₀, fromBlocks_one]
    refine ⟨1 + g, (P * D).submatrix id e, (D' * Q).submatrix e id, ?_, ?_, ?_⟩
    · rw [submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_assoc D, hD, Matrix.one_mul, hPQ,
        submatrix_id_id]
    · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
        hQP, Matrix.one_mul, hD', submatrix_one_equiv]
    have hW : ((P * D).submatrix id e)ᵀ * V * (P * D).submatrix id e =
        (Dᵀ * B * D).submatrix e e := by
      rw [show Dᵀ * B * D = (P * D)ᵀ * V * (P * D) by
          simp only [hB, transpose_mul, Matrix.mul_assoc],
        submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_mul _ _ _ _ _ Function.bijective_id,
        submatrix_id_id]
      rfl
    rw [hW]
    set W := Dᵀ * B * D with hWdef
    have hWB : W = fromBlocks B.toBlocks₁₁ (B.toBlocks₁₂ * P₀) (P₀ᵀ * B.toBlocks₂₁)
        (P₀ᵀ * V₀ * P₀) := by
      conv_lhs => rw [hWdef, ← fromBlocks_toBlocks B]
      simp [D, fromBlocks_transpose, fromBlocks_multiply, hV₀]
    have w00 : W (inl 0) (inl 0) = 0 := by rw [hWB]; simp [toBlocks₁₁, hcol]
    have w01 : W (inl 0) (inl 1) = 1 := by rw [hWB]; simp [toBlocks₁₁, hrow]
    have w10 : W (inl 1) (inl 0) = 0 := by rw [hWB]; simp [toBlocks₁₁, hcol]
    have w0r : ∀ r, W (inl 0) (inr r) = 0 := fun r => by
      rw [hWB]; simp [toBlocks₁₂, mul_apply, hrow]
    have wr0 : ∀ r, W (inr r) (inl 0) = 0 := fun r => by
      rw [hWB]; simp [toBlocks₂₁, mul_apply, hcol]
    have wrr : ∀ r s, W (inr r) (inr s) = (P₀ᵀ * V₀ * P₀) r s := fun r s => by rw [hWB]; rfl
    have el0 : ∀ a, e (inl (Fin.castAdd g a)) = inl 0 := fun a => by
      fin_cases a
      simp [e, f, Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm]
      rfl
    have er0 : ∀ a, e (inr (Fin.castAdd g a)) = inl 1 := fun a => by
      fin_cases a
      simp [e, f, Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm]
      rfl
    have el : ∀ a, e (inl (Fin.natAdd 1 a)) = inr (inl a) := fun a => by
      simp [e, f, Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm]
    have er : ∀ a, e (inr (Fin.natAdd 1 a)) = inr (inr a) := fun a => by
      simp [e, f, Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm]
    refine ⟨?_, ?_⟩
    · ext i j
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, el0, el, w00, w0r, wr0, wrr,
          Matrix.zero_apply]
      exact congrFun (congrFun h₀ i) j
    · rw [← det_submatrix_equiv_self finSumFinEquiv]
      set N₀ := (T 1 : ℤ[T;T⁻¹]) • (P₀ᵀ * V₀ * P₀).toBlocks₁₂.map (C : ℤ →+* ℤ[T;T⁻¹]) -
        ((P₀ᵀ * V₀ * P₀).toBlocks₂₁)ᵀ.map (C : ℤ →+* ℤ[T;T⁻¹])
      have key : ∀ (N : Matrix (Fin 1 ⊕ Fin g) (Fin 1 ⊕ Fin g) ℤ[T;T⁻¹]),
          (∀ a b, N (inl a) (inl b) = T 1) → (∀ a s, N (inl a) (inr s) = 0) →
          (∀ r s, N (inr r) (inr s) = N₀ r s) → IsUnit N.det := by
        intro N h1 h2 h3
        rw [← fromBlocks_toBlocks N, show N.toBlocks₁₂ = 0 from ext h2,
          show N.toBlocks₂₂ = N₀ from ext h3, det_fromBlocks_zero₁₂, det_fin_one]
        exact (show IsUnit (N.toBlocks₁₁ 0 0) by
          rw [show N.toBlocks₁₁ 0 0 = T 1 from h1 0 0]; exact isUnit_T 1).mul hdet₀
      refine key _ (fun a b => ?_) (fun a s => ?_) (fun r s => ?_) <;>
        simp [N₀, toBlocks₁₂, toBlocks₂₁, el0, er0, el, er, w01, w10, w0r, wr0, wrr]

/-- **An adapted basis for a matrix with trivial Alexander polynomial**: `V (a, a) = 0`,
`A - B = 1` and `det (T A - B)` is a unit, for `A = V (a, b)` and `B = V (b, a)ᵀ`. -/
theorem exists_metabolic_of_isUnit_seifertAlexander {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (hV : IsUnit (V - Vᵀ).det) (h : IsUnit V.seifertAlexander) :
    ∃ (g : ℕ) (P : Matrix (Fin n) (Fin g ⊕ Fin g) ℤ) (Q : Matrix (Fin g ⊕ Fin g) (Fin n) ℤ)
      (A B : Matrix (Fin g) (Fin g) ℤ) (W₂ : Matrix (Fin g) (Fin g) ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * V * P = fromBlocks 0 A Bᵀ W₂ ∧ A - B = 1 ∧
        IsUnit ((T 1 : ℤ[T;T⁻¹]) • A.map (C : ℤ →+* ℤ[T;T⁻¹]) -
          B.map (C : ℤ →+* ℤ[T;T⁻¹])).det := by
  obtain ⟨g, P, Q, hPQ, hQP, h₀, hdet⟩ :=
    exists_isotropic_of_isUnit_seifertAlexander n V _ (mul_nonsing_inv _ hV) h
  set W := Pᵀ * V * P
  set M := W.toBlocks₁₂ - W.toBlocks₂₁ᵀ with hM
  -- at `T = 1` the unit gives the unimodularity of the difference
  have hMu : IsUnit M.det := by
    have h1 := hdet.map (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
    rw [RingHom.map_det] at h1
    convert h1 using 2
    ext i j
    simp [M, eval₂_T]
  let E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 0 M⁻¹
  let E' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 0 M
  refine ⟨g, P * E, E' * Q, W.toBlocks₁₂ * M⁻¹, W.toBlocks₂₁ᵀ * M⁻¹,
    M⁻¹ᵀ * W.toBlocks₂₂ * M⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, fromBlocks_multiply]
    simp [nonsing_inv_mul _ hMu, fromBlocks_one, hPQ]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul, fromBlocks_multiply]
    simp [mul_nonsing_inv _ hMu, fromBlocks_one]
  · rw [transpose_mul, Matrix.mul_assoc Eᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (Pᵀ * V),
      show Pᵀ * V * P = W from rfl, ← fromBlocks_toBlocks W, h₀, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [transpose_mul, Matrix.mul_assoc]
  · rw [← Matrix.sub_mul, mul_nonsing_inv _ hMu]
  · rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, ← Matrix.sub_mul, det_mul]
    refine hdet.mul ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnit_nonsing_inv_det _ hMu).map _

end Matrix
