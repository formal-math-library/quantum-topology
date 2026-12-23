/-
The block linking matrix of two disjoint surfaces gives an isometry of their forms.
-/
import Canon.Lemmas.SEquivalence.Isometry

/-!
# Isometries from a block projection

For two surfaces of a knot that meet in it only, with normals into the same side, the matrix `Q`
of blocks `S`, `X`, `Xᵀ`, `S'` of linking numbers admits `Y` with `Q Y = Q` and `Qᵀ Y = 0`.  Then
`(1 - T) X` with the inverse of the skew form of `S'` gives an isometry from the form of `S'ᵀ`
to that of `S`; so with any admissible relation the matrices `S` and `S'ᵀ` are related.

* `Matrix.hasSeifertIsometry_of_block_projection`: the isometry.
* `Matrix.IsSEquivClosed.rel_of_block_projection`: the matrices are related.
-/

open LaurentPolynomial

namespace Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {K : Type} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K]

omit [DecidableEq κ] in
/-- The inverse of a skew matrix is skew. -/
theorem transpose_skewInv {W Wi : Matrix ι ι ℤ} (h : (W - W.transpose) * Wi = 1) :
    Wi.transpose = -Wi := by
  have h' := congrArg Matrix.transpose (mul_eq_one_comm.1 h)
  rw [transpose_mul, transpose_sub, transpose_transpose, transpose_one] at h'
  have h₁ : (W - W.transpose) * -Wi.transpose = 1 := by
    rw [Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, h']
  rw [← neg_neg Wi.transpose, ← Matrix.one_mul (-Wi.transpose), ← mul_eq_one_comm.1 h,
    Matrix.mul_assoc, h₁, Matrix.mul_one]

omit [DecidableEq κ] in
/-- `(1 - T) (1 - T⁻¹) z (1 - z)` is the identity modulo the relations, for `z = W S⁻¹`. -/
theorem exists_smul_mul_seifertInv_eq_one {W Wi : Matrix ι ι ℤ}
    (hWi : (W - W.transpose) * Wi = 1) : ∃ Y,
      ((1 - T 1) * (1 - T (-1)) : ℤ[T;T⁻¹]) • (W * Wi * (1 - W * Wi)).map C =
        1 + seifertRel W * Y := by
  set c : ℤ →+* ℤ[T;T⁻¹] := C
  set z : Matrix ι ι ℤ[T;T⁻¹] := (W * Wi).map c with hz
  set E : Matrix ι ι ℤ[T;T⁻¹] := seifertRel W * Wi.map c with hE
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have h₁ : (1 - T 1 : ℤ[T;T⁻¹]) • z = 1 - E := by
    have h : z - (W.transpose * Wi).map c = 1 := by
      rw [hz, ← Matrix.map_sub _ (map_sub c), ← Matrix.sub_mul, hWi,
        Matrix.map_one c (map_zero c) (map_one c)]
    rw [hE, seifertRel, Matrix.sub_mul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← hz, sub_smul, one_smul, ← h]
    abel
  refine ⟨-Wi.map c - (T (-1) : ℤ[T;T⁻¹]) • Wi.map c +
    (T (-1) : ℤ[T;T⁻¹]) • (Wi.map c * E), ?_⟩
  have h₂ : ((1 - T 1) * (1 - T (-1)) : ℤ[T;T⁻¹]) • (z * (1 - z)) =
      -(T (-1) : ℤ[T;T⁻¹]) • (((1 - T 1 : ℤ[T;T⁻¹]) • z) *
        ((1 - T 1 : ℤ[T;T⁻¹]) • 1 - (1 - T 1 : ℤ[T;T⁻¹]) • z)) := by
    rw [← smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    linear_combination -(1 - T 1 : ℤ[T;T⁻¹]) * hT
  rw [Matrix.map_mul (L := W * Wi), Matrix.map_sub _ (map_sub c),
    Matrix.map_one c (map_zero c) (map_one c), ← hz, h₂, h₁,
    show (1 - T 1 : ℤ[T;T⁻¹]) • (1 : Matrix ι ι ℤ[T;T⁻¹]) - (1 - E) =
      E - (T 1 : ℤ[T;T⁻¹]) • 1 by rw [sub_smul, one_smul]; abel]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
    Matrix.mul_neg, Matrix.mul_smul, smul_sub, smul_smul, neg_mul, hT, neg_smul,
    one_smul, ← Matrix.mul_assoc, ← hE]
  abel

/-- **An isometry from a block projection.** -/
theorem hasSeifertIsometry_of_block_projection {S : Matrix ι ι ℤ} {S' : Matrix κ κ ℤ}
    {X : Matrix ι κ ℤ} {Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ}
    (h₁ : fromBlocks S X X.transpose S' * Y = fromBlocks S X X.transpose S')
    (h₂ : (fromBlocks S X X.transpose S').transpose * Y = 0)
    (hS : IsUnit (S - S.transpose).det) (hS' : IsUnit (S' - S'.transpose).det) :
    HasSeifertIsometry K S'.transpose S := by
  obtain ⟨Si, hSi⟩ : ∃ Si, (S - S.transpose) * Si = 1 := ⟨_, mul_nonsing_inv _ hS⟩
  obtain ⟨Wi, hWidef⟩ : ∃ Wi, Wi = -(S' - S'.transpose)⁻¹ := ⟨_, rfl⟩
  have hWi : (S'.transpose - S'.transpose.transpose) * Wi = 1 := by
    rw [transpose_transpose, hWidef, Matrix.mul_neg, ← Matrix.neg_mul, neg_sub,
      mul_nonsing_inv _ hS']
  set W := S'.transpose with hW
  have hWu : IsUnit (W - W.transpose).det :=
    IsUnit.of_mul_eq_one _ (by rw [← det_mul, hWi, det_one])
  -- the blocks of the projection
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, Y = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Y).symm⟩
  rw [fromBlocks_multiply] at h₁
  rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_zero] at h₂
  obtain ⟨p₁, p₂, p₃, p₄⟩ := fromBlocks_inj.1 h₁
  obtain ⟨q₁, q₂, q₃, q₄⟩ := fromBlocks_inj.1 h₂
  rw [transpose_transpose] at q₁ q₂
  have ha : a = Si * S := by
    rw [← Matrix.one_mul a, ← mul_eq_one_comm.1 hSi, Matrix.mul_assoc, Matrix.sub_mul,
      show S.transpose * a = -(X * c) from eq_neg_of_add_eq_zero_left q₁, sub_neg_eq_add, p₁]
  have hb : b = Si * X := by
    rw [← Matrix.one_mul b, ← mul_eq_one_comm.1 hSi, Matrix.mul_assoc, Matrix.sub_mul,
      show S.transpose * b = -(X * d) from eq_neg_of_add_eq_zero_left q₂, sub_neg_eq_add, p₂]
  have hc : c = -(Wi * X.transpose) := by
    rw [← Matrix.one_mul c, ← mul_eq_one_comm.1 hWi, Matrix.mul_assoc, Matrix.sub_mul,
      show W * c = -(X.transpose * a) from eq_neg_of_add_eq_zero_right q₃, hW, transpose_transpose,
      ← neg_add', p₃, Matrix.mul_neg]
  have hd : d = -(Wi * S') := by
    rw [← Matrix.one_mul d, ← mul_eq_one_comm.1 hWi, Matrix.mul_assoc, Matrix.sub_mul,
      show W * d = -(X.transpose * b) from eq_neg_of_add_eq_zero_right q₄, hW, transpose_transpose,
      ← neg_add', p₄, Matrix.mul_neg]
  have e₁ : S.transpose * Si * S = X * Wi * X.transpose := by
    rw [ha, hc, Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero] at q₁
    simpa [Matrix.mul_assoc] using q₁
  have e₂ : S.transpose * Si * X = X * Wi * W.transpose := by
    rw [hb, hd, Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero] at q₂
    simpa [Matrix.mul_assoc, hW] using q₂
  have e₃ : X.transpose * Si * S = W * Wi * X.transpose := by
    rw [ha, hc, Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero] at q₃
    simpa [Matrix.mul_assoc, hW] using q₃
  have e₄ : X.transpose * Si * X = W * Wi * W.transpose := by
    rw [hb, hd, Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero] at q₄
    simpa [Matrix.mul_assoc, hW] using q₄
  have hSS : S * Si - S.transpose * Si = 1 := by rw [← Matrix.sub_mul, hSi]
  have hWW : W * Wi - W.transpose * Wi = 1 := by rw [← Matrix.sub_mul, hWi]
  have hS₂ : S.transpose * Si = S * Si - 1 := by rw [← hSS, sub_sub_cancel]
  have hW₂ : W.transpose * Wi = W * Wi - 1 := by rw [← hWW, sub_sub_cancel]
  -- the two maps, before the multipliers
  set C' : ℤ →+* ℤ[T;T⁻¹] := C
  have hA : (X * Wi).map C' * seifertRel W = seifertRel S * (Si * X).map C' := by
    have h3 : X * Wi * W = S * Si * X := by
      have h := congrArg (X * ·) (mul_eq_one_comm.1 hWi)
      rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e₂,
        Matrix.mul_one, sub_eq_iff_eq_add] at h
      rw [h, sub_eq_iff_eq_add.1 hSS, Matrix.add_mul, Matrix.one_mul]
    simp only [seifertRel, C', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul]
    rw [h3, ← e₂, Matrix.mul_assoc, Matrix.mul_assoc S.transpose]
  have hB : (-(X.transpose * Si)).map C' * seifertRel S =
      seifertRel W * (-(Wi * X.transpose)).map C' := by
    have h3 : X.transpose * Si * S.transpose = W.transpose * Wi * X.transpose := by
      have h := congrArg (X.transpose * ·) (mul_eq_one_comm.1 hSi)
      rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e₃,
        Matrix.mul_one, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add] at h
      rw [← h, hW₂, Matrix.sub_mul, Matrix.one_mul]
    simp only [seifertRel, C', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, Matrix.neg_mul, Matrix.mul_neg]
    rw [e₃, h3, Matrix.mul_assoc, Matrix.mul_assoc W.transpose]
  have hprod : X * Wi * -(X.transpose * Si) = S * Si * (1 - S * Si) := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← e₁, Matrix.mul_assoc _ S, hS₂]
    noncomm_ring
  have hprod' : -(X.transpose * Si) * (X * Wi) = W * Wi * (1 - W * Wi) := by
    rw [Matrix.neg_mul, ← Matrix.mul_assoc, e₄, Matrix.mul_assoc _ W.transpose, hW₂]
    noncomm_ring
  obtain ⟨Y₁, hY₁⟩ := exists_smul_mul_seifertInv_eq_one hSi
  obtain ⟨Y₂, hY₂⟩ := exists_smul_mul_seifertInv_eq_one hWi
  refine ⟨(1 - T 1 : ℤ[T;T⁻¹]) • (X * Wi).map C',
    (1 - T (-1) : ℤ[T;T⁻¹]) • (-(X.transpose * Si)).map C',
    ⟨(1 - T 1 : ℤ[T;T⁻¹]) • (Si * X).map C', ?_⟩,
    ⟨(1 - T (-1) : ℤ[T;T⁻¹]) • (-(Wi * X.transpose)).map C', ?_⟩, ⟨Y₁, ?_⟩, ⟨Y₂, ?_⟩,
    -((1 - T 1) * T (-1) : ℤ[T;T⁻¹]) • Y₂.map invert, ?_⟩
  · rw [Matrix.smul_mul, hA, Matrix.mul_smul]
  · rw [Matrix.smul_mul, hB, Matrix.mul_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, hprod, hY₁]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (1 - T (-1) : ℤ[T;T⁻¹]),
      ← Matrix.map_mul, hprod', hY₂]
  · -- the forms: pull the inverse of the form of `W` to the left
    have hcbar : ∀ {α β : Type} (M : Matrix α β ℤ), (M.map C').map invert = M.map C' :=
      fun M => Matrix.ext fun i j => by simp [C']
    have hleft : ((X * Wi).map C' |>.map (algebraMap ℤ[T;T⁻¹] K)).transpose * (seifertForm K S)⁻¹ =
        (seifertForm K W)⁻¹ * (((Si * X).map C').map (algebraMap ℤ[T;T⁻¹] K)).transpose := by
      have h : seifertForm K W * ((X * Wi).map C' |>.map (algebraMap ℤ[T;T⁻¹] K)).transpose =
          (((Si * X).map C').map (algebraMap ℤ[T;T⁻¹] K)).transpose * seifertForm K S := by
        rw [seifertForm, seifertForm, Matrix.neg_mul, Matrix.mul_neg, ← transpose_mul,
          ← transpose_mul, ← Matrix.map_mul, ← Matrix.map_mul, hA]
      rw [← nonsing_inv_mul_cancel_left _ ((X * Wi).map C' |>.map (algebraMap ℤ[T;T⁻¹] K)).transpose
          (isUnit_det_seifertForm K hWu), h, Matrix.mul_assoc,
        mul_nonsing_inv_cancel_right _ _ (isUnit_det_seifertForm K hS)]
    have hconj : (1 : Matrix κ κ ℤ[T;T⁻¹]) -
        ((1 - T 1) * (1 - T (-1)) : ℤ[T;T⁻¹]) • (W * Wi * (1 - W * Wi)).map C =
        (T (-1) : ℤ[T;T⁻¹]) • ((seifertRel W).transpose * Y₂.map invert) := by
      have h := congrArg (fun M : Matrix κ κ ℤ[T;T⁻¹] => M.map invert) hY₂
      rw [map_smul_of_mul (map_mul invert), map_invert_add, map_invert_mul, map_invert_seifertRel,
        hcbar, Matrix.map_one _ (map_zero invert) (map_one invert), neg_smul, Matrix.neg_mul,
        Matrix.smul_mul, map_mul invert, map_sub invert, map_sub invert, map_one invert, invert_T,
        invert_T, neg_neg, mul_comm] at h
      rw [h]
      abel
    have hXX : ((Si * X).transpose * (X * Wi)) = W * Wi * (1 - W * Wi) := by
      rw [transpose_mul, transpose_skewInv hSi, Matrix.mul_neg, hprod']
    rw [seifertFormPairing_smul, map_sub invert, map_one invert, invert_T, seifertFormPairing,
      seifertFormPairing, hcbar, hleft, Matrix.map_one _ (map_zero invert) (map_one invert),
      Matrix.map_one _ (map_zero (algebraMap ℤ[T;T⁻¹] K))
        (map_one (algebraMap ℤ[T;T⁻¹] K)), transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, ← transpose_map, ← Matrix.map_mul, ← transpose_map, ← Matrix.map_mul, hXX,
      ← map_mul (algebraMap ℤ[T;T⁻¹] K),
      smul_comm, ← Matrix.mul_smul, ← map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)), ← smul_sub]
    nth_rewrite 1 [← Matrix.mul_one (seifertForm K W)⁻¹]
    rw [← Matrix.mul_sub,
      ← Matrix.map_one _ (map_zero (algebraMap ℤ[T;T⁻¹] K)) (map_one (algebraMap ℤ[T;T⁻¹] K)),
      ← Matrix.map_sub _ (map_sub (algebraMap ℤ[T;T⁻¹] K)), show C' = C from rfl, hconj,
      map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)), Matrix.map_mul, transpose_map,
      show ((seifertRel W).map (algebraMap ℤ[T;T⁻¹] K)).transpose = -seifertForm K W from
        (neg_neg _).symm,
      Matrix.neg_mul, smul_neg, Matrix.mul_neg, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ (isUnit_det_seifertForm K hWu), smul_neg, smul_smul,
      map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)), map_neg, map_mul, neg_smul]

namespace IsSEquivClosed

variable {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
  (hR : IsSEquivClosed R)

include hR in
/-- **A block projection relates the matrices.** -/
theorem rel_of_block_projection {S : Matrix ι ι ℤ} {S' : Matrix κ κ ℤ}
    {X : Matrix ι κ ℤ} {Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ}
    (h₁ : fromBlocks S X X.transpose S' * Y = fromBlocks S X X.transpose S')
    (h₂ : (fromBlocks S X X.transpose S').transpose * Y = 0)
    (hS : IsUnit (S - S.transpose).det) (hS' : IsUnit (S' - S'.transpose).det) :
    R S S'.transpose := by
  refine hR.symm (hR.rel_of_hasSeifertIsometry (K := FractionRing ℤ[T;T⁻¹]) ?_ hS
    (hasSeifertIsometry_of_block_projection h₁ h₂ hS hS'))
  rw [transpose_transpose, ← neg_sub, det_neg]
  exact (isUnit_one.neg.pow _).mul hS'

end IsSEquivClosed

end Matrix
