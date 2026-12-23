import Canon.Lemmas.YangBaxter.ColoredJones
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Enhanced Yang–Baxter operators given by matrices

An enhanced Yang–Baxter operator on a complex vector space `V` with a basis `e` is given by the
matrix of `R` in the basis `e_a ⊗ e_b`, the matrix of `μ` in the basis `e` and the two scalars.
This file translates the axioms into identities between these matrices, in both directions.

## Main definitions

* `YangBaxter.EnhancedYangBaxterOperator.ofMatrix`: the enhanced Yang–Baxter operator with
  given matrices of `R`, `R⁻¹`, `μ`, `μ⁻¹` in a basis and given scalars, from the matrix forms
  of the axioms.

## Main results

* `YangBaxter.toMatrix_partialTraceRight_comp_lTensor`: the entries of the partial trace of
  `X (id ⊗ μ)` over the second factor.
* `YangBaxter.EnhancedYangBaxterOperator.sum_toMatrix_R_mul_toMatrix_μ`,
  `YangBaxter.EnhancedYangBaxterOperator.sum_toMatrix_R_symm_mul_toMatrix_μ`: the two partial
  trace axioms of an enhanced Yang–Baxter operator as sums of entries.
* `YangBaxter.EnhancedYangBaxterOperator.toMatrix_R_symm`: the matrix of `R⁻¹` is the inverse of
  the matrix of `R`.
* `YangBaxter.EnhancedYangBaxterOperator.toMatrix_R_mul_kronecker`: the matrix of `R` commutes
  with the Kronecker square of the matrix of `μ`.
* `YangBaxter.EnhancedYangBaxterOperator.matL_toMatrix_R_braid`: the Yang–Baxter equation for
  the matrix of `R` on three tensor factors.
* `YangBaxter.EnhancedYangBaxterOperator.braidRep_mk_toMatrix`,
  `YangBaxter.EnhancedYangBaxterOperator.invariant_mk_toMatrix`: the braid operators and the
  braid invariant in terms of the matrices.
-/

open TensorProduct

open scoped Kronecker

namespace YangBaxter

section Basis

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (e : Module.Basis ι ℂ V)

/-- An endomorphism of the tensor square is the endomorphism with its matrix. -/
theorem op₂_toMatrix (X : Module.End ℂ (V ⊗[ℂ] V)) :
    BMW.op₂ e (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) X) = X :=
  Matrix.toLin_toMatrix (e.tensorProduct e) (e.tensorProduct e) X

/-- The matrix of `id ⊗ μ` in the basis `e_a ⊗ e_b`. -/
theorem toMatrix_lTensor (μ : Module.End ℂ V) :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) (LinearMap.lTensor V μ) =
      (1 : Matrix ι ι ℂ) ⊗ₖ LinearMap.toMatrix e e μ := by
  have h := TensorProduct.toMatrix_map e e e e (LinearMap.id : V →ₗ[ℂ] V) μ
  rw [LinearMap.toMatrix_id] at h
  exact h

/-- The Yang–Baxter equation for the endomorphism with matrix `M` in the basis `e_a ⊗ e_b` is
the braid relation between the matrices of `M` on the first two and on the last two of three
indices. -/
theorem yang_baxter_op₂_iff (M : Matrix (ι × ι) (ι × ι) ℂ) :
    LinearMap.rTensor V (BMW.op₂ e M) ∘ₗ lTensorAssoc ℂ V (BMW.op₂ e M) ∘ₗ
        LinearMap.rTensor V (BMW.op₂ e M) =
      lTensorAssoc ℂ V (BMW.op₂ e M) ∘ₗ LinearMap.rTensor V (BMW.op₂ e M) ∘ₗ
        lTensorAssoc ℂ V (BMW.op₂ e M) ↔
    BMW.Datum.matL M * BMW.Datum.matR M * BMW.Datum.matL M =
      BMW.Datum.matR M * BMW.Datum.matL M * BMW.Datum.matR M := by
  rw [BMW.rTensor_op₂, BMW.lTensorAssoc_op₂, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, ← mul_assoc, ← mul_assoc]
  exact (BMW.op₃ e).injective.eq_iff

variable [FiniteDimensional ℂ V]

/-- The entries of the partial trace over the second factor of `X (id ⊗ μ)`, for an
endomorphism `X` of the tensor square of `V` and an endomorphism `μ` of `V`: the entry in row `a`
and column `a'` is the sum of `X^{a x}_{a' y} μ^y_x` over `x` and `y`. -/
theorem toMatrix_partialTraceRight_comp_lTensor (X : Module.End ℂ (V ⊗[ℂ] V))
    (μ : Module.End ℂ V) (a a' : ι) :
    LinearMap.toMatrix e e (partialTraceRight ℂ V V (X ∘ₗ LinearMap.lTensor V μ)) a a' =
      ∑ x, ∑ y, LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) X (a, x) (a', y) *
        LinearMap.toMatrix e e μ y x := by
  rw [toMatrix_partialTraceRight e e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.toMatrix_comp (e.tensorProduct e) (e.tensorProduct e) (e.tensorProduct e),
    toMatrix_lTensor, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a']
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  · intro p _ hp
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

namespace EnhancedYangBaxterOperator

variable (S : EnhancedYangBaxterOperator V)

/-- The matrix of `R⁻¹` is a right inverse of the matrix of `R`. -/
theorem toMatrix_R_mul_toMatrix_R_symm :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap *
      LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]

/-- The matrix of `R⁻¹` is the inverse of the matrix of `R`. -/
theorem toMatrix_R_symm :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.symm.toLinearMap =
      (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)⁻¹ :=
  (Matrix.inv_eq_right_inv (S.toMatrix_R_mul_toMatrix_R_symm e)).symm

/-- The matrix of `R` commutes with the Kronecker square of the matrix of `μ`. -/
theorem toMatrix_R_mul_kronecker :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap *
        (LinearMap.toMatrix e e S.μ.toLinearMap ⊗ₖ LinearMap.toMatrix e e S.μ.toLinearMap) =
      (LinearMap.toMatrix e e S.μ.toLinearMap ⊗ₖ LinearMap.toMatrix e e S.μ.toLinearMap) *
        LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap := by
  rw [← TensorProduct.toMatrix_map e e e e, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp, S.comm]

/-- The Yang–Baxter equation for the matrix of `R`: the braid relation between the matrices of
`R` on the first two and on the last two of three indices. -/
theorem matL_toMatrix_R_braid :
    BMW.Datum.matL
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap) *
        BMW.Datum.matR
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap) *
        BMW.Datum.matL
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap) =
      BMW.Datum.matR
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap) *
        BMW.Datum.matL
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap) *
        BMW.Datum.matR
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap) := by
  rw [← yang_baxter_op₂_iff e, op₂_toMatrix]
  exact S.yang_baxter

/-- The first partial trace axiom in entries: the sum of `R^{a x}_{a' y} μ^y_x` over `x` and
`y` is `a b` if `a = a'` and zero otherwise. -/
theorem sum_toMatrix_R_mul_toMatrix_μ (a a' : ι) :
    ∑ x, ∑ y, LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap (a, x)
        (a', y) * LinearMap.toMatrix e e S.μ.toLinearMap y x =
      if a = a' then (S.a : ℂ) * (S.b : ℂ) else 0 := by
  rw [← toMatrix_partialTraceRight_comp_lTensor, S.trace_R, map_smul, LinearMap.toMatrix_id,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The second partial trace axiom in entries: the sum of `(R⁻¹)^{a x}_{a' y} μ^y_x` over `x`
and `y` is `a⁻¹ b` if `a = a'` and zero otherwise. -/
theorem sum_toMatrix_R_symm_mul_toMatrix_μ (a a' : ι) :
    ∑ x, ∑ y, LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.symm.toLinearMap
        (a, x) (a', y) * LinearMap.toMatrix e e S.μ.toLinearMap y x =
      if a = a' then (S.a : ℂ)⁻¹ * (S.b : ℂ) else 0 := by
  rw [← toMatrix_partialTraceRight_comp_lTensor, S.trace_R_symm, map_smul,
    LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/-- The enhanced Yang–Baxter operator on a space `V` with basis `e` whose `R` has the matrix `M`
in the basis `e_a ⊗ e_b`, whose `μ` has the matrix `U` in the basis `e` and whose scalars are
`a` and `b`, from the matrix forms of the axioms: `M'` and `U'` are inverse to `M` and `U`, the
matrices of `M` on the first two and on the last two of three indices satisfy the braid
relation, `M` commutes with the Kronecker square of `U`, and the sums of `M^{i x}_{k y} U^y_x`
and of `M'^{i x}_{k y} U^y_x` over `x`, `y` are `a b δ_{ik}` and `a⁻¹ b δ_{ik}`. -/
noncomputable def ofMatrix (M M' : Matrix (ι × ι) (ι × ι) ℂ) (U U' : Matrix ι ι ℂ) (a b : ℂˣ)
    (hM : M * M' = 1) (hM' : M' * M = 1) (hU : U * U' = 1) (hU' : U' * U = 1)
    (hbraid : BMW.Datum.matL M * BMW.Datum.matR M * BMW.Datum.matL M =
      BMW.Datum.matR M * BMW.Datum.matL M * BMW.Datum.matR M)
    (hcomm : M * (U ⊗ₖ U) = (U ⊗ₖ U) * M)
    (htr : ∀ i k, ∑ x, ∑ y, M (i, x) (k, y) * U y x = if i = k then (a : ℂ) * (b : ℂ) else 0)
    (htr' : ∀ i k, ∑ x, ∑ y, M' (i, x) (k, y) * U y x =
      if i = k then (a : ℂ)⁻¹ * (b : ℂ) else 0) :
    EnhancedYangBaxterOperator V where
  R := LinearEquiv.ofLinearMap (BMW.op₂ e M) (BMW.op₂ e M')
    (by rw [← Module.End.mul_eq_comp, ← map_mul, hM, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, hM', map_one]; rfl)
  μ := LinearEquiv.ofLinearMap (Matrix.toLin e e U) (Matrix.toLin e e U')
    (by rw [← Matrix.toLin_mul e e e, hU, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul e e e, hU', Matrix.toLin_one])
  a := a
  b := b
  yang_baxter := (yang_baxter_op₂_iff e M).mpr hbraid
  comm := by
    apply (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)).injective
    change LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)
        (BMW.op₂ e M ∘ₗ TensorProduct.map (Matrix.toLin e e U) (Matrix.toLin e e U)) =
      LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)
        (TensorProduct.map (Matrix.toLin e e U) (Matrix.toLin e e U) ∘ₗ BMW.op₂ e M)
    rw [LinearMap.toMatrix_comp (e.tensorProduct e) (e.tensorProduct e) (e.tensorProduct e),
      LinearMap.toMatrix_comp (e.tensorProduct e) (e.tensorProduct e) (e.tensorProduct e),
      TensorProduct.toMatrix_map e e e e, BMW.Datum.toMatrix_op₂, LinearMap.toMatrix_toLin, hcomm]
  trace_R := by
    apply (LinearMap.toMatrix e e).injective
    ext i k
    change LinearMap.toMatrix e e (partialTraceRight ℂ V V
        (BMW.op₂ e M ∘ₗ LinearMap.lTensor V (Matrix.toLin e e U))) i k = _
    rw [toMatrix_partialTraceRight_comp_lTensor, BMW.Datum.toMatrix_op₂, LinearMap.toMatrix_toLin,
      htr, map_smul, LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  trace_R_symm := by
    apply (LinearMap.toMatrix e e).injective
    ext i k
    change LinearMap.toMatrix e e (partialTraceRight ℂ V V
        (BMW.op₂ e M' ∘ₗ LinearMap.lTensor V (Matrix.toLin e e U))) i k = _
    rw [toMatrix_partialTraceRight_comp_lTensor, BMW.Datum.toMatrix_op₂, LinearMap.toMatrix_toLin,
      htr', map_smul, LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]

section OfMatrix

variable (M M' : Matrix (ι × ι) (ι × ι) ℂ) (U U' : Matrix ι ι ℂ) (a b : ℂˣ)
  (hM : M * M' = 1) (hM' : M' * M = 1) (hU : U * U' = 1) (hU' : U' * U = 1)
  (hbraid : BMW.Datum.matL M * BMW.Datum.matR M * BMW.Datum.matL M =
    BMW.Datum.matR M * BMW.Datum.matL M * BMW.Datum.matR M)
  (hcomm : M * (U ⊗ₖ U) = (U ⊗ₖ U) * M)
  (htr : ∀ i k, ∑ x, ∑ y, M (i, x) (k, y) * U y x = if i = k then (a : ℂ) * (b : ℂ) else 0)
  (htr' : ∀ i k, ∑ x, ∑ y, M' (i, x) (k, y) * U y x =
    if i = k then (a : ℂ)⁻¹ * (b : ℂ) else 0)

/-- The matrix of the `R` of `ofMatrix` is `M`. -/
theorem toMatrix_ofMatrix_R :
    LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)
        (ofMatrix e M M' U U' a b hM hM' hU hU' hbraid hcomm htr htr').R.toLinearMap = M :=
  LinearMap.toMatrix_toLin (e.tensorProduct e) (e.tensorProduct e) M

/-- The matrix of the `μ` of `ofMatrix` is `U`. -/
theorem toMatrix_ofMatrix_μ :
    LinearMap.toMatrix e e
        (ofMatrix e M M' U U' a b hM hM' hU hU' hbraid hcomm htr htr').μ.toLinearMap = U :=
  LinearMap.toMatrix_toLin e e U

end OfMatrix

end EnhancedYangBaxterOperator

end Basis

section Letter

variable {k : Type*} [Semiring k] {N : ℕ}

/-- On three strands the matrix of the generator `σ₀` is the matrix of `R` on the sites `0` and
`1`. -/
theorem letterMatrix_three_zero_eq_pair (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    letterMatrix R R' 3 (0, true) = SiteMatrix.pair (0 : Fin 3) 1 R := by
  ext b a
  have hc : (∀ j : Fin 3, j.val ≠ ((0 : Fin (3 - 1)) : ℕ) →
      j.val ≠ ((0 : Fin (3 - 1)) : ℕ) + 1 → b j = a j) ↔
      ∀ l : Fin 3, l ≠ 0 → l ≠ 1 → b l = a l := by
    refine forall_congr' fun l => ?_
    fin_cases l <;> simp
  rw [letterMatrix, SiteMatrix.pair_apply]
  by_cases h : ∀ l : Fin 3, l ≠ 0 → l ≠ 1 → b l = a l
  · rw [if_pos (hc.mpr h), if_pos h]
    rfl
  · rw [if_neg fun h' => h (hc.mp h'), if_neg h]

/-- On three strands the matrix of the generator `σ₁` is the matrix of `R` on the sites `1` and
`2`. -/
theorem letterMatrix_three_one_eq_pair (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    letterMatrix R R' 3 (1, true) = SiteMatrix.pair (1 : Fin 3) 2 R := by
  ext b a
  have hc : (∀ j : Fin 3, j.val ≠ ((1 : Fin (3 - 1)) : ℕ) →
      j.val ≠ ((1 : Fin (3 - 1)) : ℕ) + 1 → b j = a j) ↔
      ∀ l : Fin 3, l ≠ 1 → l ≠ 2 → b l = a l := by
    refine forall_congr' fun l => ?_
    fin_cases l <;> simp
  rw [letterMatrix, SiteMatrix.pair_apply]
  by_cases h : ∀ l : Fin 3, l ≠ 1 → l ≠ 2 → b l = a l
  · rw [if_pos (hc.mpr h), if_pos h]
    rfl
  · rw [if_neg fun h' => h (hc.mp h'), if_neg h]

end Letter

/-- The braid relation between the matrices of `M` on the first two and on the last two of
three indices follows from the equality of the matrices of the words `σ₀ σ₁ σ₀` and `σ₁ σ₀ σ₁`
on three strands. -/
theorem matL_braid_of_wordMatrix {N : ℕ} {M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (h : wordMatrix M M' 3 [(0, true), (1, true), (0, true)] =
      wordMatrix M M' 3 [(1, true), (0, true), (1, true)]) :
    BMW.Datum.matL M * BMW.Datum.matR M * BMW.Datum.matL M =
      BMW.Datum.matR M * BMW.Datum.matL M * BMW.Datum.matR M := by
  have h1 : SiteMatrix.pair (0 : Fin 3) 1 M * SiteMatrix.pair 1 2 M * SiteMatrix.pair 0 1 M =
      SiteMatrix.pair 1 2 M * SiteMatrix.pair 0 1 M * SiteMatrix.pair 1 2 M := by
    simpa only [wordMatrix_cons, wordMatrix_nil, mul_one, ← mul_assoc,
      letterMatrix_three_zero_eq_pair, letterMatrix_three_one_eq_pair] using h
  exact (yang_baxter_op₂_iff (Pi.basisFun ℂ (Fin N)) M).mp (yang_baxter_ofPairMatrix h1)

/-- The matrix of the `m`-th tensor power of an endomorphism in the basis of pure tensors of
basis vectors: an entry is the product of the entries of the matrix of the endomorphism. -/
theorem toMatrix_piTensorProduct_map {F : Type*} [Field F] {N : ℕ} {V : Type*} [AddCommGroup V]
    [Module F V] (b : Module.Basis (Fin N) F V) (m : ℕ) (f : Module.End F V) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b) (PiTensorProduct.map fun _ : Fin m => f) =
      Matrix.of fun p q : Fin m → Fin N => ∏ j, LinearMap.toMatrix b b f (p j) (q j) := by
  ext p q
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply, Matrix.of_apply]
  exact Finset.prod_congr rfl fun j _ => (LinearMap.toMatrix_apply b b f (p j) (q j)).symm

namespace EnhancedYangBaxterOperator

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (e : Module.Basis (Fin N) ℂ V) (S : EnhancedYangBaxterOperator V)

/-- The operator of the braid of a word, for an enhanced Yang–Baxter operator on a space with a
basis, has the matrix of the word for the matrix of `R` and its inverse, in the basis of pure
tensors of basis vectors. -/
theorem braidRep_mk_toMatrix (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    ((S.braidRep m (Braid.BraidGroup.mk m (FreeGroup.mk w)) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^m V)) : Module.End ℂ (⨂[ℂ]^m V)) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => e)
        (Basis.piTensorProduct fun _ : Fin m => e)
        (wordMatrix (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)
          (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)⁻¹ m w) :=
  S.braidRep_mk e _ _ (op₂_toMatrix e _).symm
    (by rw [← S.toMatrix_R_symm e]; exact (op₂_toMatrix e _).symm) m w

/-- The matrix of the word of a braid, for the matrix of `R` and its inverse, depends only on
the braid. -/
theorem wordMatrix_toMatrix_R_congr {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    wordMatrix (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)
        (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)⁻¹ m w =
      wordMatrix (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)
        (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)⁻¹ m w' := by
  have h1 := S.braidRep_mk_toMatrix e m w
  rw [h, S.braidRep_mk_toMatrix e m w'] at h1
  exact ((Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => e)
    (Basis.piTensorProduct fun _ : Fin m => e)).injective h1).symm

/-- The number that an enhanced Yang–Baxter operator on a space with a basis attaches to the
braid of a word is `a^{-w} b^{-m}` times the trace of the matrix of the word times the tensor
power of the matrix of `μ`, where `w` is the exponent sum of the word and `m` the number of
strands. -/
theorem invariant_mk_toMatrix (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    S.invariant (Braid.BraidGroup.mk m (FreeGroup.mk w)) =
      (S.a : ℂ) ^ (-wordExponent w) * (S.b : ℂ) ^ (-(m : ℤ)) *
        (wordMatrix (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)
            (LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap)⁻¹ m w *
          Matrix.of fun p q : Fin m → Fin N =>
            ∏ j, LinearMap.toMatrix e e S.μ.toLinearMap (p j) (q j)).trace := by
  unfold invariant
  rw [S.braidRep_mk_toMatrix e m w, ← ColoredJones.wordExponent_eq_exponentSum,
    LinearMap.trace_eq_matrix_trace ℂ (Basis.piTensorProduct fun _ : Fin m => e),
    LinearMap.toMatrix_comp _ (Basis.piTensorProduct fun _ : Fin m => e) _,
    LinearMap.toMatrix_toLin, toMatrix_piTensorProduct_map]
  rfl

end EnhancedYangBaxterOperator

end YangBaxter
