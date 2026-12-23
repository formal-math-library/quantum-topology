import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.YangBaxter.Operators
import Canon.Lemmas.YangBaxter.PartialTraceBasis
import Canon.Lemmas.YangBaxter.Values
import Canon.Lemmas.YangBaxter.WordOperator
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Braiding

/-!
# The enhanced Yang–Baxter operators of the coloured Jones polynomials

For every `n` the braiding of quantum `sl₂` on the tensor square of the Weyl module of highest
weight `n` (dimension `N = n + 1`) gives an enhanced Yang–Baxter operator on `ℂ^N`; rescaled and
written in another basis it is the operator `(R, μ, q ^ ((N² - 1) / 4), 1)` whose `R`-matrix is
given by the explicit formula of Kirby–Melvin and whose invariant is the coloured Jones
polynomial. This file builds these operators from the matrices of
`Canon.Lemmas.QuantumGroup.Sl2RMatrix.Braiding`, where the braid relation and the partial
quantum traces of the braiding are proved.

## Main definitions

* `YangBaxter.ofPairMatrix`: the endomorphism of `(I → ℂ) ⊗ (I → ℂ)` with a given matrix in the
  basis `e_a ⊗ e_b`.
* `YangBaxter.diagEquiv`: a diagonal automorphism of `I → ℂ`.
* `YangBaxter.weylOperator n v`: the enhanced Yang–Baxter operator of the Weyl module of highest
  weight `n` in its divided-power basis.
* `YangBaxter.EnhancedYangBaxterOperator.scale`, `YangBaxter.EnhancedYangBaxterOperator.conj`:
  rescaling of the `R`-matrix and change of basis.
* `YangBaxter.coloredJonesOperator n s`: the operator of the coloured Jones polynomial of
  dimension `n + 1`, for a fourth root `s` of the variable `q`.

## Main results

* `YangBaxter.yang_baxter_ofPairMatrix`: the Yang–Baxter equation from the braid relation
  between matrices on three sites.
* `YangBaxter.coloredJonesOperator_R_tmul`: the entries of the `R`-matrix.
* `YangBaxter.coloredJonesOperator_trace_μ_mul`: `tr μ = {N} / {1}`.
* `YangBaxter.EnhancedYangBaxterOperator.invariant_scale`: rescaling the `R`-matrix does not
  change the invariant of a braid.
* `YangBaxter.coloredJonesOperator_invariant_unknot`: the invariant of the unknot is
  `{N} / {1}`.
* `YangBaxter.EnhancedYangBaxterOperator.conj_invariant`: a change of basis does not change the
  invariant of a braid.
* `YangBaxter.coloredJonesOperator_invariant_eq_unnormalized`: the invariant of the coloured
  Jones operator on the braid of a word is the value at `T = s⁻¹` of the coloured Jones
  polynomial `ColoredJones.unnormalized` of the word.
* `YangBaxter.coloredJonesOperator_invariant_mul`: it is `{N} / {1}` times the normalised
  coloured Jones polynomial.
* `YangBaxter.coloredJonesOperator_invariant_eq_zero`: it vanishes on every braid when `q` is a
  primitive `N`-th root of unity.
-/

open TensorProduct

namespace YangBaxter

section Bridge

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The basis `e_a ⊗ e_b` of the tensor square of `I → ℂ`, indexed by the pairs `(a, b)`. -/
noncomputable def pairBasis (I : Type*) [Fintype I] [DecidableEq I] :
    Module.Basis (I × I) ℂ ((I → ℂ) ⊗[ℂ] (I → ℂ)) :=
  (Pi.basisFun ℂ I).tensorProduct (Pi.basisFun ℂ I)

/-- The basis `pairBasis` is the tensor product of the standard basis with itself. -/
theorem pairBasis_eq :
    pairBasis I = (Pi.basisFun ℂ I).tensorProduct (Pi.basisFun ℂ I) :=
  rfl

/-- The vectors of `pairBasis` are the tensors `e_a ⊗ e_b`. -/
theorem pairBasis_apply (p : I × I) :
    pairBasis I p = (Pi.single p.1 (1 : ℂ) : I → ℂ) ⊗ₜ[ℂ] (Pi.single p.2 (1 : ℂ) : I → ℂ) := by
  simp [pairBasis, Module.Basis.tensorProduct_apply']

/-- The endomorphism of the tensor square of `I → ℂ` with the matrix `M` in the basis
`e_a ⊗ e_b`: it sends `e_a ⊗ e_b` to `∑ M (c, d) (a, b) • e_c ⊗ e_d`. -/
noncomputable def ofPairMatrix :
    Matrix (I × I) (I × I) ℂ ≃ₐ[ℂ] Module.End ℂ ((I → ℂ) ⊗[ℂ] (I → ℂ)) :=
  Matrix.toLinAlgEquiv (pairBasis I)

/-- The endomorphism with matrix `M` on the basis tensors. -/
theorem ofPairMatrix_tmul (M : Matrix (I × I) (I × I) ℂ) (a b : I) :
    ofPairMatrix M ((Pi.single a (1 : ℂ) : I → ℂ) ⊗ₜ[ℂ] (Pi.single b (1 : ℂ) : I → ℂ)) =
      ∑ p : I × I, M p (a, b) •
        ((Pi.single p.1 (1 : ℂ) : I → ℂ) ⊗ₜ[ℂ] (Pi.single p.2 (1 : ℂ) : I → ℂ)) := by
  have h := Matrix.toLinAlgEquiv_self (pairBasis I) M (a, b)
  simp only [pairBasis_apply] at h
  exact h

/-- The labellings of three sites are the triples of labels. -/
def tripleIndexEquiv (I : Type*) : (Fin 3 → I) ≃ (I × I) × I where
  toFun x := ((x 0, x 1), x 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv x := by
    funext l
    fin_cases l <;> rfl
  right_inv p := rfl

/-- The basis `(e_a ⊗ e_b) ⊗ e_c` of the triple tensor product of `I → ℂ`, indexed by the
labellings of three sites. -/
noncomputable def tripleBasis (I : Type*) [Fintype I] [DecidableEq I] :
    Module.Basis (Fin 3 → I) ℂ (((I → ℂ) ⊗[ℂ] (I → ℂ)) ⊗[ℂ] (I → ℂ)) :=
  ((pairBasis I).tensorProduct (Pi.basisFun ℂ I)).reindex (tripleIndexEquiv I).symm

/-- The vectors of `tripleBasis` are the tensors `(e_a ⊗ e_b) ⊗ e_c`. -/
theorem tripleBasis_apply (x : Fin 3 → I) :
    tripleBasis I x = ((Pi.single (x 0) (1 : ℂ) : I → ℂ) ⊗ₜ[ℂ] (Pi.single (x 1) (1 : ℂ) : I → ℂ))
      ⊗ₜ[ℂ] (Pi.single (x 2) (1 : ℂ) : I → ℂ) := by
  simp only [tripleBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    Module.Basis.tensorProduct_apply', pairBasis_apply, Pi.basisFun_apply]
  rfl

omit [DecidableEq I] in
/-- A sum over the labellings of three sites is a triple sum. -/
theorem sum_tripleBasis {M : Type*} [AddCommMonoid M] (g : (Fin 3 → I) → M) :
    ∑ x : Fin 3 → I, g x = ∑ a : I, ∑ b : I, ∑ c : I, g ![a, b, c] := by
  rw [← (tripleIndexEquiv I).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- In the basis `tripleBasis`, the operator `X ⊗ id` has the matrix of `X` on the sites `0`
and `1`. -/
theorem toLin_pair_zero_one (M : Matrix (I × I) (I × I) ℂ) :
    Matrix.toLinAlgEquiv (tripleBasis I) (SiteMatrix.pair 0 1 M) =
      LinearMap.rTensor (I → ℂ) (ofPairMatrix M) := by
  refine (tripleBasis I).ext fun x => ?_
  rw [Matrix.toLinAlgEquiv_self, sum_tripleBasis, tripleBasis_apply, LinearMap.rTensor_tmul,
    ofPairMatrix_tmul, TensorProduct.sum_tmul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (x 2)]
  · rw [tripleBasis_apply, SiteMatrix.pair_apply, if_pos, TensorProduct.smul_tmul']
    · rfl
    · intro l h0 h1
      fin_cases l
      · exact absurd rfl h0
      · exact absurd rfl h1
      · rfl
  · intro c _ hc
    rw [SiteMatrix.pair_apply, if_neg, zero_smul]
    intro h
    exact hc (h 2 (by decide) (by decide))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- In the basis `tripleBasis`, the operator `id ⊗ X` has the matrix of `X` on the sites `1`
and `2`. -/
theorem toLin_pair_one_two (M : Matrix (I × I) (I × I) ℂ) :
    Matrix.toLinAlgEquiv (tripleBasis I) (SiteMatrix.pair 1 2 M) =
      lTensorAssoc ℂ (I → ℂ) (ofPairMatrix M) := by
  refine (tripleBasis I).ext fun x => ?_
  rw [Matrix.toLinAlgEquiv_self, sum_tripleBasis, tripleBasis_apply]
  simp only [lTensorAssoc, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, ofPairMatrix_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x 0)]
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [tripleBasis_apply, SiteMatrix.pair_apply, if_pos]
    · rfl
    · intro l h1 h2
      fin_cases l
      · rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [SiteMatrix.pair_apply, if_neg, zero_smul]
    intro h
    exact ha (h 0 (by decide) (by decide))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The braid form of the Yang–Baxter equation for the endomorphism with matrix `M` follows
from the braid relation between the matrices of `M` on the sites `(0, 1)` and `(1, 2)` of a
triple tensor product. -/
theorem yang_baxter_ofPairMatrix {M : Matrix (I × I) (I × I) ℂ}
    (h : SiteMatrix.pair (0 : Fin 3) 1 M * SiteMatrix.pair 1 2 M * SiteMatrix.pair 0 1 M =
      SiteMatrix.pair 1 2 M * SiteMatrix.pair 0 1 M * SiteMatrix.pair 1 2 M) :
    LinearMap.rTensor (I → ℂ) (ofPairMatrix M) ∘ₗ lTensorAssoc ℂ (I → ℂ) (ofPairMatrix M) ∘ₗ
        LinearMap.rTensor (I → ℂ) (ofPairMatrix M) =
      lTensorAssoc ℂ (I → ℂ) (ofPairMatrix M) ∘ₗ LinearMap.rTensor (I → ℂ) (ofPairMatrix M) ∘ₗ
        lTensorAssoc ℂ (I → ℂ) (ofPairMatrix M) := by
  have h1 := congrArg (Matrix.toLinAlgEquiv (tripleBasis I)) h
  simp only [map_mul, toLin_pair_zero_one, toLin_pair_one_two, Module.End.mul_eq_comp,
    LinearMap.comp_assoc] at h1
  exact h1


/-- The diagonal automorphism of `I → ℂ` with eigenvalue `d a` on the basis vector `e_a`. -/
noncomputable def diagEquiv (d : I → ℂˣ) : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) :=
  LinearEquiv.piCongrRight fun a => LinearEquiv.smulOfUnit (d a)

omit [Fintype I] [DecidableEq I] in
/-- The coordinates of the image of a vector under a diagonal automorphism. -/
theorem diagEquiv_apply (d : I → ℂˣ) (x : I → ℂ) (a : I) : diagEquiv d x a = (d a : ℂ) * x a :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The coordinates of the image of a vector under the inverse of a diagonal automorphism. -/
theorem diagEquiv_symm_apply (d : I → ℂˣ) (x : I → ℂ) (a : I) :
    (diagEquiv d).symm x a = ((d a)⁻¹ : ℂˣ) * x a :=
  rfl

omit [Fintype I] in
/-- A diagonal automorphism multiplies the basis vector `e_a` by its eigenvalue `d a`. -/
theorem diagEquiv_single (d : I → ℂˣ) (a : I) :
    diagEquiv d (Pi.single a (1 : ℂ)) = (d a : ℂ) • (Pi.single a (1 : ℂ) : I → ℂ) := by
  funext i
  rw [diagEquiv_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = a
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

omit [Fintype I] in
/-- The inverse of a diagonal automorphism multiplies the basis vector `e_a` by `(d a)⁻¹`. -/
theorem diagEquiv_symm_single (d : I → ℂˣ) (a : I) :
    (diagEquiv d).symm (Pi.single a (1 : ℂ)) =
      (((d a)⁻¹ : ℂˣ) : ℂ) • (Pi.single a (1 : ℂ) : I → ℂ) := by
  funext i
  rw [diagEquiv_symm_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = a
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- An endomorphism of the tensor square whose matrix only has non-zero entries between pairs of
labels with the same product of eigenvalues commutes with `μ ⊗ μ`, for the diagonal `μ`. -/
theorem ofPairMatrix_comp_map_diagEquiv {M : Matrix (I × I) (I × I) ℂ} (d : I → ℂˣ)
    (h : ∀ p q, M p q ≠ 0 → (d p.1 : ℂ) * (d p.2 : ℂ) = (d q.1 : ℂ) * (d q.2 : ℂ)) :
    ofPairMatrix M ∘ₗ TensorProduct.map (diagEquiv d).toLinearMap (diagEquiv d).toLinearMap =
      TensorProduct.map (diagEquiv d).toLinearMap (diagEquiv d).toLinearMap ∘ₗ ofPairMatrix M := by
  refine (pairBasis I).ext fun q => ?_
  rw [pairBasis_apply]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, diagEquiv_single,
    TensorProduct.smul_tmul_smul, map_smul, ofPairMatrix_tmul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hM : M p (q.1, q.2) = 0
  · rw [hM, zero_smul, zero_smul, smul_zero]
  · rw [smul_smul, smul_smul, ← h p (q.1, q.2) hM, mul_comm]

/-- The partial trace over the second factor of `X (id ⊗ μ)`, for the endomorphism `X` with
matrix `M` and the diagonal `μ`, is a scalar as soon as the corresponding sums of entries of `M`
are. -/
theorem partialTraceRight_ofPairMatrix {M : Matrix (I × I) (I × I) ℂ} (d : I → ℂˣ) (c : ℂ)
    (h : ∀ a a', ∑ x, M (a, x) (a', x) * (d x : ℂ) = if a = a' then c else 0) :
    partialTraceRight ℂ (I → ℂ) (I → ℂ)
        (ofPairMatrix M ∘ₗ LinearMap.lTensor (I → ℂ) (diagEquiv d).toLinearMap) =
      c • LinearMap.id := by
  apply (LinearMap.toMatrix (Pi.basisFun ℂ I) (Pi.basisFun ℂ I)).injective
  ext a a'
  rw [toMatrix_partialTraceRight (Pi.basisFun ℂ I) (Pi.basisFun ℂ I), map_smul,
    LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ← h a a']
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← pairBasis_eq, LinearMap.toMatrix_apply, pairBasis_apply, LinearMap.comp_apply,
    LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, diagEquiv_single, TensorProduct.tmul_smul, map_smul, ofPairMatrix_tmul]
  simp only [← pairBasis_apply, map_smul, map_sum, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_comm]

end Bridge

section PairProduct

variable {k : Type*} [CommRing k] {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- On two sites the matrix of `M` on the sites `0` and `1` is `M` itself, read through the
bijection between the labellings of two sites and the pairs of labels. -/
theorem pair_zero_one_eq_submatrix (M : Matrix (I × I) (I × I) k) :
    SiteMatrix.pair (0 : Fin 2) 1 M = M.submatrix (finTwoArrowEquiv I) (finTwoArrowEquiv I) := by
  ext b a
  rw [SiteMatrix.pair_apply, if_pos]
  · rfl
  · intro l h0 h1
    fin_cases l
    · exact absurd rfl h0
    · exact absurd rfl h1

/-- Two matrices on the tensor square are inverse to each other when the corresponding matrices
on two sites are. -/
theorem mul_eq_one_of_pair {P Q : Matrix (I × I) (I × I) k}
    (h : SiteMatrix.pair (0 : Fin 2) 1 P * SiteMatrix.pair 0 1 Q = 1) : P * Q = 1 := by
  rw [pair_zero_one_eq_submatrix, pair_zero_one_eq_submatrix, Matrix.submatrix_mul_equiv] at h
  have h1 := congrArg
    (fun X => X.submatrix (finTwoArrowEquiv I).symm (finTwoArrowEquiv I).symm) h
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
    Matrix.submatrix_one_equiv] at h1
  exact h1

end PairProduct


section Weyl

open QuantumGroup QuantumGroup.Sl2RMatrix

variable (n : ℕ) (v : ℂˣ)

/-- A non-zero entry of the matrix of the inverse braiding on the tensor square sits at two pairs
of labels with the same sum. -/
theorem braidingPairInv_ne_zero {cd ab : Fin (n + 1) × Fin (n + 1)}
    (h : braidingPairInv v n cd ab ≠ 0) :
    (cd.1 : ℕ) + (cd.2 : ℕ) = (ab.1 : ℕ) + (ab.2 : ℕ) := by
  by_contra hne
  refine h ?_
  unfold braidingPairInv
  rw [Matrix.of_apply, Finset.sum_eq_zero, mul_zero]
  intro m _
  rw [Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply]
  by_cases h1 : (cd.1 : ℕ) + m = (ab.2 : ℕ)
  · have h2 : ¬ ((cd.2 : ℕ) = (ab.1 : ℕ) + m) := fun h2 => hne (by omega)
    rw [if_neg h2, mul_zero, mul_zero]
  · rw [if_neg h1, zero_mul, mul_zero]

/-- The matrices of the braiding and of its inverse on the tensor square are inverse to each
other. -/
theorem braidingPairInv_mul_braidingPair : braidingPairInv v n * braidingPair v n = 1 := by
  apply mul_eq_one_of_pair
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [← braidingInv_eq_pair v n h01, ← braiding_eq_pair v n h01]
  exact braidingInv_mul_braiding v n h01

/-- The matrices of the braiding and of its inverse on the tensor square are inverse to each
other, in the other order. -/
theorem braidingPair_mul_braidingPairInv : braidingPair v n * braidingPairInv v n = 1 := by
  apply mul_eq_one_of_pair
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [← braidingInv_eq_pair v n h01, ← braiding_eq_pair v n h01]
  exact braiding_mul_braidingInv v n h01

/-- The braid relation for the matrix of the inverse braiding on the sites `(0, 1)` and `(1, 2)`
of a triple tensor product. -/
theorem pair_braidingPairInv_braid :
    SiteMatrix.pair (0 : Fin 3) 1 (braidingPairInv v n) *
          SiteMatrix.pair 1 2 (braidingPairInv v n) *
        SiteMatrix.pair 0 1 (braidingPairInv v n) =
      SiteMatrix.pair 1 2 (braidingPairInv v n) * SiteMatrix.pair 0 1 (braidingPairInv v n) *
        SiteMatrix.pair 1 2 (braidingPairInv v n) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [← braidingInv_eq_pair v n h01, ← braidingInv_eq_pair v n h12]
  let A : (Matrix (Fin 3 → Fin (n + 1)) (Fin 3 → Fin (n + 1)) ℂ)ˣ :=
    ⟨braiding v n 0 1, braidingInv v n 0 1, braiding_mul_braidingInv v n h01,
      braidingInv_mul_braiding v n h01⟩
  let B : (Matrix (Fin 3 → Fin (n + 1)) (Fin 3 → Fin (n + 1)) ℂ)ˣ :=
    ⟨braiding v n 1 2, braidingInv v n 1 2, braiding_mul_braidingInv v n h12,
      braidingInv_mul_braiding v n h12⟩
  have h : A * B * A = B * A * B := Units.ext (braiding_braid v n h01 h02 h12)
  have h' : A⁻¹ * B⁻¹ * A⁻¹ = B⁻¹ * A⁻¹ * B⁻¹ := by
    have := congrArg (fun u => u⁻¹) h
    simpa only [mul_inv_rev, mul_assoc] using this
  exact congrArg Units.val h'

/-- The eigenvalues `v ^ (2 x - n)` of `K⁻¹` on the Weyl module of highest weight `n`. -/
def weylWeight (x : Fin (n + 1)) : ℂˣ :=
  v⁻¹ ^ ((n : ℤ) - 2 * ((x : ℕ) : ℤ))

variable {n v}

/-- The quantum integers `[j + 1]` with `j < n` do not vanish when `v ^ (2 j) ≠ 1` for
`1 ≤ j ≤ n`. -/
theorem qInt_ne_zero_of_pow_ne_one (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1)
    (j : ℕ) (hj : j < n) : qInt v ((j : ℤ) + 1) ≠ 0 := by
  intro h0
  have h1 := sub_inv_mul_qInt v ((j : ℤ) + 1)
  rw [h0, mul_zero] at h1
  have h2 : v ^ ((j : ℤ) + 1) = v ^ (-((j : ℤ) + 1)) := Units.ext (sub_eq_zero.mp h1.symm)
  have h3 : v ^ (2 * (j + 1)) = 1 := by
    have h4 : v ^ ((j : ℤ) + 1) * v ^ ((j : ℤ) + 1) = 1 := by
      nth_rewrite 2 [h2]
      rw [← zpow_add, add_neg_cancel, zpow_zero]
    rw [← zpow_add] at h4
    rw [← zpow_natCast]
    rw [← h4]
    congr 1
    push_cast
    ring
  exact hv (j + 1) (by omega) (by omega) (by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one])

/-- The eigenvalues `v ^ (n - 2 x)` of `K` on the Weyl module are pairwise different when
`v ^ (2 j) ≠ 1` for `1 ≤ j ≤ n`. -/
theorem weylWeight_injective (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1)
    (c d : Fin (n + 1)) (hcd : c ≠ d) :
    ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : ℂˣ) : ℂ) ≠
      ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : ℂˣ) : ℂ) := by
  intro h
  have h1 : v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) = v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) := Units.ext h
  have key : ∀ a b : ℕ, a < b → b ≤ n →
      v ^ ((n : ℤ) - 2 * (a : ℤ)) = v ^ ((n : ℤ) - 2 * (b : ℤ)) → False := by
    intro a b hab hb hh
    have h2 : v ^ (2 * (b - a)) = 1 := by
      have h3 : v ^ ((n : ℤ) - 2 * (a : ℤ)) * (v ^ ((n : ℤ) - 2 * (b : ℤ)))⁻¹ = 1 := by
        rw [hh, mul_inv_cancel]
      rw [← zpow_neg, ← zpow_add] at h3
      rw [← zpow_natCast, ← h3]
      congr 1
      push_cast [Nat.cast_sub hab.le]
      ring
    exact hv (b - a) (by omega) (by omega)
      (by rw [← Units.val_pow_eq_pow_val, h2, Units.val_one])
  rcases lt_or_gt_of_ne (fun hh => hcd (Fin.ext hh) : (c : ℕ) ≠ (d : ℕ)) with hlt | hgt
  · exact key c d hlt (by omega) h1
  · exact key d c hgt (by omega) h1.symm


variable (n v)

/-- The enhanced Yang–Baxter operator of the Weyl module of highest weight `n` of quantum `sl₂`
at a unit `v` with `v ^ (2 j) ≠ 1` for `1 ≤ j ≤ n`, in the divided-power basis `e_0, …, e_n`:
`R` is the inverse of the braiding (the `R`-matrix followed by the flip), `μ` is `K⁻¹`, with
`μ e_x = v ^ (2 x - n) e_x`, and the scalars are `a = v ^ n`, `b = 1`. -/
noncomputable def weylOperator (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1) :
    EnhancedYangBaxterOperator (Fin (n + 1) → ℂ) where
  R := LinearEquiv.ofLinearMap (ofPairMatrix (braidingPairInv v n))
    (ofPairMatrix (braidingPair v n))
    (by rw [← Module.End.mul_eq_comp, ← map_mul, braidingPairInv_mul_braidingPair, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, braidingPair_mul_braidingPairInv, map_one]; rfl)
  μ := diagEquiv (weylWeight n v)
  a := v ^ n
  b := 1
  yang_baxter := yang_baxter_ofPairMatrix (pair_braidingPairInv_braid n v)
  comm := by
    refine ofPairMatrix_comp_map_diagEquiv (weylWeight n v) fun p q h => ?_
    have h1 := braidingPairInv_ne_zero n v h
    unfold weylWeight
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    have h2 : ((p.1 : ℕ) : ℤ) + ((p.2 : ℕ) : ℤ) = ((q.1 : ℕ) : ℤ) + ((q.2 : ℕ) : ℤ) := by
      exact_mod_cast h1
    linarith
  trace_R := by
    change partialTraceRight ℂ _ _ (ofPairMatrix (braidingPairInv v n) ∘ₗ
      LinearMap.lTensor _ (diagEquiv (weylWeight n v)).toLinearMap) = _
    rw [partialTraceRight_ofPairMatrix (weylWeight n v) ((v ^ (n : ℤ) : ℂˣ) : ℂ)
      (sum_braidingPairInv v n (qInt_ne_zero_of_pow_ne_one hv) (weylWeight_injective hv))]
    simp
  trace_R_symm := by
    change partialTraceRight ℂ _ _ (ofPairMatrix (braidingPair v n) ∘ₗ
      LinearMap.lTensor _ (diagEquiv (weylWeight n v)).toLinearMap) = _
    rw [partialTraceRight_ofPairMatrix (weylWeight n v) ((v⁻¹ ^ (n : ℤ) : ℂˣ) : ℂ)
      (sum_braidingPair v n (qInt_ne_zero_of_pow_ne_one hv) (weylWeight_injective hv))]
    simp

/-- The `R`-matrix of `weylOperator` is the endomorphism with the matrix of the inverse
braiding. -/
theorem weylOperator_R_apply (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1)
    (x : (Fin (n + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ)) :
    (weylOperator n v hv).R x = ofPairMatrix (braidingPairInv v n) x :=
  rfl

/-- The automorphism `μ` of `weylOperator` is `K⁻¹`. -/
theorem weylOperator_μ (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1) :
    (weylOperator n v hv).μ = diagEquiv (weylWeight n v) :=
  rfl

/-- The first scalar of `weylOperator` is `v ^ n`. -/
theorem weylOperator_a (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1) :
    (weylOperator n v hv).a = v ^ n :=
  rfl

/-- The second scalar of `weylOperator` is `1`. -/
theorem weylOperator_b (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1) :
    (weylOperator n v hv).b = 1 :=
  rfl

end Weyl


section Constructions

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Two enhanced Yang–Baxter operators with the same `R`, `μ`, `a` and `b` are equal. -/
theorem EnhancedYangBaxterOperator.ext' {E E' : EnhancedYangBaxterOperator V} (hR : E.R = E'.R)
    (hμ : E.μ = E'.μ) (ha : E.a = E'.a) (hb : E.b = E'.b) : E = E' := by
  cases E
  cases E'
  simp only at hR hμ ha hb
  subst hR hμ ha hb
  rfl

omit [FiniteDimensional ℂ V] in
/-- The operator `id ⊗ X` on `(V ⊗ V) ⊗ V` is linear in `X`. -/
theorem lTensorAssoc_smul (c : ℂ) (X : Module.End ℂ (V ⊗[ℂ] V)) :
    lTensorAssoc ℂ V (c • X) = c • lTensorAssoc ℂ V X := by
  simp only [lTensorAssoc, LinearMap.lTensor_smul, LinearMap.comp_smul, LinearMap.smul_comp]

/-- Rescaling the `R`-matrix of an enhanced Yang–Baxter operator by an invertible scalar `c`:
the operator `(c R, μ, c a, b)`. -/
noncomputable def EnhancedYangBaxterOperator.scale (E : EnhancedYangBaxterOperator V) (c : ℂˣ) :
    EnhancedYangBaxterOperator V where
  R := (LinearEquiv.smulOfUnit c).trans E.R
  μ := E.μ
  a := c * E.a
  b := E.b
  yang_baxter := by
    have h : ((LinearEquiv.smulOfUnit c).trans E.R).toLinearMap = (c : ℂ) • E.R.toLinearMap := by
      rw [LinearEquiv.coe_trans, smulOfUnit_toLinearMap, LinearMap.comp_smul, LinearMap.comp_id]
    rw [h, lTensorAssoc_smul, LinearMap.rTensor_smul]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
    rw [E.yang_baxter]
  comm := by
    have h : ((LinearEquiv.smulOfUnit c).trans E.R).toLinearMap = (c : ℂ) • E.R.toLinearMap := by
      rw [LinearEquiv.coe_trans, smulOfUnit_toLinearMap, LinearMap.comp_smul, LinearMap.comp_id]
    rw [h, LinearMap.smul_comp, LinearMap.comp_smul, E.comm]
  trace_R := by
    have h : ((LinearEquiv.smulOfUnit c).trans E.R).toLinearMap = (c : ℂ) • E.R.toLinearMap := by
      rw [LinearEquiv.coe_trans, smulOfUnit_toLinearMap, LinearMap.comp_smul, LinearMap.comp_id]
    rw [h, LinearMap.smul_comp, map_smul, E.trace_R, smul_smul, Units.val_mul, mul_assoc]
  trace_R_symm := by
    have h : ((LinearEquiv.smulOfUnit c).trans E.R).symm.toLinearMap =
        (c : ℂ)⁻¹ • E.R.symm.toLinearMap := by
      rw [LinearEquiv.trans_symm, LinearEquiv.coe_trans, smulOfUnit_symm_toLinearMap,
        LinearMap.smul_comp, LinearMap.id_comp]
    rw [h, LinearMap.smul_comp, map_smul, E.trace_R_symm, smul_smul, Units.val_mul, mul_inv,
      mul_assoc]

/-- The `R`-matrix of `E.scale c` is `c` times the `R`-matrix of `E`. -/
@[simp]
theorem EnhancedYangBaxterOperator.scale_R_toLinearMap (E : EnhancedYangBaxterOperator V)
    (c : ℂˣ) : (E.scale c).R.toLinearMap = (c : ℂ) • E.R.toLinearMap := by
  change ((LinearEquiv.smulOfUnit c).trans E.R).toLinearMap = _
  rw [LinearEquiv.coe_trans, smulOfUnit_toLinearMap, LinearMap.comp_smul, LinearMap.comp_id]

/-- The inverse of the `R`-matrix of `E.scale c` is `c⁻¹` times the inverse of the `R`-matrix
of `E`. -/
theorem EnhancedYangBaxterOperator.scale_R_symm_toLinearMap (E : EnhancedYangBaxterOperator V)
    (c : ℂˣ) : (E.scale c).R.symm.toLinearMap = (c : ℂ)⁻¹ • E.R.symm.toLinearMap := by
  change ((LinearEquiv.smulOfUnit c).trans E.R).symm.toLinearMap = _
  rw [LinearEquiv.trans_symm, LinearEquiv.coe_trans, smulOfUnit_symm_toLinearMap,
    LinearMap.smul_comp, LinearMap.id_comp]

/-- Rescaling does not change `μ`. -/
@[simp]
theorem EnhancedYangBaxterOperator.scale_μ (E : EnhancedYangBaxterOperator V) (c : ℂˣ) :
    (E.scale c).μ = E.μ :=
  rfl

/-- Rescaling the `R`-matrix by `c` multiplies the first scalar by `c`. -/
@[simp]
theorem EnhancedYangBaxterOperator.scale_a (E : EnhancedYangBaxterOperator V) (c : ℂˣ) :
    (E.scale c).a = c * E.a :=
  rfl

/-- Rescaling does not change the second scalar. -/
@[simp]
theorem EnhancedYangBaxterOperator.scale_b (E : EnhancedYangBaxterOperator V) (c : ℂˣ) :
    (E.scale c).b = E.b :=
  rfl

/-- The partial trace of a conjugate by `D ⊗ D` is the conjugate by `D` of the partial trace. -/
theorem partialTraceRight_conj (D : V ≃ₗ[ℂ] V) (X : Module.End ℂ (V ⊗[ℂ] V)) :
    partialTraceRight ℂ V V ((TensorProduct.congr D D).toLinearMap ∘ₗ X ∘ₗ
        (TensorProduct.congr D D).symm.toLinearMap) =
      D.toLinearMap ∘ₗ partialTraceRight ℂ V V X ∘ₗ D.symm.toLinearMap := by
  induction X using end_tensor_induction with
  | hmap f g =>
    have h : (TensorProduct.congr D D).toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ
        (TensorProduct.congr D D).symm.toLinearMap =
        TensorProduct.map (D.toLinearMap ∘ₗ f ∘ₗ D.symm.toLinearMap)
          (D.toLinearMap ∘ₗ g ∘ₗ D.symm.toLinearMap) := by
      ext x y
      simp
    rw [h, partialTraceRight_map, partialTraceRight_map, LinearMap.smul_comp, LinearMap.comp_smul]
    congr 1
    have h2 := LinearMap.trace_conj' g D
    simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using h2
  | hadd X Y hX hY =>
    rw [LinearMap.add_comp, LinearMap.comp_add, map_add, hX, hY, map_add, LinearMap.add_comp,
      LinearMap.comp_add]


/-- A composite of three conjugates by a linear equivalence is the conjugate of the composite. -/
theorem conj_comp_conj_comp_conj {M : Type*} [AddCommGroup M] [Module ℂ M] (T : M ≃ₗ[ℂ] M)
    (A B C : Module.End ℂ M) :
    (T.toLinearMap ∘ₗ A ∘ₗ T.symm.toLinearMap) ∘ₗ (T.toLinearMap ∘ₗ B ∘ₗ T.symm.toLinearMap) ∘ₗ
        (T.toLinearMap ∘ₗ C ∘ₗ T.symm.toLinearMap) =
      T.toLinearMap ∘ₗ (A ∘ₗ B ∘ₗ C) ∘ₗ T.symm.toLinearMap := by
  ext x
  simp

omit [FiniteDimensional ℂ V] in
/-- Conjugating `X` by `D ⊗ D` conjugates `X ⊗ id` by `(D ⊗ D) ⊗ D`. -/
theorem rTensor_conj (D : V ≃ₗ[ℂ] V) (X : Module.End ℂ (V ⊗[ℂ] V)) :
    LinearMap.rTensor V ((TensorProduct.congr D D).toLinearMap ∘ₗ X ∘ₗ
        (TensorProduct.congr D D).symm.toLinearMap) =
      (TensorProduct.congr (TensorProduct.congr D D) D).toLinearMap ∘ₗ LinearMap.rTensor V X ∘ₗ
        (TensorProduct.congr (TensorProduct.congr D D) D).symm.toLinearMap := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp

omit [FiniteDimensional ℂ V] in
/-- Conjugating `X` by `D ⊗ D` conjugates `id ⊗ X` by `(D ⊗ D) ⊗ D`. -/
theorem lTensorAssoc_conj (D : V ≃ₗ[ℂ] V) (X : Module.End ℂ (V ⊗[ℂ] V)) :
    lTensorAssoc ℂ V ((TensorProduct.congr D D).toLinearMap ∘ₗ X ∘ₗ
        (TensorProduct.congr D D).symm.toLinearMap) =
      (TensorProduct.congr (TensorProduct.congr D D) D).toLinearMap ∘ₗ lTensorAssoc ℂ V X ∘ₗ
        (TensorProduct.congr (TensorProduct.congr D D) D).symm.toLinearMap := by
  have key : ∀ (w : V) (u : V ⊗[ℂ] V),
      (TensorProduct.assoc ℂ V V V).symm (D w ⊗ₜ[ℂ] TensorProduct.congr D D u) =
        TensorProduct.congr (TensorProduct.congr D D) D
          ((TensorProduct.assoc ℂ V V V).symm (w ⊗ₜ[ℂ] u)) := by
    intro w u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp
    | add u u' hu hu' => simp only [map_add, TensorProduct.tmul_add, hu, hu']
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [lTensorAssoc, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, TensorProduct.congr_symm_tmul]
  rw [← key, LinearEquiv.apply_symm_apply]

/-- Transport of an enhanced Yang–Baxter operator along an automorphism `D` of the space:
the operator `((D ⊗ D) R (D ⊗ D)⁻¹, D μ D⁻¹, a, b)`. -/
noncomputable def EnhancedYangBaxterOperator.conj (E : EnhancedYangBaxterOperator V)
    (D : V ≃ₗ[ℂ] V) : EnhancedYangBaxterOperator V where
  R := (TensorProduct.congr D D).symm.trans (E.R.trans (TensorProduct.congr D D))
  μ := D.symm.trans (E.μ.trans D)
  a := E.a
  b := E.b
  yang_baxter := by
    have h : ((TensorProduct.congr D D).symm.trans
          (E.R.trans (TensorProduct.congr D D))).toLinearMap =
        (TensorProduct.congr D D).toLinearMap ∘ₗ E.R.toLinearMap ∘ₗ
          (TensorProduct.congr D D).symm.toLinearMap := rfl
    rw [h, rTensor_conj, lTensorAssoc_conj]
    rw [conj_comp_conj_comp_conj, conj_comp_conj_comp_conj, E.yang_baxter]
  comm := by
    have h := E.comm
    refine TensorProduct.ext' fun x y => ?_
    have h1 := LinearMap.congr_fun h (D.symm x ⊗ₜ[ℂ] D.symm y)
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe] at h1
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, TensorProduct.congr_symm_tmul, LinearEquiv.symm_apply_apply, h1]
    generalize E.R (D.symm x ⊗ₜ[ℂ] D.symm y) = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
  trace_R := by
    have h : ((TensorProduct.congr D D).symm.trans
          (E.R.trans (TensorProduct.congr D D))).toLinearMap ∘ₗ
        LinearMap.lTensor V (D.symm.trans (E.μ.trans D)).toLinearMap =
        (TensorProduct.congr D D).toLinearMap ∘ₗ
          (E.R.toLinearMap ∘ₗ LinearMap.lTensor V E.μ.toLinearMap) ∘ₗ
            (TensorProduct.congr D D).symm.toLinearMap := by
      refine TensorProduct.ext' fun x y => ?_
      simp
      rfl
    rw [h, partialTraceRight_conj, E.trace_R]
    ext x
    simp
  trace_R_symm := by
    have h : ((TensorProduct.congr D D).symm.trans
          (E.R.trans (TensorProduct.congr D D))).symm.toLinearMap ∘ₗ
        LinearMap.lTensor V (D.symm.trans (E.μ.trans D)).toLinearMap =
        (TensorProduct.congr D D).toLinearMap ∘ₗ
          (E.R.symm.toLinearMap ∘ₗ LinearMap.lTensor V E.μ.toLinearMap) ∘ₗ
            (TensorProduct.congr D D).symm.toLinearMap := by
      refine TensorProduct.ext' fun x y => ?_
      simp
      rfl
    rw [h, partialTraceRight_conj, E.trace_R_symm]
    ext x
    simp

/-- The `R`-matrix of `E.conj D` is `(D ⊗ D) R (D ⊗ D)⁻¹`. -/
theorem EnhancedYangBaxterOperator.conj_R_apply (E : EnhancedYangBaxterOperator V)
    (D : V ≃ₗ[ℂ] V) (x : V ⊗[ℂ] V) :
    (E.conj D).R x = TensorProduct.congr D D (E.R ((TensorProduct.congr D D).symm x)) :=
  rfl

/-- The automorphism `μ` of `E.conj D` is `D μ D⁻¹`. -/
theorem EnhancedYangBaxterOperator.conj_μ_apply (E : EnhancedYangBaxterOperator V)
    (D : V ≃ₗ[ℂ] V) (x : V) : (E.conj D).μ x = D (E.μ (D.symm x)) :=
  rfl

/-- A change of basis does not change the first scalar. -/
@[simp]
theorem EnhancedYangBaxterOperator.conj_a (E : EnhancedYangBaxterOperator V) (D : V ≃ₗ[ℂ] V) :
    (E.conj D).a = E.a :=
  rfl

/-- A change of basis does not change the second scalar. -/
@[simp]
theorem EnhancedYangBaxterOperator.conj_b (E : EnhancedYangBaxterOperator V) (D : V ≃ₗ[ℂ] V) :
    (E.conj D).b = E.b :=
  rfl

/-- The `R`-matrix of `E.scale c` on a vector. -/
theorem EnhancedYangBaxterOperator.scale_R_apply (E : EnhancedYangBaxterOperator V) (c : ℂˣ)
    (x : V ⊗[ℂ] V) : (E.scale c).R x = (c : ℂ) • E.R x := by
  change E.R (c • x) = _
  rw [Units.smul_def, map_smul]

end Constructions


section ColoredJones

open QuantumGroup QuantumGroup.Sl2RMatrix

variable {n : ℕ} {v : ℂˣ}

/-- The quantum factorials `[m]!` with `m ≤ n` do not vanish when `v ^ (2 j) ≠ 1` for
`1 ≤ j ≤ n`. -/
theorem qFactorial_ne_zero_of_pow_ne_one (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1)
    {m : ℕ} (hm : m ≤ n) : qFactorial v m ≠ 0 := by
  unfold qFactorial
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  exact qInt_ne_zero_of_pow_ne_one hv k (by have := Finset.mem_range.mp hk; omega)

/-- The entries of the inverse braiding on the tensor square, in closed form: the coefficient of
`e_c ⊗ e_d` in the image of `e_a ⊗ e_b` when `b = c + m` and `d = a + m`. -/
theorem braidingPairInv_apply_of_add (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n → (v : ℂ) ^ (2 * j) ≠ 1)
    {c d a b : Fin (n + 1)} {m : ℕ} (hb : (c : ℕ) + m = b) (hd : (d : ℕ) = a + m) :
    braidingPairInv v n (c, d) (a, b) =
      ((v⁻¹ ^ ((n : ℤ) * (((c : ℕ) : ℤ) + ((d : ℕ) : ℤ)) -
          2 * ((c : ℕ) : ℤ) * ((d : ℕ) : ℤ)) : ℂˣ) : ℂ) *
        ((v : ℂ) ^ m.choose 2 * ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) ^ m *
          (qFactorial v (n - c) * qFactorial v d /
            (qFactorial v m * qFactorial v (n - b) * qFactorial v a))) := by
  have hcn := c.isLt
  have hdn := d.isLt
  have han := a.isLt
  have hbn := b.isLt
  have hFm : qFactorial v m ≠ 0 := qFactorial_ne_zero_of_pow_ne_one hv (by omega)
  have hFb : qFactorial v (n - b) ≠ 0 := qFactorial_ne_zero_of_pow_ne_one hv (by omega)
  have hFa : qFactorial v a ≠ 0 := qFactorial_ne_zero_of_pow_ne_one hv (by omega)
  unfold braidingPairInv
  rw [Matrix.of_apply, Finset.sum_eq_single m]
  · rw [Sl2Weyl.EDiv_apply, if_pos hb, Sl2Weyl.FDiv_apply, if_pos hd, qBinomial_inv,
      qBinomial_inv, qBinomial_eq_div v (by omega : m ≤ n - (c : ℕ)),
      qBinomial_eq_div v (by omega : m ≤ (d : ℕ))]
    · have e1 : n - (c : ℕ) - m = n - (b : ℕ) := by omega
      have e2 : (d : ℕ) - m = (a : ℕ) := by omega
      have e3 : (-1 : ℂ) ^ m * (((v⁻¹ : ℂˣ) : ℂ) - (v : ℂ)) ^ m =
          ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) ^ m := by
        rw [← mul_pow]
        congr 1
        ring
      unfold dcoeff cartanFun
      rw [inv_inv, qFactorial_inv, e1, e2, ← e3]
      field_simp
    · rw [show (d : ℕ) - m = (a : ℕ) by omega]
      exact mul_ne_zero hFm hFa
    · rw [show n - (c : ℕ) - m = n - (b : ℕ) by omega]
      exact mul_ne_zero hFm hFb
  · intro m' _ hm'
    rw [Sl2Weyl.EDiv_apply, if_neg (by dsimp only; omega), zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The entries of the inverse braiding on the tensor square vanish away from the pairs
`b = c + m`, `d = a + m`. -/
theorem braidingPairInv_apply_of_not {c d a b : Fin (n + 1)}
    (h : ¬ ((c : ℕ) ≤ b ∧ (a : ℕ) + ((b : ℕ) - c) = d)) :
    braidingPairInv v n (c, d) (a, b) = 0 := by
  unfold braidingPairInv
  rw [Matrix.of_apply, Finset.sum_eq_zero, mul_zero]
  intro m _
  rw [Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply]
  by_cases h1 : (c : ℕ) + m = (b : ℕ)
  · have h2 : ¬ ((d : ℕ) = (a : ℕ) + m) := fun h2 => h ⟨by omega, by omega⟩
    rw [if_neg h2, mul_zero, mul_zero]
  · rw [if_neg h1, zero_mul, mul_zero]


variable (n) (s : ℂˣ)

/-- The condition on `s = q^{1/4}` in terms of `v = s²`. -/
theorem pow_two_mul_ne_one_of_pow_four_mul {n : ℕ} {s : ℂˣ}
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n → ((s ^ 2 : ℂˣ) : ℂ) ^ (2 * j) ≠ 1 := by
  intro j h1 h2
  rw [Units.val_pow_eq_pow_val, ← pow_mul, show 2 * (2 * j) = 4 * j by ring]
  exact hs j h1 h2

/-- The product `{1} {2} ⋯ {x}` of the numbers `{t} = s ^ (2 t) - s ^ (-2 t)`; with `q = s⁴`
this is `{t} = q ^ (t / 2) - q ^ (-t / 2)`. -/
noncomputable def braceFactorial (x : ℕ) : ℂ :=
  ∏ t ∈ Finset.range x, ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)

/-- `{x}! = (v - v⁻¹) ^ x [x]!` for `v = s²`. -/
theorem braceFactorial_eq (x : ℕ) :
    braceFactorial s x =
      (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ x * qFactorial (s ^ 2) x := by
  have hpow : (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ x =
      ∏ _t ∈ Finset.range x, (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) := by
    rw [Finset.prod_const, Finset.card_range]
  unfold braceFactorial qFactorial
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [sub_inv_mul_qInt, zpow_neg, Units.val_inv_eq_inv_val]
  have h : (s ^ 2) ^ ((t : ℤ) + 1) = s ^ (2 * (t + 1)) := by
    rw [← zpow_natCast s (2 * (t + 1)), ← zpow_natCast s 2, ← zpow_mul]
    congr 1
  rw [h, Units.val_pow_eq_pow_val]

/-- The change of basis between the divided-power basis of the Weyl module and the basis of the
source: the basis vector `e_x` is multiplied by `v ^ (x (x - 1) / 2) / ([x]! [n - x]!)`, with
`v = s²`. -/
noncomputable def coloredJonesGauge (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (x : Fin (n + 1)) : ℂˣ :=
  (s ^ 2) ^ (x : ℕ).choose 2 *
    (Units.mk0 (qFactorial (s ^ 2) x * qFactorial (s ^ 2) (n - x))
      (mul_ne_zero
        (qFactorial_ne_zero_of_pow_ne_one (pow_two_mul_ne_one_of_pow_four_mul hs)
          (Nat.lt_succ_iff.mp x.isLt))
        (qFactorial_ne_zero_of_pow_ne_one (pow_two_mul_ne_one_of_pow_four_mul hs)
          (Nat.sub_le _ _))))⁻¹

/-- The eigenvalues of the change of basis `coloredJonesGauge`, as complex numbers. -/
theorem coloredJonesGauge_val (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (x : Fin (n + 1)) :
    ((coloredJonesGauge n s hs x : ℂˣ) : ℂ) =
      ((s ^ 2 : ℂˣ) : ℂ) ^ (x : ℕ).choose 2 *
        (qFactorial (s ^ 2) x * qFactorial (s ^ 2) (n - x))⁻¹ := by
  simp [coloredJonesGauge]

/-- The inverses of the eigenvalues of the change of basis `coloredJonesGauge`. -/
theorem coloredJonesGauge_inv_val (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (x : Fin (n + 1)) :
    (((coloredJonesGauge n s hs x)⁻¹ : ℂˣ) : ℂ) =
      (((s ^ 2 : ℂˣ) : ℂ) ^ (x : ℕ).choose 2)⁻¹ *
        (qFactorial (s ^ 2) x * qFactorial (s ^ 2) (n - x)) := by
  simp [coloredJonesGauge, mul_comm]

/-- The powers of `s` in the entries of the `R`-matrix of the source. -/
theorem coloredJones_pow_identity (n c a m : ℕ) :
    (s : ℂ) ^ n ^ 2 * (((s ^ 2 : ℂˣ) : ℂ) ^ a.choose 2)⁻¹ *
        (((s ^ 2 : ℂˣ) : ℂ) ^ (c + m).choose 2)⁻¹ * ((s ^ 2 : ℂˣ) : ℂ) ^ c.choose 2 *
        ((s ^ 2 : ℂˣ) : ℂ) ^ (a + m).choose 2 *
        ((((s ^ 2)⁻¹ ^ ((n : ℤ) * ((c : ℤ) + ((a + m : ℕ) : ℤ)) - 2 * (c : ℤ) * ((a + m : ℕ) : ℤ)) :
          ℂˣ)) : ℂ) * ((s ^ 2 : ℂˣ) : ℂ) ^ m.choose 2 =
      (s : ℂ) ^ ((2 * (c : ℤ) - n) * (2 * ((a + m : ℕ) : ℤ) - n) -
        2 * (m : ℤ) * ((c : ℤ) - ((a + m : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1)) := by
  have hC : ∀ x : ℕ, (2 : ℤ) * (x.choose 2 : ℤ) = (x : ℤ) * x - x := by
    intro x
    have h := two_mul_choose_two_add x
    have h' : (2 : ℤ) * (x.choose 2 : ℤ) + x = (x : ℤ) * x := by exact_mod_cast h
    linarith
  have e : ∀ k : ℕ, ((s ^ 2 : ℂˣ) : ℂ) ^ k = (s : ℂ) ^ (2 * (k : ℤ)) := by
    intro k
    rw [Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast]
    congr 1
  have e' : ∀ z : ℤ, (((s ^ 2)⁻¹ ^ z : ℂˣ) : ℂ) = (s : ℂ) ^ (-(2 * z)) := by
    intro z
    rw [inv_zpow, ← zpow_neg, ← zpow_natCast s 2, ← zpow_mul, Units.val_zpow_eq_zpow_val]
    congr 1
    push_cast
    ring
  have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
  rw [e, e, e, e, e, e', ← zpow_natCast (s : ℂ) (n ^ 2), ← zpow_neg, ← zpow_neg,
    ← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0,
    ← zpow_add₀ hs0]
  congr 1
  have h1 := hC a
  have h2 := hC (c + m)
  have h3 := hC c
  have h4 := hC (a + m)
  have h5 := hC m
  push_cast at h2 h4 ⊢
  linear_combination (-1 : ℤ) * h1 - h2 + h3 + h4 + h5


/-- The enhanced Yang–Baxter operator of the coloured Jones polynomial of dimension `N = n + 1`,
for a unit `s` (a fourth root of the variable `q`) with `q ^ j = s ^ (4 j) ≠ 1` for `1 ≤ j ≤ n`:
the operator of the Weyl module of highest weight `n` of quantum `sl₂` at `v = s²`, with the
`R`-matrix rescaled by `s ^ (n²)` and written in the basis `coloredJonesGauge`. Its `R`-matrix
has the entries `coloredJonesOperator_R_tmul`, its `μ` is diagonal with the entries
`s ^ (2 (2 x - n))`, and its scalars are `a = s ^ (N² - 1)`, `b = 1`. -/
noncomputable def coloredJonesOperator (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    EnhancedYangBaxterOperator (Fin (n + 1) → ℂ) :=
  ((weylOperator n (s ^ 2) (pow_two_mul_ne_one_of_pow_four_mul hs)).scale (s ^ n ^ 2)).conj
    (diagEquiv (coloredJonesGauge n s hs))

/-- The first scalar of the coloured Jones operator is `s ^ (N² - 1)`, that is
`q ^ ((N² - 1) / 4)`, for `N = n + 1`. -/
theorem coloredJonesOperator_a (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    (coloredJonesOperator n s hs).a = s ^ ((n + 1) ^ 2 - 1) := by
  unfold coloredJonesOperator
  rw [EnhancedYangBaxterOperator.conj_a, EnhancedYangBaxterOperator.scale_a, weylOperator_a,
    ← pow_mul, ← pow_add]
  congr 1
  have h : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

/-- The second scalar of the coloured Jones operator is `1`. -/
theorem coloredJonesOperator_b (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    (coloredJonesOperator n s hs).b = 1 :=
  rfl

/-- The automorphism `μ` of the coloured Jones operator is diagonal, with
`μ e_x = s ^ (2 (2 x - n)) e_x`, that is `q ^ ((2 x - N + 1) / 2) e_x`. -/
theorem coloredJonesOperator_μ_single (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (x : Fin (n + 1)) :
    (coloredJonesOperator n s hs).μ (Pi.single x (1 : ℂ)) =
      (s : ℂ) ^ (2 * (2 * ((x : ℕ) : ℤ) - n)) • (Pi.single x (1 : ℂ) : Fin (n + 1) → ℂ) := by
  unfold coloredJonesOperator
  rw [EnhancedYangBaxterOperator.conj_μ_apply, EnhancedYangBaxterOperator.scale_μ,
    weylOperator_μ, diagEquiv_symm_single, map_smul, map_smul, diagEquiv_single, map_smul,
    diagEquiv_single, smul_smul, smul_smul, mul_right_comm, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]
  congr 1
  unfold weylWeight
  rw [inv_zpow, ← zpow_neg, ← zpow_natCast s 2, ← zpow_mul, Units.val_zpow_eq_zpow_val]
  congr 1
  push_cast
  ring

/-- The `R`-matrix of the coloured Jones operator on the basis vectors, in terms of the matrix
of the inverse braiding of the Weyl module. -/
theorem coloredJonesOperator_R_tmul_aux (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (a b : Fin (n + 1)) :
    (coloredJonesOperator n s hs).R
        ((Pi.single a (1 : ℂ) : Fin (n + 1) → ℂ) ⊗ₜ[ℂ] (Pi.single b (1 : ℂ) : Fin (n + 1) → ℂ)) =
      ∑ p : Fin (n + 1) × Fin (n + 1),
        ((s : ℂ) ^ n ^ 2 * ((((coloredJonesGauge n s hs a)⁻¹ : ℂˣ) : ℂ) *
            (((coloredJonesGauge n s hs b)⁻¹ : ℂˣ) : ℂ) * (coloredJonesGauge n s hs p.1 : ℂ) *
            (coloredJonesGauge n s hs p.2 : ℂ)) * braidingPairInv (s ^ 2) n p (a, b)) •
          ((Pi.single p.1 (1 : ℂ) : Fin (n + 1) → ℂ) ⊗ₜ[ℂ]
            (Pi.single p.2 (1 : ℂ) : Fin (n + 1) → ℂ)) := by
  have h1 : (TensorProduct.congr (diagEquiv (coloredJonesGauge n s hs))
        (diagEquiv (coloredJonesGauge n s hs))).symm
      ((Pi.single a (1 : ℂ) : Fin (n + 1) → ℂ) ⊗ₜ[ℂ] (Pi.single b (1 : ℂ) : Fin (n + 1) → ℂ)) =
      ((((coloredJonesGauge n s hs a)⁻¹ : ℂˣ) : ℂ) * (((coloredJonesGauge n s hs b)⁻¹ : ℂˣ) : ℂ)) •
        ((Pi.single a (1 : ℂ) : Fin (n + 1) → ℂ) ⊗ₜ[ℂ]
          (Pi.single b (1 : ℂ) : Fin (n + 1) → ℂ)) := by
    rw [TensorProduct.congr_symm_tmul, diagEquiv_symm_single, diagEquiv_symm_single,
      TensorProduct.smul_tmul_smul]
  unfold coloredJonesOperator
  rw [EnhancedYangBaxterOperator.conj_R_apply, EnhancedYangBaxterOperator.scale_R_apply,
    weylOperator_R_apply, h1, LinearMap.map_smul, ofPairMatrix_tmul]
  simp only [map_smul, map_sum, Finset.smul_sum, smul_smul, TensorProduct.congr_tmul,
    diagEquiv_single, TensorProduct.smul_tmul_smul, Units.val_pow_eq_pow_val]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  ring

/-- The entries of the `R`-matrix of the coloured Jones operator are those of the source:
the matrix of the inverse braiding of the Weyl module, rescaled and written in the basis
`coloredJonesGauge`, has the entries of formula (2.2). -/
theorem coloredJones_entry (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (c d a b : Fin (n + 1)) :
    (s : ℂ) ^ n ^ 2 * ((((coloredJonesGauge n s hs a)⁻¹ : ℂˣ) : ℂ) *
        (((coloredJonesGauge n s hs b)⁻¹ : ℂˣ) : ℂ) * (coloredJonesGauge n s hs c : ℂ) *
        (coloredJonesGauge n s hs d : ℂ)) * braidingPairInv (s ^ 2) n (c, d) (a, b) =
      ∑ m ∈ Finset.range (min (n - (c : ℕ)) (d : ℕ) + 1),
        if (b : ℕ) = (c : ℕ) + m ∧ (a : ℕ) + m = (d : ℕ) then
          braceFactorial s b * braceFactorial s (n - a) /
              (braceFactorial s c * braceFactorial s m * braceFactorial s (n - d)) *
            (s : ℂ) ^ ((2 * ((c : ℕ) : ℤ) - n) * (2 * ((d : ℕ) : ℤ) - n) -
              2 * (m : ℤ) * (((c : ℕ) : ℤ) - ((d : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1))
        else 0 := by
  have hv := pow_two_mul_ne_one_of_pow_four_mul hs
  have hcn := c.isLt
  have hdn := d.isLt
  have han := a.isLt
  have hbn := b.isLt
  by_cases h : (c : ℕ) ≤ b ∧ (a : ℕ) + ((b : ℕ) - c) = d
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (b : ℕ) = (c : ℕ) + m := ⟨b - c, by omega⟩
    have hd : (d : ℕ) = (a : ℕ) + m := by omega
    have hu : ∀ e : ℕ, e ≤ n → (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ e ≠ 0 := by
      intro e he
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · have he0 : e = 0 := by omega
        rw [he0, pow_zero]
        exact one_ne_zero
      · refine pow_ne_zero e fun h0 => hv 1 le_rfl hpos ?_
        have h3 : ((s ^ 2 : ℂˣ) : ℂ) = (((s ^ 2)⁻¹ : ℂˣ) : ℂ) := sub_eq_zero.mp h0
        rw [mul_one, pow_two]
        nth_rewrite 2 [h3]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Finset.sum_eq_single m, if_pos ⟨hm, hd.symm⟩,
      braidingPairInv_apply_of_add hv hm.symm hd, coloredJonesGauge_inv_val,
      coloredJonesGauge_inv_val, coloredJonesGauge_val, coloredJonesGauge_val,
      braceFactorial_eq, braceFactorial_eq, braceFactorial_eq, braceFactorial_eq,
      braceFactorial_eq, hm, hd, ← coloredJones_pow_identity s n c a m,
      pow_add _ (c : ℕ) m,
      show (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ (n - (a : ℕ)) =
        (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ (n - ((a : ℕ) + m)) *
          (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ m by
        rw [← pow_add]; congr 1; omega]
    · have hFa := qFactorial_ne_zero_of_pow_ne_one hv (show (a : ℕ) ≤ n by omega)
      have hFna := qFactorial_ne_zero_of_pow_ne_one hv (show n - (a : ℕ) ≤ n by omega)
      have hFb := qFactorial_ne_zero_of_pow_ne_one hv (show (c : ℕ) + m ≤ n by omega)
      have hFnb := qFactorial_ne_zero_of_pow_ne_one hv (show n - ((c : ℕ) + m) ≤ n by omega)
      have hFc := qFactorial_ne_zero_of_pow_ne_one hv (show (c : ℕ) ≤ n by omega)
      have hFnc := qFactorial_ne_zero_of_pow_ne_one hv (show n - (c : ℕ) ≤ n by omega)
      have hFd := qFactorial_ne_zero_of_pow_ne_one hv (show (a : ℕ) + m ≤ n by omega)
      have hFnd := qFactorial_ne_zero_of_pow_ne_one hv (show n - ((a : ℕ) + m) ≤ n by omega)
      have hFm := qFactorial_ne_zero_of_pow_ne_one hv (show m ≤ n by omega)
      have hX := hu (c : ℕ) (by omega)
      have hY := hu m (by omega)
      have hZ := hu (n - ((a : ℕ) + m)) (by omega)
      generalize (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ (c : ℕ) = X at hX ⊢
      generalize (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ m = Y at hY ⊢
      generalize (((s ^ 2 : ℂˣ) : ℂ) - (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) ^ (n - ((a : ℕ) + m)) = Z at hZ ⊢
      have hV : ((s ^ 2 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      field_simp
    · intro m' _ hm'
      rw [if_neg]
      rintro ⟨h3, h4⟩
      omega
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [braidingPairInv_apply_of_not h, mul_zero]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    rintro ⟨h3, h4⟩
    exact h ⟨by omega, by omega⟩

/-- **The `R`-matrix of the coloured Jones operator** on the basis vectors: the coefficient of
`e_i ⊗ e_j` in the image of `e_k ⊗ e_l` is
`∑ m, δ_{l, i + m} δ_{k, j - m} {l}! {n - k}! / ({i}! {m}! {n - j}!) *
  s ^ ((2 i - n) (2 j - n) - 2 m (i - j) - m (m + 1))`,
the sum over `0 ≤ m ≤ min (n - i) j`; with `q = s⁴` and `N = n + 1` the power of `s` is
`q ^ ((i - (N - 1) / 2) (j - (N - 1) / 2) - m (i - j) / 2 - m (m + 1) / 4)`. -/
theorem coloredJonesOperator_R_tmul (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (k l : Fin (n + 1)) :
    (coloredJonesOperator n s hs).R
        ((Pi.single k (1 : ℂ) : Fin (n + 1) → ℂ) ⊗ₜ[ℂ] (Pi.single l (1 : ℂ) : Fin (n + 1) → ℂ)) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (∑ m ∈ Finset.range (min (n - (i : ℕ)) (j : ℕ) + 1),
          if (l : ℕ) = (i : ℕ) + m ∧ (k : ℕ) + m = (j : ℕ) then
            braceFactorial s l * braceFactorial s (n - k) /
                (braceFactorial s i * braceFactorial s m * braceFactorial s (n - j)) *
              (s : ℂ) ^ ((2 * ((i : ℕ) : ℤ) - n) * (2 * ((j : ℕ) : ℤ) - n) -
                2 * (m : ℤ) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1))
          else 0) •
          ((Pi.single i (1 : ℂ) : Fin (n + 1) → ℂ) ⊗ₜ[ℂ]
            (Pi.single j (1 : ℂ) : Fin (n + 1) → ℂ)) := by
  rw [coloredJonesOperator_R_tmul_aux, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coloredJones_entry]

/-- The trace of `μ` for the coloured Jones operator is the sum of its eigenvalues
`s ^ (2 (2 x - n))`, `0 ≤ x ≤ n`. -/
theorem coloredJonesOperator_trace_μ (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    LinearMap.trace ℂ (Fin (n + 1) → ℂ) (coloredJonesOperator n s hs).μ.toLinearMap =
      ∑ x : Fin (n + 1), (s : ℂ) ^ (2 * (2 * ((x : ℕ) : ℤ) - n)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (n + 1)))]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearEquiv.coe_coe,
    coloredJonesOperator_μ_single]
  simp

/-- The trace of `μ` for the coloured Jones operator is `{N} / {1}`, in the form without
division: `tr μ * (s² - s⁻²) = s ^ (2 N) - s ^ (-2 N)` for `N = n + 1`. -/
theorem coloredJonesOperator_trace_μ_mul (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    LinearMap.trace ℂ (Fin (n + 1) → ℂ) (coloredJonesOperator n s hs).μ.toLinearMap *
        ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      (s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹ := by
  have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
  rw [coloredJonesOperator_trace_μ, Fin.sum_univ_eq_sum_range
    (fun x : ℕ => (s : ℂ) ^ (2 * (2 * (x : ℤ) - n))) (n + 1), Finset.sum_mul]
  have h : ∀ x : ℕ, (s : ℂ) ^ (2 * (2 * (x : ℤ) - n)) * ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      (s : ℂ) ^ (4 * ((x + 1 : ℕ) : ℤ) - 2 * n - 2) - (s : ℂ) ^ (4 * (x : ℤ) - 2 * n - 2) := by
    intro x
    rw [mul_sub, ← zpow_natCast (s : ℂ) 2, ← zpow_neg, ← zpow_add₀ hs0, ← zpow_add₀ hs0]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x,
    Finset.sum_range_sub (fun x : ℕ => (s : ℂ) ^ (4 * (x : ℤ) - 2 * n - 2)) (n + 1),
    ← zpow_natCast (s : ℂ) (2 * (n + 1)), ← zpow_neg]
  congr 2 <;> push_cast <;> ring


/-- For `n = 1` the `R`-matrix of the coloured Jones operator is the `R`-matrix `jonesR` of the
Jones polynomial. -/
theorem coloredJonesOperator_one_R (t : ℂˣ)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → (t : ℂ) ^ (4 * j) ≠ 1) :
    (coloredJonesOperator 1 t ht).R = jonesR t := by
  have h4 : (t : ℂ) ^ 4 ≠ 1 := by simpa using ht 1 le_rfl le_rfl
  have ht0 : (t : ℂ) ≠ 0 := t.ne_zero
  have hb : (t : ℂ) ^ 2 - ((t : ℂ) ^ 2)⁻¹ ≠ 0 := by
    intro h
    apply h4
    field_simp at h
    linear_combination h
  apply LinearEquiv.toLinearMap_injective
  apply planeSqBasis.ext
  rintro ⟨k, l⟩
  rw [planeSqBasis_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, coloredJonesOperator_R_tmul,
    jonesR_apply]
  fin_cases k <;> fin_cases l <;>
    simp [jonesRFun, braceFactorial, Fin.sum_univ_two, Finset.sum_range_succ]
  all_goals (match_scalars <;> field_simp)

/-- For `n = 1` the automorphism `μ` of the coloured Jones operator is the automorphism
`jonesMu` of the Jones polynomial. -/
theorem coloredJonesOperator_one_μ (t : ℂˣ)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → (t : ℂ) ^ (4 * j) ≠ 1) :
    (coloredJonesOperator 1 t ht).μ = jonesMu t := by
  apply LinearEquiv.toLinearMap_injective
  apply plane_hom_ext
  · rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, coloredJonesOperator_μ_single,
      jonesMu_apply_zero]
    congr 1
    simp [zpow_neg]
  · rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, coloredJonesOperator_μ_single,
      jonesMu_apply_one]
    congr 1

/-- For `n = 1` the coloured Jones operator is the operator `jonesOperator` of the Jones
polynomial. -/
theorem coloredJonesOperator_one (t : ℂˣ)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → (t : ℂ) ^ (4 * j) ≠ 1) :
    coloredJonesOperator 1 t ht = jonesOperator t :=
  EnhancedYangBaxterOperator.ext' (coloredJonesOperator_one_R t ht)
    (coloredJonesOperator_one_μ t ht) (coloredJonesOperator_a 1 t ht)
    (coloredJonesOperator_b 1 t ht)

end ColoredJones

section Invariant

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- If the `R`-matrix of `E'` is `c` times the `R`-matrix of `E`, the operator of a braid `β`
for `E'` is `c ^ w(β)` times its operator for `E`, where `w` is the exponent sum. -/
theorem EnhancedYangBaxterOperator.braidRep_of_smul (E E' : EnhancedYangBaxterOperator V)
    (c : ℂˣ) (hR : E'.R.toLinearMap = (c : ℂ) • E.R.toLinearMap) {n : ℕ}
    (β : Braid.BraidGroup n) :
    ((E'.braidRep n β : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) : Module.End ℂ (⨂[ℂ]^n V)) =
      (c : ℂ) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) •
        ((E.braidRep n β : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
          Module.End ℂ (⨂[ℂ]^n V)) := by
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [EnhancedYangBaxterOperator.braidRep_σ, EnhancedYangBaxterOperator.braidRep_σ, hR,
      map_smul, Braid.BraidGroup.toAdd_exponentSum_σ, zpow_one]
  | one =>
    rw [map_one (E'.braidRep n), map_one (E.braidRep n),
      map_one (Braid.BraidGroup.exponentSum n), toAdd_one, zpow_zero, one_smul]
  | mul x y _ _ hx hy =>
    rw [map_mul (E'.braidRep n), map_mul (E.braidRep n), Units.val_mul, Units.val_mul, hx, hy,
      map_mul (Braid.BraidGroup.exponentSum n), toAdd_mul, zpow_add₀ hc, smul_mul_smul_comm]
  | inv x _ hx =>
    rw [map_inv (E'.braidRep n), map_inv (E.braidRep n),
      map_inv (Braid.BraidGroup.exponentSum n), toAdd_inv]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hx, smul_mul_smul_comm, ← zpow_add₀ hc, add_neg_cancel, zpow_zero, one_smul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The invariant of a braid does not depend on the normalisation of the `R`-matrix: the
operators `(R, μ, a, b)` and `(c R, μ, c a, b)` give the same number for every braid. -/
theorem EnhancedYangBaxterOperator.invariant_of_smul (E E' : EnhancedYangBaxterOperator V)
    (c : ℂˣ) (hR : E'.R.toLinearMap = (c : ℂ) • E.R.toLinearMap) (hμ : E'.μ = E.μ)
    (ha : E'.a = c * E.a) (hb : E'.b = E.b) {n : ℕ} (β : Braid.BraidGroup n) :
    E'.invariant β = E.invariant β := by
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  unfold EnhancedYangBaxterOperator.invariant
  rw [EnhancedYangBaxterOperator.braidRep_of_smul E E' c hR, hμ, ha, hb, LinearMap.smul_comp,
    map_smul, smul_eq_mul, Units.val_mul, mul_zpow, zpow_neg, zpow_neg, zpow_neg]
  field_simp

/-- Rescaling the `R`-matrix does not change the invariant of a braid. -/
theorem EnhancedYangBaxterOperator.invariant_scale (E : EnhancedYangBaxterOperator V) (c : ℂˣ)
    {n : ℕ} (β : Braid.BraidGroup n) : (E.scale c).invariant β = E.invariant β :=
  E.invariant_of_smul (E.scale c) c (E.scale_R_toLinearMap c) rfl rfl rfl β

/-- The operator of a braid for the transported operator `E.conj D` is the conjugate by the
tensor power of `D` of its operator for `E`: `Φ' (β) ∘ D^{⊗ n} = D^{⊗ n} ∘ Φ (β)`. -/
theorem EnhancedYangBaxterOperator.conj_braidRep (E : EnhancedYangBaxterOperator V)
    (D : V ≃ₗ[ℂ] V) {n : ℕ} (β : Braid.BraidGroup n) :
    (((E.conj D).braidRep n β : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
        Module.End ℂ (⨂[ℂ]^n V)) * PiTensorProduct.map (fun _ : Fin n => D.toLinearMap) =
      PiTensorProduct.map (fun _ : Fin n => D.toLinearMap) *
        ((E.braidRep n β : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
          Module.End ℂ (⨂[ℂ]^n V)) := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [EnhancedYangBaxterOperator.braidRep_σ, EnhancedYangBaxterOperator.braidRep_σ]
    unfold adjacentSite
    rw [twoSite_mul_map, map_mul_twoSite]
    congr 2
    refine TensorProduct.ext' fun x y => ?_
    simp [EnhancedYangBaxterOperator.conj_R_apply]
    rfl
  | one =>
    rw [map_one ((E.conj D).braidRep n), map_one (E.braidRep n), Units.val_one, one_mul, mul_one]
  | mul x y _ _ hx hy =>
    rw [map_mul ((E.conj D).braidRep n), map_mul (E.braidRep n), Units.val_mul, Units.val_mul,
      mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x _ hx =>
    rw [map_inv ((E.conj D).braidRep n), map_inv (E.braidRep n)]
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_assoc, Units.mul_inv, mul_one]

/-- The invariant of a braid does not depend on the basis in which the operator is written:
the transported operator `E.conj D` gives the same number as `E` for every braid. -/
theorem EnhancedYangBaxterOperator.conj_invariant (E : EnhancedYangBaxterOperator V)
    (D : V ≃ₗ[ℂ] V) {n : ℕ} (β : Braid.BraidGroup n) :
    (E.conj D).invariant β = E.invariant β := by
  unfold EnhancedYangBaxterOperator.invariant
  rw [EnhancedYangBaxterOperator.conj_a, EnhancedYangBaxterOperator.conj_b]
  congr 1
  have hμ : (PiTensorProduct.map fun _ : Fin n => (E.conj D).μ.toLinearMap) *
      PiTensorProduct.map (fun _ : Fin n => D.toLinearMap) =
      PiTensorProduct.map (fun _ : Fin n => D.toLinearMap) *
        PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp,
      ← PiTensorProduct.map_comp]
    congr 1
    funext j
    ext x
    simp [EnhancedYangBaxterOperator.conj_μ_apply]
  have key : ((E.conj D).braidRep n β : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
        (PiTensorProduct.map fun _ : Fin n => (E.conj D).μ.toLinearMap) =
      (PiTensorProduct.congr fun _ : Fin n => D).conj
        ((E.braidRep n β : Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ
          PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) := by
    rw [LinearEquiv.conj_apply, ← LinearEquiv.comp_toLinearMap_symm_eq]
    change _ * _ * PiTensorProduct.map (fun _ : Fin n => D.toLinearMap) =
      PiTensorProduct.map (fun _ : Fin n => D.toLinearMap) * (_ * _)
    rw [mul_assoc, hμ, ← mul_assoc, E.conj_braidRep D β, mul_assoc]
  rw [key, LinearMap.trace_conj']

/-- The invariant of the unknot, the closure of the braid on one strand, for the coloured Jones
operator of dimension `N = n + 1` is `{N} / {1}`, in the form without division:
`T * (s² - s⁻²) = s ^ (2 N) - s ^ (-2 N)`. -/
theorem coloredJonesOperator_invariant_unknot (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    (coloredJonesOperator n s hs).invariant (1 : Braid.BraidGroup 1) *
        ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      (s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹ := by
  rw [(coloredJonesOperator n s hs).invariant_one 1, pow_one, coloredJonesOperator_b,
    Units.val_one, inv_one, one_mul, coloredJonesOperator_trace_μ_mul]

end Invariant

section StateSum

open QuantumGroup QuantumGroup.Sl2RMatrix

/-- Exchanging the generators with their inverses in a letter exchanges the two matrices. -/
theorem letterMatrix_mirror {k : Type*} [Semiring k] {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) (x : Fin (m - 1) × Bool) :
    letterMatrix R R' m (x.1, !x.2) = letterMatrix R' R m x := by
  obtain ⟨i, b⟩ := x
  cases b <;> rfl

/-- The matrix of the mirror image of a word, in which every generator is exchanged with its
inverse, is the matrix of the word for the two operators exchanged. -/
theorem wordMatrix_mirror {k : Type*} [Semiring k] {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m (w.map fun a => (a.1, !a.2)) = wordMatrix R' R m w := by
  induction w with
  | nil => rw [List.map_nil, wordMatrix_nil, wordMatrix_nil]
  | cons x w ih => rw [List.map_cons, wordMatrix_cons, wordMatrix_cons, ih, letterMatrix_mirror]

/-- Ring homomorphisms carry the braiding of the tensor square of the Weyl module to the
braiding for the image of the unit. -/
theorem braidingPair_map {k S : Type*} [CommRing k] [CommRing S] (f : k →+* S) (v : kˣ) (n : ℕ) :
    (braidingPair v n).map f = braidingPair (Units.map (f : k →* S) v) n := by
  ext cd ab
  have hE : ∀ (r : ℕ) (i j : Fin (n + 1)),
      f (Sl2Weyl.EDiv v n r i j) = Sl2Weyl.EDiv (Units.map (f : k →* S) v) n r i j :=
    fun r i j => congrFun (congrFun (Sl2Weyl.map_EDiv f v n r) i) j
  have hF : ∀ (r : ℕ) (i j : Fin (n + 1)),
      f (Sl2Weyl.FDiv v n r i j) = Sl2Weyl.FDiv (Units.map (f : k →* S) v) n r i j :=
    fun r i j => congrFun (congrFun (Sl2Weyl.map_FDiv f v n r) i) j
  simp only [Matrix.map_apply, braidingPair, Matrix.of_apply, map_mul, map_sum, hE, hF,
    map_dcoeff]
  congr 1
  exact map_val_zpow v f _

/-- Ring homomorphisms carry the inverse braiding of the tensor square of the Weyl module to
the inverse braiding for the image of the unit. -/
theorem braidingPairInv_map {k S : Type*} [CommRing k] [CommRing S] (f : k →+* S) (v : kˣ)
    (n : ℕ) : (braidingPairInv v n).map f = braidingPairInv (Units.map (f : k →* S) v) n := by
  ext cd ab
  have hE : ∀ (r : ℕ) (i j : Fin (n + 1)),
      f (Sl2Weyl.EDiv v⁻¹ n r i j) = Sl2Weyl.EDiv (Units.map (f : k →* S) v)⁻¹ n r i j :=
    fun r i j => by
      rw [← map_inv]
      exact congrFun (congrFun (Sl2Weyl.map_EDiv f v⁻¹ n r) i) j
  have hF : ∀ (r : ℕ) (i j : Fin (n + 1)),
      f (Sl2Weyl.FDiv v⁻¹ n r i j) = Sl2Weyl.FDiv (Units.map (f : k →* S) v)⁻¹ n r i j :=
    fun r i j => by
      rw [← map_inv]
      exact congrFun (congrFun (Sl2Weyl.map_FDiv f v⁻¹ n r) i) j
  have hd : ∀ r : ℕ, f (dcoeff v⁻¹ r) = dcoeff (Units.map (f : k →* S) v)⁻¹ r := fun r => by
    rw [← map_inv]
    exact map_dcoeff f v⁻¹ r
  simp only [Matrix.map_apply, braidingPairInv, Matrix.of_apply, map_mul, map_sum, hE, hF, hd]
  congr 1
  rw [← map_inv]
  exact map_val_zpow v⁻¹ f _

/-- The value of the unit `v = T²` of `ℤ[T;T⁻¹]` at `T = s` is `s²`. -/
theorem map_eval₂_v (s : ℂˣ) :
    Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s : LaurentPolynomial ℤ →+* ℂ) :
      LaurentPolynomial ℤ →* ℂ) ColoredJones.v = s ^ 2 := by
  refine Units.ext ?_
  change LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s (LaurentPolynomial.T 2) = _
  rw [LaurentPolynomial.eval₂_T]
  rfl

/-- A power of a unit with a sum of exponents is the product of the powers. -/
theorem zpow_finsetSum {G ι : Type*} [CommGroup G] (u : G) (t : Finset ι) (g : ι → ℤ) :
    u ^ (∑ i ∈ t, g i) = ∏ i ∈ t, u ^ g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

/-- The value at `T = s` of the matrix `B₊` of the coloured Jones state sum. -/
theorem rPlus_map_eval₂ (n : ℕ) (s : ℂˣ) :
    (ColoredJones.rPlus (n + 1)).map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s) =
      ((s : ℂ) ^ n ^ 2)⁻¹ • braidingPair (s ^ 2) n := by
  rw [ColoredJones.rPlus_succ, Matrix.map_smul' _ _ _ (map_mul _), braidingPair_map,
    map_eval₂_v, LaurentPolynomial.eval₂_T, zpow_neg, Units.val_inv_eq_inv_val,
    ← Nat.cast_pow, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The value at `T = s` of the matrix `B₋` of the coloured Jones state sum. -/
theorem rMinus_map_eval₂ (n : ℕ) (s : ℂˣ) :
    (ColoredJones.rMinus (n + 1)).map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s) =
      (s : ℂ) ^ n ^ 2 • braidingPairInv (s ^ 2) n := by
  rw [ColoredJones.rMinus_succ, Matrix.map_smul' _ _ _ (map_mul _), braidingPairInv_map,
    map_eval₂_v, LaurentPolynomial.eval₂_T, ← Nat.cast_pow, zpow_natCast,
    Units.val_pow_eq_pow_val]

/-- The value at `T = s` of the coloured Jones invariant of the braid of a word, as a state sum
over the labellings of the strands. -/
theorem eval₂_braidInvariant_mk (n m : ℕ) (s : ℂˣ) (w : List (Fin (m - 1) × Bool)) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s
        (ColoredJones.braidInvariant n m (Braid.BraidGroup.mk m (FreeGroup.mk w))) =
      ((s ^ (((n : ℤ) ^ 2 + 2 * (n : ℤ)) * ColoredJones.wordExponent w) : ℂˣ) : ℂ) *
        ∑ f : Fin m → Fin (n + 1),
          wordMatrix (((s : ℂ) ^ n ^ 2)⁻¹ • braidingPair (s ^ 2) n)
            ((s : ℂ) ^ n ^ 2 • braidingPairInv (s ^ 2) n) m w f f *
          ∏ j, ((weylWeight n (s ^ 2) (f j) : ℂˣ) : ℂ) := by
  unfold ColoredJones.braidInvariant ColoredJones.braidTrace
  rw [← ColoredJones.braidMatrix_succ, ← ColoredJones.wordExponent_eq_exponentSum, map_mul,
    LaurentPolynomial.eval₂_T]
  congr 1
  unfold kSet ColoredJones.braidMatrix
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, map_sum, map_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  · have h := wordMatrix_map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s)
      (ColoredJones.rPlus (n + 1)) (ColoredJones.rMinus (n + 1)) m w
    rw [rPlus_map_eval₂, rMinus_map_eval₂] at h
    rw [h]
    rfl
  · rw [map_val_zpow, map_inv, map_eval₂_v, zpow_finsetSum, Units.coe_prod]
    rfl

/-- The diagonal automorphism `diagEquiv d` has the diagonal matrix with the entries `d` in the
standard basis. -/
theorem diagEquiv_toLinearMap {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℂˣ) :
    (diagEquiv d).toLinearMap =
      Matrix.toLin (Pi.basisFun ℂ I) (Pi.basisFun ℂ I) (Matrix.diagonal fun a => (d a : ℂ)) := by
  rw [Matrix.toLin_eq_toLin']
  refine LinearMap.ext fun x => funext fun a => ?_
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rfl

/-- **The invariant of the coloured Jones operator is the coloured Jones polynomial.**  For a
braid word `w` on `m` strands, the number that the enhanced Yang–Baxter operator
`coloredJonesOperator n s` attaches to the braid of `w` is the value at `T = s` of the coloured
Jones invariant, for the `(n + 1)`-dimensional representation, of the mirror image of the word,
in which every generator is exchanged with its inverse. -/
theorem coloredJonesOperator_invariant_mk (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    (coloredJonesOperator n s hs).invariant (Braid.BraidGroup.mk m (FreeGroup.mk w)) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s
        (ColoredJones.braidInvariant n m
          (Braid.BraidGroup.mk m (FreeGroup.mk (w.map fun a => (a.1, !a.2))))) := by
  rw [eval₂_braidInvariant_mk, wordMatrix_mirror, ColoredJones.wordExponent_map_not]
  unfold coloredJonesOperator
  rw [EnhancedYangBaxterOperator.conj_invariant]
  have hM : ((weylOperator n (s ^ 2) (pow_two_mul_ne_one_of_pow_four_mul hs)).scale
      (s ^ n ^ 2)).R.toLinearMap = BMW.op₂ (Pi.basisFun ℂ (Fin (n + 1)))
        ((s : ℂ) ^ n ^ 2 • braidingPairInv (s ^ 2) n) := by
    rw [EnhancedYangBaxterOperator.scale_R_toLinearMap, map_smul, Units.val_pow_eq_pow_val]
    rfl
  have hM' : ((weylOperator n (s ^ 2) (pow_two_mul_ne_one_of_pow_four_mul hs)).scale
      (s ^ n ^ 2)).R.symm.toLinearMap = BMW.op₂ (Pi.basisFun ℂ (Fin (n + 1)))
        (((s : ℂ) ^ n ^ 2)⁻¹ • braidingPair (s ^ 2) n) := by
    rw [EnhancedYangBaxterOperator.scale_R_symm_toLinearMap, map_smul, Units.val_pow_eq_pow_val]
    rfl
  have hμ : ((weylOperator n (s ^ 2) (pow_two_mul_ne_one_of_pow_four_mul hs)).scale
      (s ^ n ^ 2)).μ.toLinearMap = Matrix.toLin (Pi.basisFun ℂ (Fin (n + 1)))
        (Pi.basisFun ℂ (Fin (n + 1)))
        (Matrix.diagonal fun a => ((weylWeight n (s ^ 2) a : ℂˣ) : ℂ)) := by
    rw [EnhancedYangBaxterOperator.scale_μ, weylOperator_μ, diagEquiv_toLinearMap]
  unfold EnhancedYangBaxterOperator.invariant
  rw [EnhancedYangBaxterOperator.braidRep_mk _ (Pi.basisFun ℂ (Fin (n + 1))) _ _ hM hM' m w, hμ,
    piTensorProduct_map_diagonal, trace_toLin_comp_diagonal,
    ← ColoredJones.wordExponent_eq_exponentSum, EnhancedYangBaxterOperator.scale_a,
    EnhancedYangBaxterOperator.scale_b, weylOperator_a, weylOperator_b, Units.val_one, one_zpow,
    mul_one, ← Units.val_zpow_eq_zpow_val]
  congr 2
  have hexp : ((n ^ 2 + 2 * n : ℕ) : ℤ) * -ColoredJones.wordExponent w =
      ((n : ℤ) ^ 2 + 2 * (n : ℤ)) * -ColoredJones.wordExponent w := by
    push_cast
    ring
  rw [← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_mul, hexp]

/-- The invariant of the coloured Jones operator on a braid word on at least one strand is the
value at `T = s⁻¹` of the unnormalised coloured Jones polynomial of the word, for the dimension
`n + 1`: the `R`-matrix of the operator is the inverse braiding of the state sum, and the
polynomial of the mirror image of a word is its polynomial at `T⁻¹`. -/
theorem coloredJonesOperator_invariant_eq_unnormalized (n m : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    (coloredJonesOperator n s hs).invariant (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s⁻¹
        (ColoredJones.unnormalized (n + 1) (m + 1) w) := by
  rw [← ColoredJones.eval₂_unnormalized_mirror, ColoredJones.unnormalized_succ_succ]
  exact coloredJonesOperator_invariant_mk n s hs (m + 1) w

/-- The invariant of the coloured Jones operator of dimension `N = n + 1` is `{N} / {1}` times
the value of the normalised coloured Jones polynomial, in the form without division:
`T (β) * (s² - s⁻²) = (s ^ (2 N) - s ^ (-2 N)) * J'`, where `J'` is the value at `T = s⁻¹` of
the normalised polynomial of a word of the braid `β`. -/
theorem coloredJonesOperator_invariant_mul (n m : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    (coloredJonesOperator n s hs).invariant (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) *
        ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      ((s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s⁻¹
          (ColoredJones.normalized (n + 1) (m + 1) w) := by
  rw [coloredJonesOperator_invariant_eq_unnormalized, ColoredJones.unnormalized_succ]
  rw [map_mul, map_qInt, map_eval₂_v]
  have h := sub_inv_mul_qInt (s⁻¹ ^ 2) ((n + 1 : ℕ) : ℤ)
  rw [inv_pow, inv_inv, inv_zpow, inv_zpow, zpow_neg, inv_inv, zpow_natCast, ← pow_mul,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val] at h
  linear_combination (-LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s⁻¹
    (ColoredJones.normalized (n + 1) (m + 1) w)) * h

/-- **The invariant of the coloured Jones operator vanishes at the root of unity.**  If
`q = s⁴` is a primitive `N`-th root of unity, `N = n + 1 ≥ 2`, the coloured Jones operator of
dimension `N` attaches the number `0` to every braid on at least one strand. -/
theorem coloredJonesOperator_invariant_eq_zero (n m : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (h1 : (s : ℂ) ^ (4 * (n + 1)) = 1) (β : Braid.BraidGroup (m + 1)) :
    (coloredJonesOperator n s hs).invariant β = 0 := by
  obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective (m + 1) β
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  have h := coloredJonesOperator_invariant_mul n m s hs w
  have h2 : (s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹ = 0 := by
    have h3 : (s : ℂ) ^ (2 * (n + 1)) * (s : ℂ) ^ (2 * (n + 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      ring
    rw [sub_eq_zero]
    exact eq_inv_of_mul_eq_one_left h3
  have h4 : (s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹ ≠ 0 := by
    intro h5
    have h6 : (s : ℂ) ^ 2 * (s : ℂ) ^ 2 = 1 := by
      nth_rewrite 2 [sub_eq_zero.mp h5]
      exact mul_inv_cancel₀ (pow_ne_zero 2 s.ne_zero)
    refine hs 1 le_rfl hn ?_
    rw [← h6, ← pow_add]
  rw [h2, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right h4

end StateSum

end YangBaxter
