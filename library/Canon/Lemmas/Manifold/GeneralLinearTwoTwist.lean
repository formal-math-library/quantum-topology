import Canon.Lemmas.Manifold.UnitsTwist
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis

/-!
# The standard classical twist of `GL₂(ℝ)`

On the Lie algebra `𝔤𝔩₂(ℝ)` of the real `2 × 2` matrices write `E_ij` for the matrix units. Half
the Casimir element of the trace form, `c = ½ Σ E_ij ⊗ E_ji`, is nondegenerate, invariant and
symmetric, and `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` is a classical twist for it: the sum `t + c` is the
standard r-matrix.

* `LieGroup.gl2Casimir`, `LieGroup.gl2Twist`: the tensors `c` and `t`, with the contractions of
  `c + t` and of its mirror image `c - t` with a linear form: `(ξ ⊗ id)(c + t)` is upper and
  `(id ⊗ ξ)(c + t)` is lower triangular.
* `LieGroup.gl2_lie_single`: the brackets of the matrix units.
* `LieGroup.isInvariantPairing_gl2Casimir`: `c` is nondegenerate, invariant and symmetric.
* `LieGroup.classicalYangBaxter_gl2Twist`: the classical Yang–Baxter expression of `t` is
  `-[c₁₂, c₁₃]`.
* `LieGroup.isClassicalTwist_gl2`: the pair `(c, t)` is a classical twist datum on the Lie
  algebra of the Lie group `GL₂(ℝ)`.
* `LieGroup.gl2RMatrix`: the standard r-matrix `t + c = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁`,
  with symmetric part `c` and antisymmetric part `t`.
* `LieGroup.isClassicalYangBaxter_gl2`, `LieGroup.isClassicalTwist_gl2_parts`: on the Lie algebra
  of the Lie group `GL₂(ℝ)` the standard r-matrix solves the classical Yang–Baxter equation, and
  its antisymmetric part is a classical twist for its symmetric part.
-/

open scoped Manifold TensorProduct

namespace LieGroup

open Matrix TensorProduct

/-- The symmetric element `c = ½ Σ E_ij ⊗ E_ji` of `𝔤𝔩₂ ⊗ 𝔤𝔩₂`, half the Casimir element of the
trace form. -/
noncomputable def gl2Casimir : Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (single 0 0 (1 : ℝ) ⊗ₜ[ℝ] single 0 0 (1 : ℝ) +
    single 1 1 (1 : ℝ) ⊗ₜ[ℝ] single 1 1 (1 : ℝ) + single 0 1 (1 : ℝ) ⊗ₜ[ℝ] single 1 0 (1 : ℝ) +
    single 1 0 (1 : ℝ) ⊗ₜ[ℝ] single 0 1 (1 : ℝ))

/-- The antisymmetric element `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` of `𝔤𝔩₂ ⊗ 𝔤𝔩₂`, the standard
classical twist. -/
noncomputable def gl2Twist : Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (single 1 0 (1 : ℝ) ⊗ₜ[ℝ] single 0 1 (1 : ℝ) -
    single 0 1 (1 : ℝ) ⊗ₜ[ℝ] single 1 0 (1 : ℝ))

/-- The standard r-matrix `r = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁` of `𝔤𝔩₂`. -/
noncomputable def gl2RMatrix : Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (single 0 0 (1 : ℝ) ⊗ₜ[ℝ] single 0 0 (1 : ℝ) +
    single 1 1 (1 : ℝ) ⊗ₜ[ℝ] single 1 1 (1 : ℝ)) + single 1 0 (1 : ℝ) ⊗ₜ[ℝ] single 0 1 (1 : ℝ)

/-- For `r = c + t` the contraction `(ξ ⊗ id)(r)` is upper triangular. -/
theorem lid_rTensor_gl2Casimir_add_gl2Twist (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    TensorProduct.lid ℝ _ (ξ.rTensor _ (gl2Casimir + gl2Twist)) =
      (1 / 2 * ξ (single 0 0 1)) • single 0 0 (1 : ℝ) +
        (1 / 2 * ξ (single 1 1 1)) • single 1 1 (1 : ℝ) +
          ξ (single 1 0 1) • single 0 1 (1 : ℝ) := by
  simp only [gl2Casimir, gl2Twist, map_add, map_sub, map_smul, smul_add, smul_sub,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  module

/-- For `r = c + t` the contraction `(id ⊗ ξ)(r)` is lower triangular. -/
theorem rid_lTensor_gl2Casimir_add_gl2Twist (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    TensorProduct.rid ℝ _ (ξ.lTensor _ (gl2Casimir + gl2Twist)) =
      (1 / 2 * ξ (single 0 0 1)) • single 0 0 (1 : ℝ) +
        (1 / 2 * ξ (single 1 1 1)) • single 1 1 (1 : ℝ) +
          ξ (single 0 1 1) • single 1 0 (1 : ℝ) := by
  simp only [gl2Casimir, gl2Twist, map_add, map_sub, map_smul, smul_add, smul_sub,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  module

/-- For `r = c - t` the contraction `(ξ ⊗ id)(r)` is lower triangular. -/
theorem lid_rTensor_gl2Casimir_sub_gl2Twist (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    TensorProduct.lid ℝ _ (ξ.rTensor _ (gl2Casimir - gl2Twist)) =
      (1 / 2 * ξ (single 0 0 1)) • single 0 0 (1 : ℝ) +
        (1 / 2 * ξ (single 1 1 1)) • single 1 1 (1 : ℝ) +
          ξ (single 0 1 1) • single 1 0 (1 : ℝ) := by
  simp only [gl2Casimir, gl2Twist, map_add, map_sub, map_smul, smul_add, smul_sub,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  module

/-- For `r = c - t` the contraction `(id ⊗ ξ)(r)` is upper triangular. -/
theorem rid_lTensor_gl2Casimir_sub_gl2Twist (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    TensorProduct.rid ℝ _ (ξ.lTensor _ (gl2Casimir - gl2Twist)) =
      (1 / 2 * ξ (single 0 0 1)) • single 0 0 (1 : ℝ) +
        (1 / 2 * ξ (single 1 1 1)) • single 1 1 (1 : ℝ) +
          ξ (single 1 0 1) • single 0 1 (1 : ℝ) := by
  simp only [gl2Casimir, gl2Twist, map_add, map_sub, map_smul, smul_add, smul_sub,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  module

section Commutator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `⁅E_ij, E_kl⁆ = δ_jk E_il - δ_li E_kj`. -/
theorem gl2_lie_single (i j k l : Fin 2) :
    (⁅single i j (1 : ℝ), single k l (1 : ℝ)⁆ : Matrix (Fin 2) (Fin 2) ℝ) =
      (if j = k then single i l 1 else 0) - (if l = i then single k j 1 else 0) := by
  rw [Ring.lie_def]
  split_ifs with h1 h2 h2 <;>
    simp [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, h1, h2]

/-- The element `c` is symmetric. -/
theorem comm_gl2Casimir : TensorProduct.comm ℝ _ _ gl2Casimir = gl2Casimir := by
  simp only [gl2Casimir, map_smul, map_add, TensorProduct.comm_tmul]
  congr 1
  abel

/-- The element `c` is invariant under each matrix unit. -/
theorem lie_single_gl2Casimir (i j : Fin 2) : ⁅single i j (1 : ℝ), gl2Casimir⁆ = 0 := by
  have key : ⁅single i j (1 : ℝ), (single 0 0 (1 : ℝ) ⊗ₜ[ℝ] single 0 0 (1 : ℝ) +
      single 1 1 (1 : ℝ) ⊗ₜ[ℝ] single 1 1 (1 : ℝ) + single 0 1 (1 : ℝ) ⊗ₜ[ℝ] single 1 0 (1 : ℝ) +
      single 1 0 (1 : ℝ) ⊗ₜ[ℝ] single 0 1 (1 : ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ)⁆ = 0 := by
    simp only [lie_add, TensorProduct.LieModule.lie_tmul_right, gl2_lie_single]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero,
        zero_sub, sub_tmul, tmul_sub, tmul_neg, neg_tmul, tmul_zero, zero_tmul] <;>
      abel
  exact (lie_smul (1 / 2 : ℝ) _ _).trans ((congrArg _ key).trans (smul_zero _))

/-- The element `c` is invariant under `𝔤𝔩₂`. -/
theorem lie_gl2Casimir (x : Matrix (Fin 2) (Fin 2) ℝ) : ⁅x, gl2Casimir⁆ = 0 := by
  rw [← (Matrix.stdBasis ℝ (Fin 2) (Fin 2)).sum_repr x]
  simp only [sum_lie, smul_lie, Fintype.sum_prod_type, Matrix.stdBasis_eq_single,
    lie_single_gl2Casimir, smul_zero, Finset.sum_const_zero]

/-- Contracting the first leg of `c` with `ξ` gives `½ Σ ξ(E_ij) E_ji`. -/
theorem lid_rTensor_gl2Casimir (ξ : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    TensorProduct.lid ℝ _ (ξ.rTensor _ gl2Casimir) =
      (1 / 2 : ℝ) • (ξ (single 0 0 1) • single 0 0 (1 : ℝ) + ξ (single 1 1 1) • single 1 1 (1 : ℝ) +
        ξ (single 0 1 1) • single 1 0 (1 : ℝ) + ξ (single 1 0 1) • single 0 1 (1 : ℝ)) := by
  simp [gl2Casimir]

/-- The element `c` is nondegenerate, invariant and symmetric. -/
theorem isInvariantPairing_gl2Casimir : LieAlgebra.IsInvariantPairing ℝ gl2Casimir := by
  refine ⟨comm_gl2Casimir, lie_gl2Casimir, fun ξ η h => ?_, fun X => ?_⟩
  · beta_reduce at h
    rw [lid_rTensor_gl2Casimir, lid_rTensor_gl2Casimir] at h
    refine (Matrix.stdBasis ℝ (Fin 2) (Fin 2)).ext fun p => ?_
    rw [Matrix.stdBasis_eq_single]
    obtain ⟨i, j⟩ := p
    have := congrFun (congrFun h j) i
    fin_cases i <;> fin_cases j <;> simpa [Matrix.single_apply] using this
  · refine ⟨(2 * X 0 0) • Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (0 : Fin 2) +
      (2 * X 1 1) • Matrix.entryLinearMap ℝ ℝ (1 : Fin 2) (1 : Fin 2) +
      (2 * X 1 0) • Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (1 : Fin 2) +
      (2 * X 0 1) • Matrix.entryLinearMap ℝ ℝ (1 : Fin 2) (0 : Fin 2), ?_⟩
    beta_reduce
    rw [lid_rTensor_gl2Casimir]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The classical Yang–Baxter expression of `t` is `-[c₁₂, c₁₃]`. -/
theorem classicalYangBaxter_gl2Twist :
    LieAlgebra.classicalYangBaxter ℝ gl2Twist = -LieAlgebra.cartanTrivector ℝ gl2Casimir := by
  rw [LieAlgebra.classicalYangBaxter_eq_map, LieAlgebra.cartanTrivector_eq_map]
  simp only [gl2Twist, gl2Casimir, tmul_add, add_tmul, tmul_sub, sub_tmul, ← smul_tmul',
    tmul_smul, map_add, map_sub, map_smul, LieAlgebra.classicalYangBaxterMap_tmul,
    LieAlgebra.cartanTrivectorMap_tmul, gl2_lie_single]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, zero_sub, tmul_zero,
    zero_tmul]
  module

/-- For the commutator bracket of the real `2 × 2` matrices, `t` is a classical twist for
`c`. -/
theorem isClassicalTwist_gl2_commutator : LieAlgebra.IsClassicalTwist ℝ gl2Casimir gl2Twist :=
  ⟨isInvariantPairing_gl2Casimir,
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨single 1 0 1, single 0 1 1, rfl⟩),
    classicalYangBaxter_gl2Twist⟩

/-- The sum `t + c` is the standard r-matrix. -/
theorem gl2Twist_add_gl2Casimir : gl2Twist + gl2Casimir = gl2RMatrix := by
  simp only [gl2Twist, gl2Casimir, gl2RMatrix, smul_add, smul_sub]
  module

/-- The symmetric part of the standard r-matrix is `c`. -/
theorem half_gl2RMatrix_add_comm :
    (⅟2 : ℝ) • (gl2RMatrix + TensorProduct.comm ℝ _ _ gl2RMatrix) = gl2Casimir := by
  simp only [gl2Casimir, gl2RMatrix, map_add, map_smul, TensorProduct.comm_tmul, smul_add,
    invOf_eq_inv]
  module

/-- The antisymmetric part of the standard r-matrix is `t`. -/
theorem half_gl2RMatrix_sub_comm :
    (⅟2 : ℝ) • (gl2RMatrix - TensorProduct.comm ℝ _ _ gl2RMatrix) = gl2Twist := by
  simp only [gl2Twist, gl2RMatrix, map_add, map_smul, TensorProduct.comm_tmul, smul_add,
    smul_sub, invOf_eq_inv]
  module

/-- For the commutator bracket of the real `2 × 2` matrices, the standard r-matrix solves the
classical Yang–Baxter equation. -/
theorem isClassicalYangBaxter_gl2_commutator : LieAlgebra.IsClassicalYangBaxter ℝ gl2RMatrix := by
  rw [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter_eq_map]
  simp only [gl2RMatrix, tmul_add, add_tmul, ← smul_tmul', tmul_smul, smul_add, map_add,
    map_smul, LieAlgebra.classicalYangBaxterMap_tmul, gl2_lie_single]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, zero_sub, sub_self,
    tmul_zero, zero_tmul, tmul_neg, neg_tmul, tmul_sub, sub_tmul, smul_zero, add_zero, zero_add]
  module

end Commutator

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 1100] UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace

/-- On the Lie algebra of the Lie group `GL₂(ℝ)`, the antisymmetric tensor
`t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)` is a classical twist for `c = ½ Σ E_ij ⊗ E_ji`. -/
theorem isClassicalTwist_gl2 :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ℝ gl2Casimir gl2Twist :=
  (Units.isClassicalTwist_iff gl2Casimir gl2Twist).2 isClassicalTwist_gl2_commutator

/-- On the Lie algebra of the Lie group `GL₂(ℝ)` the standard r-matrix solves the classical
Yang–Baxter equation. -/
theorem isClassicalYangBaxter_gl2 :
    LieAlgebra.IsClassicalYangBaxter (L := GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ℝ gl2RMatrix :=
  (Units.isClassicalYangBaxter_iff gl2RMatrix).2 isClassicalYangBaxter_gl2_commutator

/-- On the Lie algebra of the Lie group `GL₂(ℝ)` the antisymmetric part of the standard r-matrix
is a classical twist for its symmetric part. -/
theorem isClassicalTwist_gl2_parts :
    LieAlgebra.IsClassicalTwist (L := GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ℝ
      ((⅟2 : ℝ) • (gl2RMatrix + TensorProduct.comm ℝ _ _ gl2RMatrix))
      ((⅟2 : ℝ) • (gl2RMatrix - TensorProduct.comm ℝ _ _ gl2RMatrix)) := by
  rw [half_gl2RMatrix_add_comm, half_gl2RMatrix_sub_comm]
  exact isClassicalTwist_gl2

end LieGroup
