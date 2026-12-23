import Canon.Lemmas.TensorCat.KreinSpace
import Canon.TensorCat.Ribbon

/-!
# Duals of finite-dimensional Kreĭn spaces
-/

noncomputable section

namespace TensorCat.KreinSpace

open CategoryTheory MonoidalCategory
open scoped TensorProduct InnerProductSpace

variable (X : KreinSpace)

/-- An orthonormal basis of a Kreĭn space. -/
abbrev onb : OrthonormalBasis (Fin (Module.finrank ℂ X)) ℂ X := stdOrthonormalBasis ℂ X

/-- The transpose of the symmetry in the orthonormal basis. -/
def transposeSymmetry : X →ₗ[ℂ] X :=
  Matrix.toLin X.onb.toBasis X.onb.toBasis
    (LinearMap.toMatrix X.onb.toBasis X.onb.toBasis X.symmetry).transpose

/-- The dual of a Kreĭn space: the same inner product space with the transposed symmetry. -/
def dual : KreinSpace where
  carrier := X
  symmetry := X.transposeSymmetry
  symmetry_comp_symmetry := by
    rw [transposeSymmetry, ← Matrix.toLin_mul, ← Matrix.transpose_mul, ← LinearMap.toMatrix_comp,
      X.symmetry_comp_symmetry, LinearMap.toMatrix_id, Matrix.transpose_one, Matrix.toLin_one]
  adjoint_symmetry := by
    have h : (LinearMap.toMatrix X.onb.toBasis X.onb.toBasis X.symmetry).conjTranspose =
        LinearMap.toMatrix X.onb.toBasis X.onb.toBasis X.symmetry := by
      rw [← LinearMap.toMatrix_adjoint, X.adjoint_symmetry]
    rw [transposeSymmetry, ← Matrix.toLin_conjTranspose]
    exact congrArg (fun N : Matrix _ _ ℂ =>
      Matrix.toLin X.onb.toBasis X.onb.toBasis N.transpose) h

/-- The bilinear form for which the orthonormal basis is orthonormal. -/
def bilin : X →ₗ[ℂ] X →ₗ[ℂ] ℂ :=
  ∑ i, (LinearMap.mul ℂ ℂ).compl₁₂ (innerₛₗ ℂ (X.onb i)) (innerₛₗ ℂ (X.onb i))

theorem bilin_apply (x y : X) : X.bilin x y = ∑ i, ⟪X.onb i, x⟫_ℂ * ⟪X.onb i, y⟫_ℂ := by
  simp [bilin]

theorem bilin_comm (x y : X) : X.bilin x y = X.bilin y x := by
  rw [bilin_apply, bilin_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem bilin_onb (i : Fin (Module.finrank ℂ X)) (y : X) :
    X.bilin (X.onb i) y = ⟪X.onb i, y⟫_ℂ := by
  rw [bilin_apply, Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K, X.onb.orthonormal.1]; simp
  · intro j _ hj
    rw [X.onb.orthonormal.2 hj, zero_mul]
  · simp

/-- The transposed symmetry is the transpose for the bilinear form. -/
theorem bilin_symmetry (x y : X) :
    X.bilin (X.symmetry x) y = X.bilin x (X.transposeSymmetry y) := by
  suffices h : X.bilin.comp X.symmetry = X.bilin.compl₂ X.transposeSymmetry from
    LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine X.onb.toBasis.ext fun i => X.onb.toBasis.ext fun j => ?_
  have h1 := LinearMap.toMatrix_apply X.onb.toBasis X.onb.toBasis X.symmetry j i
  have h2 := Matrix.toLin_self X.onb.toBasis X.onb.toBasis
    (LinearMap.toMatrix X.onb.toBasis X.onb.toBasis X.symmetry).transpose j
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.compl₂_apply] at h1 h2 ⊢
  rw [bilin_comm, bilin_onb, bilin_onb, transposeSymmetry, h2, inner_sum]
  simp only [Matrix.transpose_apply, inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K, X.onb.orthonormal.1, h1,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp
  · intro k _ hk
    rw [X.onb.orthonormal.2 hk.symm, mul_zero]
  · simp

/-- The coevaluation of the dual. -/
def coev : 𝟙_ KreinSpace ⟶ X ⊗ X.dual :=
  LinearMap.toSpanSingleton ℂ (X ⊗[ℂ] X) (∑ i, X.onb i ⊗ₜ X.onb i)

/-- The evaluation of the dual. -/
def ev : X.dual ⊗ X ⟶ 𝟙_ KreinSpace :=
  TensorProduct.lift X.bilin

/-- A vector is the sum of its components. -/
theorem sum_bilin_smul (x : X) : ∑ i, X.bilin x (X.onb i) • X.onb i = x := by
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (X.onb.sum_repr' x)
  rw [bilin_comm, bilin_onb]

/-- The pairing of a Kreĭn space with its dual. -/
@[reducible]
def exactPairing : ExactPairing X X.dual where
  coevaluation' := X.coev
  evaluation' := X.ev
  coevaluation_evaluation' := by
    refine TensorProduct.ext' fun (x : X) (c : ℂ) => ?_
    change ((TensorProduct.lift X.bilin).rTensor X) ((TensorProduct.assoc ℂ X X X).symm
      (x ⊗ₜ LinearMap.toSpanSingleton ℂ (X ⊗[ℂ] X) (∑ i, X.onb i ⊗ₜ X.onb i) c)) =
        (1 : ℂ) ⊗ₜ[ℂ] (c • x)
    conv_rhs => rw [← X.sum_bilin_smul x, Finset.smul_sum, TensorProduct.tmul_sum]
    simp only [LinearMap.toSpanSingleton_apply, Finset.smul_sum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lift.tmul, smul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
  evaluation_coevaluation' := by
    refine TensorProduct.ext' fun (c : ℂ) (x : X) => ?_
    change ((TensorProduct.lift X.bilin).lTensor X) (TensorProduct.assoc ℂ X X X
      (LinearMap.toSpanSingleton ℂ (X ⊗[ℂ] X) (∑ i, X.onb i ⊗ₜ X.onb i) c ⊗ₜ x)) =
        (c • x) ⊗ₜ[ℂ] (1 : ℂ)
    conv_rhs => rw [← X.sum_bilin_smul x, Finset.smul_sum, TensorProduct.sum_tmul]
    simp only [LinearMap.toSpanSingleton_apply, Finset.smul_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, TensorProduct.lift.tmul, bilin_comm, ← TensorProduct.smul_tmul',
      TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- With the trivial twist the coevaluation has the adjoint that a Hermitian ribbon category asks
for. -/
theorem kreinAdjoint_coev : kreinAdjoint X.coev = (β_ X X.dual).hom ≫ X.ev := by
  refine TensorProduct.ext' fun (x : X) (y : X) => ?_
  change LinearMap.adjoint (LinearMap.toSpanSingleton ℂ (X ⊗[ℂ] X) (∑ i, X.onb i ⊗ₜ X.onb i))
    (X.symmetry x ⊗ₜ X.transposeSymmetry y) = X.bilin y x
  have h (t : X ⊗[ℂ] X) : LinearMap.adjoint
      (LinearMap.toSpanSingleton ℂ (X ⊗[ℂ] X) (∑ i, X.onb i ⊗ₜ X.onb i)) t =
      ∑ i, ⟪X.onb i ⊗ₜ[ℂ] X.onb i, t⟫_ℂ := by
    have h1 := LinearMap.adjoint_inner_right
      (LinearMap.toSpanSingleton ℂ (X ⊗[ℂ] X) (∑ i, X.onb i ⊗ₜ X.onb i)) (1 : ℂ) t
    rw [LinearMap.toSpanSingleton_apply, one_smul, sum_inner] at h1
    rw [← h1]
    simp
  rw [h]
  simp only [TensorProduct.inner_tmul]
  rw [← bilin_apply, bilin_symmetry, bilin_comm]
  exact congrArg (X.bilin · x) (LinearMap.congr_fun X.dual.symmetry_comp_symmetry y)

end TensorCat.KreinSpace
