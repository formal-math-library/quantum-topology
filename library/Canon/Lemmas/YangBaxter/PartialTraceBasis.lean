import Canon.Lemmas.YangBaxter.PartialTrace
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The partial trace in coordinates

For a basis `b` of the traced factor `V`, the partial trace of an endomorphism `X` of `W ⊗ V`
is `w ↦ ∑ j, (id ⊗ b.coord j) (X (w ⊗ b j))`; with a basis of `W` as well, the matrix of the
partial trace is obtained from the matrix of `X` by summing over the repeated index of `V`.
-/

open TensorProduct

namespace YangBaxter

variable {k : Type*} [CommRing k] {W V : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- The partial trace in a basis `b` of the second factor: `Tr₂ X` sends `w` to the sum over `j`
of the image of `X (w ⊗ b j)` under `id ⊗ b.coord j : W ⊗ V → W ⊗ k ≃ W`. -/
theorem partialTraceRight_apply_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k V) (X : Module.End k (W ⊗[k] V)) (w : W) :
    partialTraceRight k W V X w =
      ∑ j, TensorProduct.rid k W (LinearMap.lTensor W (b.coord j) (X (w ⊗ₜ[k] b j))) := by
  induction X using end_tensor_induction with
  | hmap f g =>
    simp only [partialTraceRight_map, LinearMap.smul_apply, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply]
    rw [← Finset.sum_smul, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    simp [LinearMap.toMatrix_apply]
  | hadd X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY, Finset.sum_add_distrib]

/-- The matrix of the partial trace: in bases `bW` of `W` and `bV` of `V`, the entry `(i, i')` of
`Tr₂ X` is the sum over `j` of the entries `((i, j), (i', j))` of `X`. -/
theorem toMatrix_partialTraceRight {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (bW : Module.Basis ι k W) (bV : Module.Basis κ k V)
    (X : Module.End k (W ⊗[k] V)) (i i' : ι) :
    LinearMap.toMatrix bW bW (partialTraceRight k W V X) i i' =
      ∑ j, LinearMap.toMatrix (bW.tensorProduct bV) (bW.tensorProduct bV) X (i, j) (i', j) := by
  induction X using end_tensor_induction with
  | hmap f g =>
    rw [partialTraceRight_map, map_smul, Matrix.smul_apply, smul_eq_mul,
      LinearMap.trace_eq_matrix_trace k bV, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.toMatrix_map, Matrix.kroneckerMap_apply, Matrix.diag_apply, mul_comm]
  | hadd X Y hX hY =>
    simp only [map_add, Matrix.add_apply, hX, hY, Finset.sum_add_distrib]

end YangBaxter
