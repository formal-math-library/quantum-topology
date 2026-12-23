import Canon.Lemmas.Links3.YangBaxter.KauffmanBraiding
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Kauffman braiding of the orthogonal group

The flip of `V ⊗ V` for `V = K ^ N`, with the dot product as the cap, is a Kauffman braiding with
the parameters `q = r = 1`.
-/

open scoped TensorProduct

namespace Published3

/-- The flip and the dot product on `K ^ N`, the vector representation of the orthogonal group. -/
noncomputable def dotBraiding (K : Type*) [Field K] (N : ℕ) :
    KauffmanBraiding K (Fin N → K) 1 1 where
  crossing := TensorProduct.comm K _ _
  cup := ∑ i, Pi.single i 1 ⊗ₜ[K] Pi.single i 1
  cap := TensorProduct.lift (dotProductBilin K K)
  capLeft_cup v := by
    simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul, capLeft_tmul]
    ext i
    simp [Pi.single_apply]
  capRight_cup v := by
    simp only [TensorProduct.sum_tmul, map_sum, capRight_tmul]
    ext i
    simp [Pi.single_apply]
  yang_baxter := by
    refine TensorProduct.ext_threefold fun x y z => ?_
    simp [YangBaxter.lTensorAssoc]
  cap_slide := by
    refine TensorProduct.ext_threefold fun x y z => ?_
    simp [YangBaxter.lTensorAssoc, capRight_tmul, capLeft_tmul]
  skein x := by
    simp
  crossing_cup := by
    simp

end Published3
