/-
The dimension of a strand in the category of the vector representation of quantum sl_n.
-/
import Canon.Lemmas.Links3.SLnSkein.VectorRibbon
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.VerlindeSL.RibbonTrace

/-!
# The dimension of a strand

* `Published3.SLnVector.VectorCat.ribbonDim_strand`: the dimension of a strand, the value of a
  circle without framing, is `(-1)^(n-1) [n]`.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory QuantumGroup FDComod VerlindeSL

namespace Published3.SLnVector.VectorCat

variable (v : ℂˣ) (n : ℕ)

/-- Closing a strand through the braiding and the twist. -/
theorem sum_evLin_braidMap_signedKink :
    ∑ a : Fin n, evLin ℂ n ((OqSL.rForm (scale_pow_mul v n)).braidMap (ofMatrix OqSL.x isComatrix_x)
      (ofMatrix (fun i l => HopfAlgebra.antipode ℂ (OqSL.x l i)) isComatrix_x.transpose_antipode)
      (act ((OqSL.rForm (scale_pow_mul v n)).kinkForm (signedPivot (v ^ (2 * n)) n))
        (ofMatrix OqSL.x isComatrix_x) (Pi.basisFun ℂ (Fin n) a) ⊗ₜ[ℂ]
          Pi.basisFun ℂ (Fin n) a)) =
      (-1) ^ (n - 1) * ∑ i : Fin n, ((v ^ (2 * n) : ℂˣ) : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [act_basis _ (ofMatrix OqSL.x isComatrix_x) (Pi.basisFun ℂ (Fin n)), TensorProduct.sum_tmul,
    map_sum, map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (((OqSL.rForm (scale_pow_mul v n)).sum_drinfeld_mul_kinkForm (signedPivot (v ^ (2 * n)) n)
      antipode_antipode_hitL_signedPivot isComatrix_x a a).trans ?_)
  · rw [← TensorProduct.smul_tmul', map_smul, map_smul, evLin_braidMap, coeff_ofMatrix, smul_eq_mul,
      mul_comm]
  · rw [signedPivot_x, if_pos rfl, pivotWeight_eq_zpow]

/-- The dimension of a strand is `(-1)^(n-1) [n]`. -/
theorem ribbonDim_strand : TensorCat.ribbonDim (twist v n) (strand v n) =
    ((-1) ^ (n - 1) * ∑ i : Fin n, ((v ^ (2 * n) : ℂˣ) : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) •
      𝟙 (𝟙_ (VectorCat v n)) := by
  have hx := isComatrix_x (q := v ^ (2 * n)) (n := n)
  let M := ofMatrix (fun i j => HopfAlgebra.antipode ℂ (OqSL.x (q := v ^ (2 * n)) j i))
    hx.transpose_antipode
  let p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) M :=
    exactPairingOfMatrix _ _ hx hx.transpose_antipode hx.sum_mul_antipode hx.sum_antipode_mul
  let M' : VectorCat v n := ⟨M, .dual p⟩
  let pM' : ExactPairing (strand v n) M' := (IsStrandProduct v n).exactPairingFullSubcategory _ _
  refine (TensorCat.RevBraided.ribbonDim_twist isRibbon_twist (strand v n)).symm.trans ?_
  let _ : BraidedCategory (VectorCat v n) := reverseBraiding _
  change TensorCat.ribbonDim (twist v n).symm (strand v n) = _
  rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_rightTrace_of_exactPairing (twist v n).symm
    (strand v n) M']
  dsimp only [Pivotal.rightTrace]
  rw [Pivotal.twistedSwap_evaluation]
  refine ObjectProperty.hom_ext _ (FDComod.hom_ext (LinearMap.ext_ring ?_))
  let X := ofMatrix OqSL.x hx
  change evLin ℂ n ((OqSL.rForm (scale_pow_mul v n)).braidMap X M
    ((act ((OqSL.rForm (scale_pow_mul v n)).kinkForm (signedPivot (v ^ (2 * n)) n)) X).rTensor M
      ((LinearMap.id : X →ₗ[ℂ] X).rTensor M
        (LinearMap.toSpanSingleton ℂ _ (coevVec ℂ n) 1)))) = ((-1) ^ (n - 1) * ∑ i : Fin n,
          ((v ^ (2 * n) : ℂˣ) : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) • (1 : ℂ)
  rw [LinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul, mul_one,
    ← sum_evLin_braidMap_signedKink]
  simp only [X, M, coevVec, map_sum, LinearMap.rTensor_tmul, Pi.basisFun_apply, LinearMap.id_apply]

end Published3.SLnVector.VectorCat
