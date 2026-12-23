/-
The trace of the ribbon structure of the tilting comodules is the quantum trace.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.VerlindeSL.RibbonTilting

/-!
# The trace of the ribbon structure of the tilting comodules

For `c ^ n * q = 1` the trace of `VerlindeSL.tiltingTwist` is the quantum trace
`VerlindeSL.tiltingTrace`, for every choice of duals
(`VerlindeSL.ribbonTrace_tiltingTwist`): the Drinfeld form of the r-form times the kink form of
the pivot is the pivot.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup FDComod

namespace VerlindeSL

variable {q : ℂˣ} {n d : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

section Matrix

variable (C : Fin d → Fin d → (OqSL ℂ q n).1) (hC : IsComatrix (k := ℂ) C)

theorem coeff_ofMatrix (i j : Fin d) :
    coeff (ofMatrix C hC) (Pi.basisFun ℂ (Fin d)) i j = C i j := by
  rw [coeff, Pi.basisFun_apply, ofMatrix_coact_single, map_sum, Finset.sum_eq_single i]
  · rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_pos rfl]
  · intro u _ hu
    rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_neg (Ne.symm hu)]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The braiding of a matrix comodule with its dual followed by the evaluation. -/
theorem evLin_braidMap (j a : Fin d) :
    evLin ℂ d ((OqSL.rForm hc).braidMap (ofMatrix C hC)
      (ofMatrix (fun i l => HopfAlgebra.antipode ℂ (C l i)) hC.transpose_antipode)
      (Pi.basisFun ℂ (Fin d) j ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin d) a)) =
      (OqSL.rForm hc).drinfeldMatrix C a j := by
  rw [RForm.braidMap_basis]
  simp only [coeff_ofMatrix, map_sum, map_smul, Pi.basisFun_apply, evLin_single_tmul_single,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    RForm.drinfeldMatrix]

/-- The kink, the braiding with the dual and the evaluation on basis vectors give the pivot. -/
theorem evLin_braidMap_kink_basis (a l : Fin d) :
    evLin ℂ d ((OqSL.rForm hc).braidMap (ofMatrix C hC)
      (ofMatrix (fun i j => HopfAlgebra.antipode ℂ (C j i)) hC.transpose_antipode)
      (act ((OqSL.rForm hc).kinkForm (pivot q n)) (ofMatrix C hC)
        (Pi.basisFun ℂ (Fin d) l) ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin d) a)) = pivot q n (C a l) := by
  rw [act_basis _ (ofMatrix C hC) (Pi.basisFun ℂ (Fin d)), TensorProduct.sum_tmul, map_sum,
    map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    ((OqSL.rForm hc).sum_drinfeld_mul_kinkForm (pivot q n) antipode_antipode_hitL_pivot hC a l)
  rw [← TensorProduct.smul_tmul', map_smul, map_smul, evLin_braidMap, coeff_ofMatrix, smul_eq_mul,
    mul_comm]

/-- Closing an endomorphism of a matrix comodule through the braiding and the kink gives the
quantum trace. -/
theorem sum_evLin_braidMap_kink (g : ofMatrix C hC ⟶ ofMatrix C hC) :
    ∑ a, evLin ℂ d ((OqSL.rForm hc).braidMap (ofMatrix C hC)
      (ofMatrix (fun i l => HopfAlgebra.antipode ℂ (C l i)) hC.transpose_antipode)
      (act ((OqSL.rForm hc).kinkForm (pivot q n)) (ofMatrix C hC)
        (Hom.toLinearMap g (Pi.basisFun ℂ (Fin d) a)) ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin d) a)) =
      quantumTraceB (ofMatrix C hC) g := by
  rw [quantumTrace_apply, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)),
    Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, Pi.basisFun_repr]
  generalize Hom.toLinearMap g (Pi.basisFun ℂ (Fin d) a) = v
  rw [← (Pi.basisFun ℂ (Fin d)).sum_repr v]
  simp only [map_sum, map_smul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul',
    Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun x _ => congrArg _
    ((evLin_braidMap_kink_basis hc C hC a x).trans (by
      simp [pivotMap_ofMatrix_apply hC, Pi.single_apply]))

end Matrix

/-- The trace of the twist of the tilting comodules is the quantum trace, for every choice of
duals. -/
theorem ribbonTrace_tiltingTwist (hR : RightRigidCategory (tilting q n).FullSubcategory)
    {X : (tilting q n).FullSubcategory} (f : X ⟶ X) :
    @TensorCat.ribbonTrace _ _ _ (tiltingBraided hc) hR (tiltingTwist hc) X f =
      tiltingTrace X f • 𝟙 (𝟙_ (tilting q n).FullSubcategory) := by
  let _ := tiltingBraided hc
  let b := Module.finBasis ℂ X.obj
  have hC := isComatrix_coeff X.obj b
  let X₀ := ofMatrix (coeff X.obj b) hC
  let M := ofMatrix (fun i j => HopfAlgebra.antipode ℂ (coeff X.obj b j i)) hC.transpose_antipode
  let u : X.obj ≅ X₀ := isoOfMatrix X.obj b
  have hX₀ : tilting q n X₀ := tilting_of_retract ⟨u.inv, u.hom, u.inv_hom_id⟩ X.property
  let pM : ExactPairing X₀ M :=
    exactPairingOfMatrix _ _ hC hC.transpose_antipode hC.sum_mul_antipode hC.sum_antipode_mul
  let e : (Xᘁ : (tilting q n).FullSubcategory).obj ≅ M := rightDualIso
    (underlyingExactPairing HasRightDual.exact) (exactPairingCongrLeft u)
  have hM : tilting q n M :=
    tilting_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ (Xᘁ : (tilting q n).FullSubcategory).property
  let X' : (tilting q n).FullSubcategory := ⟨X₀, hX₀⟩
  let M' : (tilting q n).FullSubcategory := ⟨M, hM⟩
  let pM' : ExactPairing X' M' := (tilting q n).exactPairingFullSubcategory _ _
  let v : X ≅ X' := (tilting q n).isoMk u
  let g : X' ⟶ X' := v.inv ≫ f ≫ v.hom
  have hg : tiltingTrace X' g = tiltingTrace X f := by
    change tiltingTrace X' (v.inv ≫ f ≫ v.hom) = _
    rw [tiltingTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← TensorCat.ribbonTrace_conj (tiltingTwist hc) v f,
    TensorCat.ribbonTrace_eq_rightTrace_of_exactPairing (tiltingTwist hc) X' M', ← hg]
  dsimp only [Pivotal.rightTrace]
  rw [Pivotal.twistedSwap_evaluation]
  refine ObjectProperty.hom_ext _ (FDComod.hom_ext (LinearMap.ext_ring ?_))
  change evLin ℂ _ ((OqSL.rForm hc).braidMap X₀ M ((act ((OqSL.rForm hc).kinkForm (pivot q n))
    X₀).rTensor M ((Hom.toLinearMap g.hom).rTensor M
      (LinearMap.toSpanSingleton ℂ _ (coevVec ℂ _) 1)))) =
      quantumTraceB X₀ g.hom • (1 : ℂ)
  rw [LinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul, mul_one,
    ← sum_evLin_braidMap_kink hc]
  simp only [X₀, M, coevVec, map_sum, LinearMap.rTensor_tmul, Pi.basisFun_apply]

end VerlindeSL
