import Canon.Models.QuantumSl2H.Topological
import Canon.Models.QuantumSl2H.Killing
import Canon.Models.QuantumSl2H.HopfAntipodeSep
import Canon.Models.QuantumSl2H.HopfCoassoc
import Canon.Models.QuantumSl2H.RMatrixAll
import Canon.Models.QuantumSl2H.RMatrixTwo
import Canon.Models.QuantumSl2H.RibbonScalar
import Canon.Models.QuantumSl2H.RibbonABSl2
import Canon.Models.QuantumSl2H.FirstOrder


noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

def hopf : TopologicalHopfAlgebra ℚ UU where
  topologicallyFree := topologicallyFree
  topologicalRank_le := topologicalRank_le
  isAdicComplete := isAdicComplete
  comul := comul
  counit := counit
  antipode := antipode
  coassoc := coassoc
  comul_one := comul_one
  comul_mul := comul_mul
  counit_left := counit_left
  counit_right := counit_right
  antipode_left := antipode_left
  antipode_right := antipode_right
  antipode_bijective := antipode_bijective



def djComul : DJComul where
  Fq := Fq
  Fq_sub_mem := Fq_sub_mem
  H_mul_Fq := H_mul_Fq
  E_mul_Fq := E_mul_Fq
  comul := comul
  comul_H := comul_H
  comul_E := comul_E
  comul_Fq := comul_Fq
  comul_one := comul_one
  comul_mul := comul_mul

def djHopf : DJHopf where
  comul := comul
  counit := counit
  antipode := antipode
  comul_H := comul_H
  comul_E := comul_E
  comul_Fq := comul_Fq
  counit_gen := counit_gen
  antipode_gen := antipode_gen
  coassoc := coassoc
  comul_one := comul_one
  comul_mul := comul_mul
  counit_left := counit_left
  counit_right := counit_right
  antipode_left := antipode_left
  antipode_right := antipode_right
  antipode_bijective := antipode_bijective

theorem isUniversalRMatrix : hopf.IsQuasitriangularElement rMat where
  isUnit := (isUniversalRMatrix_isUnit_comul_op djComul).1
  comul_op := (isUniversalRMatrix_isUnit_comul_op djComul).2
  comul_left := rMat_comul_left djHopf
  comul_right := rMat_comul_right djHopf


def ribbon : UU := hopf.ribbonElement rMat balancedUnit

theorem rr_eq : rr = completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap rMat) rMat := rfl

theorem antipodeHyp : RibbonAlg.AntipodeHyp hopf := ⟨antipode_gen, antipode_mul⟩

theorem comulGen : RibbonAB.ComulGen hopf := ⟨comul_H, comul_E, comul_Fq⟩

theorem ribbon_eq_expCas : ribbon = expCas := RibbonAlg.ribbonElement_eq_expCas antipodeHyp

theorem drinfeldElement_eq : hopf.drinfeldElement rMat = Kinv * expCas :=
  RibbonAlg.drinfeldElement_eq antipodeHyp

theorem K_mul_Kinv : K * Kinv = 1 := by rw [expH_mul_expH]; norm_num [expH_zero]

theorem Kinv_mul_K : Kinv * K = 1 := by rw [expH_mul_expH]; norm_num [expH_zero]

theorem ribbon_eq_K_mul : ribbon = K * hopf.drinfeldElement rMat := by
  rw [drinfeldElement_eq, ← mul_assoc, K_mul_Kinv, one_mul, ribbon_eq_expCas]

theorem hopf_mul_of (a b : UU) : hopf.mul (ιc _ (a ⊗ₜ b)) = a * b := by
  simp only [TopologicalHopfAlgebra.mul, TopologicalHopfAlgebra.ofCompletion,
    LinearMap.comp_apply, LinearEquiv.coe_coe, RibbonAB.map_of', LinearMap.mul'_apply]
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 _

theorem ribbonElement_eq (x : UU ⊗̂[ℚ] UU) :
    hopf.ribbonElement x balancedUnit = antipode (hopf.drinfeldElement x) * Kinv := by
  let F : UU ⊗̂[ℚ] UU →ₗ[ℚ⟦X⟧] UU :=
    hopf.mul ∘ₗ tensorMap (ιc UU ∘ₗ LinearMap.mulRight ℚ⟦X⟧ Kinv ∘ₗ antipode) (ιc UU)
  let G : UU ⊗̂[ℚ] UU →ₗ[ℚ⟦X⟧] UU :=
    LinearMap.mulRight ℚ⟦X⟧ Kinv ∘ₗ antipode ∘ₗ hopf.mul ∘ₗ
      tensorMap (ιc UU ∘ₗ antipode) (ιc UU) ∘ₗ map (TensorProduct.comm _ UU UU).toLinearMap
  have hFG : F = G := Completed.linearMap_ext_of (B := U) fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [F, G, LinearMap.comp_apply, RibbonAB.tensorMap_of', RibbonAB.map_of',
        LinearEquiv.coe_coe, TensorProduct.comm_tmul, Completed.tensor_of_tmul_of, hopf_mul_of,
        LinearMap.mulRight_apply, antipode_mul, antipode_antipode]
      simp only [mul_assoc, K_mul_Kinv, mul_one]
  exact LinearMap.congr_fun hFG x

theorem ribbon_isUnit : IsUnit ribbon := by
  rw [ribbon_eq_expCas]
  exact isUnit_expCas

theorem ribbon_commute (x : UU) : Commute ribbon x := by
  rw [ribbon_eq_expCas]
  exact commute_expCas x

theorem comul_ribbon :
    completedMul _ (hopf.comul ribbon) rr = AdicCompletion.of 𝔥 _ (ribbon ⊗ₜ[ℚ⟦X⟧] ribbon) := by
  rw [ribbon_eq_K_mul]
  set u := hopf.drinfeldElement rMat
  have hA : completedMul _ (comul u) rr = ιc _ (u ⊗ₜ u) :=
    RibbonAB.comul_drinfeldElement_mul_sl2 comulGen antipodeHyp isUniversalRMatrix
  show completedMul _ (comul (K * u)) rr = _
  rw [show comul (K * u) = completedMul _ (comul K) (comul u) from comul_mul K u,
    RibbonAB.mulC_assoc, hA, HopfCoassoc.comul_K, Completed.completedMul_of,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem antipode_ribbon : hopf.antipode ribbon = ribbon := by
  show antipode ribbon = ribbon
  calc antipode ribbon = antipode (K * hopf.drinfeldElement rMat) := by rw [← ribbon_eq_K_mul]
    _ = ribbon := by rw [antipode_mul, antipode_K]; exact (ribbonElement_eq rMat).symm


theorem comul_classical (x : L) : AdicCompletion.eval 𝔥 _ 1 (hopf.comul (C (ι ℚ x))) =
    AdicCompletion.eval 𝔥 _ 1 (AdicCompletion.of 𝔥 _
      (C (ι ℚ x) ⊗ₜ[ℚ⟦X⟧] (1 : UU) + (1 : UU) ⊗ₜ C (ι ℚ x))) :=
  comul_classical_of comul comul_H comul_E comul_Fq x

theorem rMatrix_classical : AdicCompletion.eval 𝔥 _ 2 rr =
    AdicCompletion.eval 𝔥 _ 2 (AdicCompletion.of 𝔥 _ ((1 : UU) ⊗ₜ[ℚ⟦X⟧] (1 : UU) +
      (X : ℚ⟦X⟧) • ∑ i, C (ι ℚ (casimirLeft i)) ⊗ₜ[ℚ⟦X⟧] C (ι ℚ (casimirRight i)))) :=
  rMatrix_classical_of

theorem antipode_expCas : antipode expCas = expCas := by
  have h := antipode_ribbon
  rw [ribbon_eq_expCas] at h
  exact h

theorem rMat_eq_ribbonAlg : RibbonAlg.rMat = rMat := rfl

theorem ribbon_ne_one : ribbon ≠ 1 := RibbonAlg.ribbonElement_ne_one antipodeHyp

theorem ribbon_mul_ribbon : ribbon * ribbon =
    hopf.drinfeldElement rMat * hopf.antipode (hopf.drinfeldElement rMat) := by
  show ribbon * ribbon = hopf.drinfeldElement rMat * antipode (hopf.drinfeldElement rMat)
  have hc : expCas * K = K * expCas := (commute_expCas K).eq
  rw [drinfeldElement_eq, ribbon_eq_expCas, antipode_mul, antipode_expCas, antipode_Kinv, hc,
    ← mul_assoc, mul_assoc Kinv, hc, ← mul_assoc, Kinv_mul_K, one_mul]

end UhSl2
