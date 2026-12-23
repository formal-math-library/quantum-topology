import Canon.Lemmas.KashiwaraVergne.TauTuple
import Canon.Lemmas.WFoam.Eval.FoamExpansion
import Canon.Lemmas.WFoam.Eval.GeneratorValue
import Canon.Lemmas.WFoam.Eval.UnzipAt
import Canon.Lemmas.WFoam.Translate.Conjugate
import Canon.Lemmas.WFoam.Symbol.ArrowsToGraded
import Canon.WFoam.VertexAut

/-!
# Expansions from solutions of the Kashiwara–Vergne problem

A solution with its Duflo function gives a vertex and a cap series, its conjugate a second vertex
series, and these give an expansion of the orientable w-tangled foams with the vertex value, the
cap value and the tangential automorphism of Bar-Natan–Dancso II, Theorem 4.23.

## Main results

* `WFoamB.exists_isHomomorphicExpansionOn_of_isDufloFunction`.
* `WFoamB.exists_isHomomorphicExpansionO_of_evalNegHom_eq`.
* `WFoamB.exists_isHomomorphicExpansionO_of_isDufloFunction`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- A tangential automorphism is recovered by exchanging the two strands twice. -/
theorem tanExp_ins_swap_ins_swap (u : Fin 2 → Ass K (Fin 2)) :
    tanExp (ins ![some 1, some 0] (ins ![some 1, some 0] u)) = tanExp u := by
  refine LinearMap.ext fun f => ?_
  rw [tanExp_ins_swap, tanExp_ins_swap]
  simp only [Module.End.mul_apply, subst_swap_subst_swap]

/-- **From solutions to expansions.** -/
theorem exists_isHomomorphicExpansionOn_of_isDufloFunction
    {L : tder K 2} (hL : IsSolution L) {a : PowerSeries K} (ha : IsDufloFunction L a) :
    ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
        ∃ (V : Series K 2) (c : Ass K (Fin 1)), ArrowSpace.IsVertexValue K true Z V ∧
          IsVertexTangentialAut V L ∧
          ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
            (exp (wheelsOfTr (tr.mk c))) (ArrowSpace.capValue K true Z) ∧
          ∀ k, PowerSeries.coeff k a • FreeAlgebra.ι K (0 : Fin 1) ^ k =
            (2 : K) • component (FreeAlgebra.gradedPart K (Fin 1)) k c := by
  obtain ⟨D, b, hD, hV, hC⟩ := exists_isVertexSeries_of_isDufloFunction hL ha
  obtain ⟨V₁, hV₁, -, hC₁⟩ := exists_isCapSeries_conjugate hL ha
  obtain ⟨b', e⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
  rw [StrandWords.treeSeries_coe] at e
  have hp : IsConjugatePair (exp (wheelsOfTr b + upper D 0)) V₁ _ := ⟨hV, hV₁, hC, hC₁⟩
  have hF := hp.isValueFamily_standardFamily
  refine ⟨_, hp.isHomomorphicExpansionOn hF
    (fun ε _ hd hw hn => hp.value_unzipAt_of_wenFree ε hd hw (Or.inr hn))
    (exists_resolutionProjection_wTFo K),
    hp.isGroupLike_foamValue hF ?_
    (StrandWords.isGroupLike_exp_wheelSum _), ⟨b, D,
    hF.isVertexValue_foamValue standard_mem_standardFamily⟩, _, _,
    hF.isVertexValue_foamValue standard_mem_standardFamily, ⟨b', D, e, ?_⟩,
    hF.isPlacedOnStrands_capValue_foamValue standard_mem_standardFamily, fun k => ?_⟩
  · rw [e]
    exact (StrandWords.isGroupLike_exp_wheelSum b').mul (StrandWords.isGroupLike_exp_upper D 0)
  · rw [hD, tanExp_ins_swap_ins_swap]
  · rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
      (two_ne_zero' K)]

/-- **A solution with even Duflo function gives an expansion that commutes with all the
operations.** -/
theorem exists_isHomomorphicExpansionO_of_evalNegHom_eq
    {L : tder K 2} (hL : IsSolution L) {a : PowerSeries K} (ha : IsDufloFunction L a)
    (heven : PowerSeries.evalNegHom a = a) :
    ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionO K Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
        ∃ (V : Series K 2) (c : Ass K (Fin 1)), ArrowSpace.IsVertexValue K true Z V ∧
          IsVertexTangentialAut V L ∧
          ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
            (exp (wheelsOfTr (tr.mk c))) (ArrowSpace.capValue K true Z) ∧
          ∀ k, PowerSeries.coeff k a • FreeAlgebra.ι K (0 : Fin 1) ^ k =
            (2 : K) • component (FreeAlgebra.gradedPart K (Fin 1)) k c := by
  obtain ⟨D, b, hD, hV, hC⟩ := exists_isVertexSeries_of_isDufloFunction hL ha
  obtain ⟨b', e⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
  rw [StrandWords.treeSeries_coe] at e
  have hself : tailSignSeries K (fun _ => true)
      (exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1)))))) =
      exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1))))) := by
    rw [tailSignSeries_capExp, heven]
  have hp : IsConjugatePair (exp (wheelsOfTr b + upper D 0)) (exp (wheelsOfTr b + upper D 0))
      (exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1)))))) :=
    ⟨hV, hV, hC, hself.symm ▸ hC⟩
  have hF := hp.isValueFamily_standardFamily
  refine ⟨_, hp.isHomomorphicExpansionO hself hF
    (fun ε _ hd hw => hp.value_unzipAt_of_wenFree ε hd hw (Or.inl (hself.symm ▸ hC)))
    (exists_resolutionProjection_wTFo K),
    hp.isGroupLike_foamValue hF ?_
    (StrandWords.isGroupLike_exp_wheelSum _), ⟨b, D,
    hF.isVertexValue_foamValue standard_mem_standardFamily⟩, _, _,
    hF.isVertexValue_foamValue standard_mem_standardFamily, ⟨b', D, e, ?_⟩,
    hF.isPlacedOnStrands_capValue_foamValue standard_mem_standardFamily, fun k => ?_⟩
  · rw [e]
    exact (StrandWords.isGroupLike_exp_wheelSum b').mul (StrandWords.isGroupLike_exp_upper D 0)
  · rw [hD, tanExp_ins_swap_ins_swap]
  · rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
      (two_ne_zero' K)]

variable (K) in
/-- **An even solution gives a homomorphic expansion.** -/
theorem exists_isHomomorphicExpansionO_of_isDufloFunction :
    ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionO K Z ∧ ∀ α x, ArrowSpace.IsGroupLike K true (Z α x) := by
  obtain ⟨L, a, hL, ha, -, heven⟩ := exists_isSolution_even K
  obtain ⟨Z, hZ, hg, -⟩ := exists_isHomomorphicExpansionO_of_evalNegHom_eq hL ha heven
  exact ⟨Z, hZ, hg⟩

end WFoamB
