import Canon.Lemmas.KashiwaraVergne.TauTuple
import Canon.Lemmas.WFoam.Classify.FromSolution
import Canon.Lemmas.WFoam.Wen.FoamExpansion
import Canon.Lemmas.WFoam.Wen.MoveValue
import Canon.Lemmas.WFoam.Wen.SolutionEquiv
import Canon.Lemmas.WFoam.Wen.UnzipValue

/-!
# Expansions of w-tangled foams with wens from even solutions

A solution of the Kashiwara–Vergne problem with even Duflo function gives a vertex series and a
cap series that is its own conjugate, whose standard boxes give a homomorphic expansion of the
w-tangled foams with wens, with the empty value on the wen.

## Main results

* `WFoamB.exists_corresponds_of_evalNegHom_eq`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]

/-- **From even solutions to expansions of w-tangled foams.** -/
theorem exists_corresponds_of_evalNegHom_eq
    {L : tder K 2} (hL : IsSolution L) {a : PowerSeries K} (ha : IsDufloFunction L a)
    (heven : PowerSeries.evalNegHom a = a) :
    ∃ Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace K false α m,
      IsHomomorphicExpansion K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K false (Z α x)) ∧
        IsVSmall K false Z ∧ IsWenValue K Z 1 ∧ Corresponds K false Z (L, a) := by
  obtain ⟨D, b, hD, hV, hC⟩ := exists_isVertexSeries_of_isDufloFunction hL ha
  obtain ⟨b', e⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
  rw [StrandWords.treeSeries_coe] at e
  have hself : tailSignSeries K (fun _ => true)
      (exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1)))))) =
      exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1))))) := by
    rw [tailSignSeries_capExp, heven]
  have hrel := fun d d' hd => value_of_wRel (d := d) (d' := d') hV hC hself hd
  have h := isWenInvariant_standard (fun d d' hd => (hrel d d' hd).symm)
    fun ε d hd => value_unzipAt_wen K false hV hC hself hrel ε hd
  refine ⟨_, h.isHomomorphicExpansion (GradedCompletion.component_zero_exp _)
      (GradedCompletion.component_zero_exp _) hself,
    h.isGroupLike_wenFoamValue ?_ (GradedCompletion.component_zero_exp _)
      (StrandWords.isGroupLike_exp_wheelSum _) (GradedCompletion.component_zero_exp _),
    ⟨b, D, h.isVertexValue_wenFoamValue⟩, h.isWenValue_wenFoamValue,
    _, _, h.isVertexValue_wenFoamValue, ⟨b', D, e, ?_⟩,
    h.isPlacedOnStrands_capValue_wenFoamValue, fun k => ?_⟩
  · rw [e]
    exact (StrandWords.isGroupLike_exp_wheelSum b').mul (StrandWords.isGroupLike_exp_upper D 0)
  · rw [hD, tanExp_ins_swap_ins_swap]
  · rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
      (two_ne_zero' K)]

end WFoamB
