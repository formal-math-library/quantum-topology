/-
Knottedness in NP from hierarchies with purges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Records
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.HasLayerRecord
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RecordCases
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.StepGood
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.StepTableExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.StepRest
import Canon.NormalSurfaces.Knottedness.Proofs.StepAssembly

/-!
# The assembly with bounded stages

With the measure of a step in units polynomial in the potential of the start, bounded stages are
the stages of a hierarchy.  End balls and layers have their records, purge data for the groups of a
step exist and what such a purge leaves is useful, so the hierarchy reaches its end test.

## Main results

* `Knottedness.inNP_knotDiagram`.
-/

namespace NormalSurfaces.Knottedness

open Complexity Diagram PatternedComplex PatternedComplex.Pattern
open Polynomial (eval)

attribute [local instance] Complexity.instPCodeMachineLetter

open scoped Classical in
/-- **Knottedness is in NP**, by hierarchies in which each step is followed by a purge of the
parallel pieces. -/
theorem inNP_knotDiagram :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} := by
  let m : Polynomial ℕ := 28800 * Polynomial.X ^ 3 * rankUnit
  have hstart : ∀ b (C : PatternedComplex), C.IsSmallStage → (∀ d, C.IsCore d) →
      C.stagePotential ≤ b → hierarchyMeasure b C ≤ m.eval b := fun b C hS hcore hb => by
    refine (stepMeasure_le hS.weight_le hcore _).trans ?_
    simp only [m, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    gcongr
  refine inNP_knotDiagram_of_isStep (fun b C => C.IsBoundedStage (hierarchyMeasure b) m b)
    hierarchyMeasure stepBound _ m (fun b C h => h.size_le_eval)
    (fun b C hG hS hcore hb => hS.isBoundedStage hG hcore hb (hstart b C hS hcore hb))
    hstart fun b C h => or_iff_not_imp_left.2 fun hfail => ?_
  exact h.exists_short_step
    (fun P Q s hP hd hQ => hd.exists_stepGroups h.good hP
      (fun b K hK => hK.exists_endRecord h.good hP.isLeast hP.coorientation hP.not_isNull)
      (hP.exists_layerRecord_hasUsefulReceivers h.good hd hQ))
    (fun P Q s hP hd hQ es hes => hes.exists_table hQ.edge_once h.good hP.isLeast)
    (fun P Q s hP hd hQ es rs hes hl _ D W hW L hL hD hWspec hLspec _ =>
      hes.isUseful_restrict h.good hP hQ hl hD rfl hW hWspec hL hLspec)
    fun hp => hfail (C.endTest_table.2 hp)

end NormalSurfaces.Knottedness
