/-
Diagrams whose circles leave one region have differential zero.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.StatementNotions.SignedPerturbation.MatchedGenerators

/-!
# Diagrams with one region

If the complement of all circles of a diagram is connected then a class of discs has a constant
domain and so an even index.  Hence no disc is counted.

## Main results

* `StatementNotions.isMaslovIndex_eq_of_const`: the index of a class with a constant domain.
* `StatementNotions.discCount_eq_zero_of_isPreconnected`: no disc is counted.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set

noncomputable section

namespace StatementNotions

/-- A class whose domain is the constant `n` has the index `2 n` times the number of basepoints. -/
theorem isMaslovIndex_eq_of_const (D : PointedDiagram) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ n : ℤ}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (h : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = n) : μ = 2 * n * D.k := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have h0 : EqOn f (fun q => (0 : D.Surface → ℤ) q + n)
      (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun q hq =>
    (h q hq).trans (zero_add n).symm
  have h2 : pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (0 : D.Surface → ℤ) = 0 :=
    funext fun p => by simp [pointMeasureAt]
  have h3 : ∀ R : Set D.Surface, regionValue 0 R = 0 := fun R => by simp [regionValue]
  have h4 : eulerMeasure (range ∘ D.lower) (range ∘ D.upper) 0 = 0 := by simp [eulerMeasure, h3]
  have h5 : ∀ x, pointMeasure (range ∘ D.lower) (range ∘ D.upper) 0 x = 0 := fun x => by
    simp [pointMeasure, h2]
  have h1 := D.maslovIndex_eq_measures x y hμ hf
  rw [eulerMeasure_congr h0, pointMeasure_congr h0, pointMeasure_congr h0,
    eulerMeasure_add_const (f := 0) D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper fun R _ s _ => (h3 R).symm,
    pointMeasure_add_const 0 n fun p => D.isCrossing_of_mem_points x,
    pointMeasure_add_const 0 n fun p => D.isCrossing_of_mem_points y,
    D.isOfType.eulerCharacteristic_eq_of_punctured, h4, h5, h5] at h1
  have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
  have key : (μ : ℚ) = ((2 * n * D.k : ℤ) : ℚ) := by
    push_cast at h1 ⊢
    linear_combination h1 + 2 * (n : ℚ) * hd
  exact_mod_cast key

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- **With one region no disc is counted.** -/
theorem discCount_eq_zero_of_isPreconnected (hd : 0 < D.genus + 1 - 1)
    (hc : IsPreconnected (offCurves (range ∘ D.lower) (range ∘ D.upper))) (o : D.Orientations)
    (J : D.StructurePath) (x y : D.Generator) {n : ℤ} : discCount D o J x y n = 0 := by
  classical
  unfold discCount AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => ?_
  let P := AnalyticBridge.pointed D hd
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := P.w_notMem 0
  have h1 : (1 : ℤ) = 2 * n * 1 := isMaslovIndex_eq_of_const P (x := x) (y := y) ((h.1 1).2 rfl) hf
    fun q hq => (hf.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range (P.isCurveFamily_lower.continuous k)).isClosed)
      (fun k => (isCompact_range (P.isCurveFamily_upper.continuous k)).isClosed) hz
      (hc.subset_connectedComponentIn hz subset_rfl hq)).trans ((h.2 _).1 ((hf _ hz _).2 rfl))
  omega

end StatementNotions

end
