/-
Multiplication of sections over a slice with functions, for a family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SliceChange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldTerms

/-!
# Sections times functions

Sections over a slice are multiplied with a function.  If the function is zero where the metric
changes, then the product is a section for both metrics.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.functionTerm`: multiplication with a function.
* `FurtherProofs.MonopoleKnot.DataPath.cutTerm`: the product as a section for another metric.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.functionTerm_comp_functionTerm`
* `FurtherProofs.MonopoleKnot.DataPath.functionTerm_comp_fieldTerm`
-/

open Manifold UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- Multiplication with a function. -/
def functionTerm (ϕ : C(Y, ℝ)) (t : V) : (P.datum t).ZeroTerm :=
  (P.datum t).fieldTerm (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair)))

/-- Sections over the slice at `s`, times the function `ϕ`, as sections over the slice at `t`. -/
def cutTerm (ϕ : C(Y, ℝ)) (s t : V) : Completion (SmoothSection (P.datum s).pairs) →L[ℝ]
    Completion (SmoothSection (P.datum t).pairs) :=
  P.functionTerm ϕ t ∘L (P.sliceChange s t).toContinuousLinearMap

/-- Products of functions. -/
theorem functionTerm_comp_functionTerm (ϕ ψ : C(Y, ℝ)) (t : V) :
    P.functionTerm ϕ t ∘L P.functionTerm ψ t = P.functionTerm (ϕ * ψ) t :=
  (SliceDatum.fieldTerm_mul (D := P.datum t) _ _).symm.trans (congrArg (P.datum t).fieldTerm
    (ContinuousMap.ext fun y => ContinuousLinearMap.ext fun v => smul_smul (ϕ y) (ψ y) v))

/-- Fields of linear maps commute with functions. -/
theorem functionTerm_comp_fieldTerm (ϕ : C(Y, ℝ)) (K : C(Y, SpinorPair →L[ℝ] SpinorPair)) (t : V) :
    P.functionTerm ϕ t ∘L (P.datum t).fieldTerm K =
      (P.datum t).fieldTerm K ∘L P.functionTerm ϕ t := by
  have h : (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) * K = K * ϕ • 1 := ContinuousMap.ext
    fun y => ContinuousLinearMap.ext fun v => (map_smul (K y) (ϕ y) v).symm
  exact (SliceDatum.fieldTerm_mul (D := P.datum t) _ _).symm.trans
    ((congrArg (P.datum t).fieldTerm h).trans (SliceDatum.fieldTerm_mul (D := P.datum t) _ _))

end FurtherProofs.MonopoleKnot.DataPath
