/-
Terms of regular functionals with one field at each point, renumbered by their fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.PairingMirror
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutationIntegral

/-!
# Renumbering the points of a form on configurations

A term with one field at each point is, after the points are renumbered by their fields, the
product of the renumbered form and the fields in their order.  Products of forms with logarithmic
corners are absolutely integrable over configurations.

## Main definitions

* `QuantisationTheory.BVBFV.pointPermute`: renumbering in tangent vectors.
* `QuantisationTheory.BVBFV.fieldFactors`: fields at the points of their numbers.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_cons_fieldFactors`
* `QuantisationTheory.BVBFV.isConfigurationIntegrable_wedgeValue`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k D : ℕ} {N : Type}

/-- Renumbering the points in tangent vectors. -/
def pointPermute (n : ℕ) (σ : Equiv.Perm (Fin k)) : PowerVector n k →L[ℝ] PowerVector n k :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (σ a)

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- Fields at the points of their numbers, as factors of a product. -/
def fieldFactors {q : Fin k → ℕ}
    (β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ) (y : Fin k → N) :
    List (HomForm (PowerVector n k)) :=
  List.ofFn fun a => ⟨q a, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ from
    β a (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The degree of a list of forms given by their degrees. -/
theorem degreeSum_ofFn {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ {k : ℕ} (f : Fin k → HomForm V), degreeSum (List.ofFn f) = ∑ a, (f a).1
  | 0, _ => by simp [degreeSum]
  | k + 1, f => by
    rw [List.ofFn_succ, degreeSum, degreeSum_ofFn, Fin.sum_univ_succ]

variable [IsManifold (𝓡 n) ∞ N]

omit [IsManifold (𝓡 n) ∞ N] in
/-- **A product with the form in front, renumbered by the fields.** -/
theorem wedgeValue_cons_fieldFactors (place : Fin k → Fin k) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ a, σ (place a) = a) {q : Fin k → ℕ}
    (β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ)
    (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (y : Fin k → N) {m : ℕ}
    (v : Fin m → PowerVector n k) :
    wedgeValue (⟨D, γ (y ∘ σ)⟩ :: List.ofFn fun a =>
        (⟨q a, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ from
          β a ((y ∘ σ) (place a))).compContinuousLinearMap
            (ContinuousLinearMap.proj (place a))⟩ : HomForm (PowerVector n k)))
        (pointPermute n σ ∘ v) =
      wedgeValue (⟨D, pointsPullback σ γ y⟩ :: fieldFactors β y) v := by
  rw [← wedgeValue_map_comp, List.map_cons, List.map_ofFn, fieldFactors]
  refine congrArg (fun l => wedgeValue (_ :: List.ofFn l) v) (funext fun a => ?_)
  refine congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun w => ?_)
  show β a (y (σ (place a))) (fun i => w i (σ (place a))) = β a (y a) fun i => w i a
  rw [hσ a]

variable [T2Space N] [CompactSpace N]

/-- **A product of forms with logarithmic corners is absolutely integrable over configurations.** -/
theorem isConfigurationIntegrable_wedgeValue (oN : Manifold.Orientation (𝓡 n) N)
    (L : List (Σ q, (Fin k → N) → PowerVector n k [⋀^Fin q]→L[ℝ] ℝ))
    (hL : ∀ a ∈ L, IsLogForm a.2) :
    IsConfigurationIntegrable (emptyOrientation n) oN
      (fun _ y (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        ((wedgeValue (L.map fun a => (⟨a.1, a.2 y⟩ : HomForm (PowerVector n k)))
          fun a => (w a).2 : ℝ) : ℂ)) := by
  have h := isConfigurationIntegrable_of_isLogForm oN
    (isLogForm_wedgeForm L hL (0 * (n + 1) + k * n))
  simpa only [wedgeForm_apply] using h

end QuantisationTheory.BVBFV

end
