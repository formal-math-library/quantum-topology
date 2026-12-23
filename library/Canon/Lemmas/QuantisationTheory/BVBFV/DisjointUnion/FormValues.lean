/-
The values of kernels and of integrands as alternating forms.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange

/-!
# Kernels and integrands as forms

The kernel of two forms at mapped vectors is that of their pull-backs, and the integrand of a graph
is an alternating form of top degree at each configuration.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ}

/-- The kernel of two forms at the images of two points is that of their pull-backs. -/
theorem crossValue_map {p q N : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (A B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b (fun i => (A (w i).1, B (w i).2)) =
      crossValue (a.compContinuousLinearMap A) (b.compContinuousLinearMap B) w := by
  rw [crossValue, crossValue,
    show (fun i => (A (w i).1, B (w i).2)) = A.prodMap B ∘ w from rfl, ← wedgeValue_map_comp]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point} {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **An integrand is a form of top degree.** -/
theorem isTopForm_graphIntegrand : IsTopForm (graphIntegrand V G τ l P) := fun x y => by
  let c : ℂ := (((sortingSign (actionOrder V G τ l (HalfEdge.rank P)) *
      parameterSign (graphFactors V G τ l P x y)
        (k * (n + 1) + boundaryCount G l * n) : ℤˣ) : ℤ) : ℂ)
  refine ⟨c • (Complex.ofRealCLM.compContinuousAlternatingMap (wedgeForm
    (k * (n + 1) + boundaryCount G l * n)
      ((graphFactors V G τ l P x y).map Prod.fst))).toAlternatingMap, fun w => ?_⟩
  show _ = c * ((wedgeForm _ _ w : ℝ) : ℂ)
  rw [wedgeForm_apply]
  rfl

end QuantisationTheory.BVBFV.Union
