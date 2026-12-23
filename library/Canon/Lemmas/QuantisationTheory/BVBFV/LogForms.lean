/-
Forms on configurations with logarithmic corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates

/-!
# Forms on configurations with logarithmic corners

A form on configurations of points is the kernel of a term in which each point carries one field,
and the conditions on kernels of terms apply to it.

## Main definitions

* `QuantisationTheory.BVBFV.formTerm`: this term.
* `QuantisationTheory.BVBFV.IsLogForm`: the kernel is smooth at distinct points and extends to the
  corners up to logarithms.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A form on configurations of `m` points, as a term with one field at each point. -/
@[reducible] def formTerm
    (γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) :
    CornerTerm n N m where
  weight := 1
  points := m
  place := id
  surjective_place := Function.surjective_id
  degree := q
  kernel := γ

/-- The form `γ` is smooth at distinct points and extends to the compactified configurations up to
logarithms. -/
def IsLogForm (γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  (formTerm γ).IsSmooth ∧ (formTerm γ).HasLogarithmicCorners

/-- The kernel of a term with smooth form and logarithmic corners is such a form. -/
theorem isLogForm_kernel {k : ℕ} {t : CornerTerm n N k} (hs : t.IsSmooth)
    (hl : t.HasLogarithmicCorners) : IsLogForm t.kernel :=
  ⟨hs, hl⟩

end QuantisationTheory.BVBFV

end
