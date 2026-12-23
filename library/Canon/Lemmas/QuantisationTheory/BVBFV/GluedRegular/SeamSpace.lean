/-
The seam next to the boundary of a glued manifold.
-/
import Canon.Lemmas.Manifold.SumForm
import Canon.Lemmas.QuantisationTheory.BVBFV.LogFormAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Pullback

/-!
# Configurations on two manifolds next to each other

The contraction of two states along a seam integrates over points of the seam and of the boundary
of the glued manifold.  So it takes place on configurations in their disjoint union whose first
points lie in the seam and whose last points lie in the boundary.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.joinForm`: a form given on each of two manifolds.
* `QuantisationTheory.BVBFV.GluedRegular.formIntegral`: a form against forms on configurations.
* `QuantisationTheory.BVBFV.GluedRegular.clopenPullback`: a pull-back, on a clopen set of points.
* `QuantisationTheory.BVBFV.GluedRegular.IsHeadTail`: where the first and the last points lie.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.isSmoothForm_joinForm`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm wedgeValue PowerVector configurationIntegral)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k m D q : ℕ}
  {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]

/-- A form given on each of two manifolds, as a form on their disjoint union. -/
def joinForm (α : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ)
    (β : (x : B) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    (x : A ⊕ B) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ
  | Sum.inl x => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from α x)
  | Sum.inr x => (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from β x)

/-- The first points lie in the first manifold, the others in given sets of the second. -/
def IsHeadTail (U : Fin m → Set B) (y : Fin (k + m) → A ⊕ B) : Prop :=
  (∀ r : Fin k, (y (Fin.castAdd m r)).isLeft = true) ∧
    ∀ a : Fin m, y (Fin.natAdd k a) ∈ Sum.inr '' U a

variable [IsManifold (𝓡 n) ∞ A] [IsManifold (𝓡 n) ∞ B]

open Classical in
/-- The pull-back along `f` of a form on configurations, on the configurations in `U`, and zero
elsewhere. -/
def clopenPullback (f : A → B) (U : Set A)
    (γ : (Fin k → B) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (y : Fin k → A) :
    PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
  if ∀ a, y a ∈ U then (γ (f ∘ y)).compContinuousLinearMap (powerDeriv f y) else 0

/-- The form given on each of two manifolds is smooth. -/
theorem isSmoothForm_joinForm {α : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    {β : (x : B) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 n) α) (hβ : Manifold.IsSmoothForm (𝓡 n) β) :
    Manifold.IsSmoothForm (𝓡 n) (joinForm α β) := by
  obtain ⟨θ, hθ, hl, hr⟩ := Manifold.exists_sum_form hα hβ
  convert hθ
  funext x
  rcases x with x | x <;> refine ContinuousAlternatingMap.ext fun v => ?_
  · rw [← Manifold.pullback_inl_apply θ x v, hl]
    rfl
  · rw [← Manifold.pullback_inr_apply θ x v, hr]
    rfl

/-- The integral over configurations of a form times given forms. -/
def formIntegral {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin D]→L[ℝ] ℝ)
    (L : (Fin m → N) → List (HomForm (PowerVector n m))) : ℂ :=
  configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
    (wedgeValue (⟨D, γ y⟩ :: L y) (fun r => (w r).2) : ℂ)

end QuantisationTheory.BVBFV.GluedRegular

end
