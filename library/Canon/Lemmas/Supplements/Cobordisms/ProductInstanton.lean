/-
The product connection is an instanton on each cylinder without singular points.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.Supplements.Cobordisms.ProductConnection

/-!
# The product instanton

On a cobordism without singular points and without perturbation, on which everything is marked and
nothing is dual to `w₂`, the product connection is an instanton between the product connections of
the two ends.

## Main results

* `Supplements.isInstanton_productConnection`: the product instanton.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) ∅} {A₀ : BifoldAtlas 3 I M ∅}
  {A₁ : BifoldAtlas 3 I M ∅}
  {g : BifoldMetric A} {g₀ : BifoldMetric A₀} {g₁ : BifoldMetric A₁} {T : Set ℝ}

section End

variable (e : ProductEnd g g₀ T)

/-- On each end the product connection tends to the product connection. -/
theorem isAsymptotic_productConnection (T' : Set ℝ) :
    e.IsAsymptotic (productConnection A) (productConnection A₀) T' := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨e.index i, Prod.ext rfl (e.domain_index i)⟩
  · have h : (fun t => e.oneFormPath (productConnection A).form t -
        ((0 : FrameZeroForm A₀), (productConnection A₀).form)) = fun _ => 0 :=
      funext fun _ => sub_self _
    rw [h]
    exact ⟨1, one_pos, fun _ _ _ _ _ => ⟨0, fun _ _ _ _ => by simp⟩⟩

/-- Without perturbation the product connection solves the equation on each end. -/
theorem solvesEquation_productConnection {η : EndPerturbation A₀ univ ∅} (hη : η.auxiliary = [])
    (dist : ℝ → ℝ) : e.SolvesEquation ([] : Perturbation A₀ univ ∅) η dist (productConnection A)
      (productConnection A₀) := by
  intro i t _ x _ μ
  have h : curvature (e.slice (productConnection A).form t) = 0 := curvature_productConnection A₀
  simp [curvature_productConnection, h, starTwo, EndPerturbation.term, hη, gradient_nil_eq,
    smul_zero_end]

end End

/-- **The product instanton** on a cylinder without singular points and without perturbation. -/
theorem isInstanton_productConnection
    (X : CylinderCobordism g₀ ([] : Perturbation A₀ univ ∅) g₁ ([] : Perturbation A₁ univ ∅)
      (∅ : Set (ℝ × M)) univ ∅)
    (h₀ : X.leftPerturbation.auxiliary = []) (h₁ : X.rightPerturbation.auxiliary = []) :
    X.IsInstanton (productConnection X.atlas, productConnection A₀, productConnection A₁) :=
  ⟨productConnection_mem_criticalForms g₀, productConnection_mem_criticalForms g₁,
    isAsymptotic_productConnection _ _, isAsymptotic_productConnection _ _,
    fun _ _ _ _ _ _ => by
      simp [selfDualPart, starFour, curvature_productConnection, smul_zero_end],
    solvesEquation_productConnection _ h₀ _, solvesEquation_productConnection _ h₁ _⟩

end Supplements

end
