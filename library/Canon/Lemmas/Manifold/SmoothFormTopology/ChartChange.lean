/-
Derivatives of a differential form in two charts.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Chart
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Derivatives of forms in two charts

On a manifold without boundary a form read in the chart at `x₁` is, on the overlap, the form read
in the chart at `x₀` composed with the change of coordinates and pulled back by its derivative.
So the derivatives of order at most `j` in one chart are bounded by those in the other, on
compact subsets of the overlap.

## Main results

* `Manifold.formInChart_change`: the change of chart.
* `Manifold.exists_bound_formInChart_change`: the bound.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open FloerAnalysis.PathSpace (change changeDomain)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

variable (V k) in
/-- The pullback of alternating maps by the derivative of a change of coordinates. -/
def changePullback (x₁ x₀ : X) (y : E) : (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin k]→L[ℝ] V) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ (change x₁ x₀) y)

variable (V k) in
/-- The pullback by a change of coordinates depends smoothly on the point. -/
theorem contDiffOn_changePullback [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (x₁ x₀ : X) :
    ContDiffOn ℝ ∞ (changePullback (E := E) V k x₁ x₀) (changeDomain E x₁ x₀) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (change (E := E) x₁ x₀)) (changeDomain E x₁ x₀) :=
    (FloerAnalysis.PathSpace.contDiffOn_change x₁ x₀).fderiv_of_isOpen
      (FloerAnalysis.PathSpace.isOpen_changeDomain x₁ x₀) (by simp)
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear :
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V →ₗ[ℝ]
          MultilinearMap ℝ (fun _ : Fin k => E) V)
      ContinuousMultilinearMap.toMultilinearMap_injective
  have : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] V) := FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := V)
      (ι := Fin k)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  exact contDiffOn_clm_apply.2 fun η =>
    contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((contDiffOn_const (c := η)).prodMk hd)

/-- **Change of chart.**  A form read in the chart at `x₁` is, on the overlap, the pullback of
the form read in the chart at `x₀`. -/
theorem formInChart_change (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V)
    {x₁ x₀ : X} {y : E} (hy : y ∈ changeDomain E x₁ x₀) :
    formInChartB 𝓘(ℝ, E) x₁ η y =
      changePullback V k x₁ x₀ y (formInChartB 𝓘(ℝ, E) x₀ η (change x₁ x₀ y)) := by
  set x : X := (extChartAt 𝓘(ℝ, E) x₁).symm y with hxdef
  have hx1 : x ∈ (extChartAt 𝓘(ℝ, E) x₁).source := (extChartAt 𝓘(ℝ, E) x₁).map_target hy.1
  have hx0 : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := hy.2
  have hback : (extChartAt 𝓘(ℝ, E) x₀).symm (change x₁ x₀ y) = x :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hy.2
  have hD : fderiv ℝ (change x₁ x₀) y = tangentCoordChange 𝓘(ℝ, E) x₁ x₀ x := by
    rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ, hxdef,
      (extChartAt 𝓘(ℝ, E) x₁).right_inv hy.1]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  show η x (fun i => tangentCoordChange 𝓘(ℝ, E) x₁ x x (v i)) =
    η ((extChartAt 𝓘(ℝ, E) x₀).symm (change x₁ x₀ y)) (fun i =>
      tangentCoordChange 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm (change x₁ x₀ y))
        ((extChartAt 𝓘(ℝ, E) x₀).symm (change x₁ x₀ y)) (fderiv ℝ (change x₁ x₀) y (v i)))
  rw [hback, hD]
  exact congrArg (η x) (funext fun i =>
    (tangentCoordChange_comp ⟨⟨hx1, hx0⟩, mem_extChartAt_source x⟩).symm)

/-- **Bound after a change of chart.**  On a compact piece of the overlap the derivative of order
`j` of a form in one chart is bounded by those of order at most `j` in the other. -/
theorem exists_bound_formInChart_change [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (x₁ x₀ : X) {L : Set E} (hL : IsCompact L) (hLs : L ⊆ changeDomain E x₁ x₀) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η η' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V,
      IsSmoothForm 𝓘(ℝ, E) η → IsSmoothForm 𝓘(ℝ, E) η' → ∀ p ∈ L, ∀ ε : ℝ,
        (∀ i ≤ j, dist
          (iteratedFDerivWithin ℝ i (formInChartB 𝓘(ℝ, E) x₀ η) (extChartAt 𝓘(ℝ, E) x₀).target
            (change x₁ x₀ p))
          (iteratedFDerivWithin ℝ i (formInChartB 𝓘(ℝ, E) x₀ η') (extChartAt 𝓘(ℝ, E) x₀).target
            (change x₁ x₀ p)) ≤ ε) →
        dist (iteratedFDerivWithin ℝ j (formInChartB 𝓘(ℝ, E) x₁ η)
            (extChartAt 𝓘(ℝ, E) x₁).target p)
          (iteratedFDerivWithin ℝ j (formInChartB 𝓘(ℝ, E) x₁ η')
            (extChartAt 𝓘(ℝ, E) x₁).target p) ≤ C * ε := by
  have hO := FloerAnalysis.PathSpace.isOpen_changeDomain (E := E) x₁ x₀
  have hu₀ : UniqueDiffOn ℝ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hu₁ : UniqueDiffOn ℝ (extChartAt 𝓘(ℝ, E) x₁).target :=
    (isOpen_extChartAt_target x₁).uniqueDiffOn
  obtain ⟨C, hC, hb⟩ := FloerAnalysis.PathSpace.exists_bound_iteratedFDerivWithin_clm_comp
    (G := E [⋀^Fin k]→L[ℝ] V) (G' := E [⋀^Fin k]→L[ℝ] V)
    (u := changeDomain E x₁ x₀) (t := (extChartAt 𝓘(ℝ, E) x₀).target) hO.uniqueDiffOn hu₀
    (FloerAnalysis.PathSpace.contDiffOn_change x₁ x₀) (contDiffOn_changePullback V k x₁ x₀)
    (fun y hy => (FloerAnalysis.PathSpace.change_mem hy).1) hL hLs j
  refine ⟨C, hC, fun η η' hη hη' p hp ε hε => ?_⟩
  have hp1 : p ∈ (extChartAt 𝓘(ℝ, E) x₁).target := (hLs hp).1
  have hj : ∀ i : ℕ, ((i : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun i => by exact_mod_cast le_top
  have hset : changeDomain E x₁ x₀ = (extChartAt 𝓘(ℝ, E) x₁).target ∩ changeDomain E x₁ x₀ :=
    (inter_eq_right.2 fun y hy => hy.1).symm
  have hsub : iteratedFDerivWithin ℝ j (fun y => changePullback V k x₁ x₀ y
      ((formInChartB 𝓘(ℝ, E) x₀ η - formInChartB 𝓘(ℝ, E) x₀ η') (change x₁ x₀ y)))
      (changeDomain E x₁ x₀) p =
      iteratedFDerivWithin ℝ j (formInChartB 𝓘(ℝ, E) x₁ η) (extChartAt 𝓘(ℝ, E) x₁).target p -
        iteratedFDerivWithin ℝ j (formInChartB 𝓘(ℝ, E) x₁ η') (extChartAt 𝓘(ℝ, E) x₁).target p := by
    refine (iteratedFDerivWithin_congr
      (f := formInChartB 𝓘(ℝ, E) x₁ η - formInChartB 𝓘(ℝ, E) x₁ η') (fun q hq => ?_) (hLs hp)
      j).trans ?_
    · simp only [Pi.sub_apply, map_sub]
      exact congrArg₂ (· - ·) (formInChart_change η hq).symm (formInChart_change η' hq).symm
    · rw [hset, iteratedFDerivWithin_inter_open hO (hLs hp)]
      exact iteratedFDerivWithin_sub_apply ((hη x₁ p hp1).of_le (hj j))
        ((hη' x₁ p hp1).of_le (hj j)) hu₁ hp1
  rw [dist_eq_norm, ← hsub]
  refine hb _ ((hη x₀).sub (hη' x₀)) p hp ε fun i hi => ?_
  have hp0 := (FloerAnalysis.PathSpace.change_mem (hLs hp)).1
  have hd := iteratedFDerivWithin_sub_apply ((hη x₀ _ hp0).of_le (hj i))
    ((hη' x₀ _ hp0).of_le (hj i)) hu₀ hp0
  refine le_of_eq_of_le ((congrArg norm hd).trans (dist_eq_norm _ _).symm) (hε i hi)

end Manifold
