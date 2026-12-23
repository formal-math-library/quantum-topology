/-
One-forms in a chart: components, exterior derivative, and the metric dual vector.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.ChartSymbol
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Riemannian.LocalModels

/-!
# One-forms in a chart

The components of a one-form `a` in the chart at `x₀` are smooth, the exterior derivative has the
components `∂ₘ aₗ - ∂ₗ aₘ`, and the vector dual to `a` in the metric is the image of
`∑ aⱼ cⱼ` for the coframe `cⱼ` of the chart.

## Main results

* `Manifold.formInChartB_eq_chartPush`, `Manifold.extDeriv_chartPush_pair`.
* `Manifold.sharpVector`, `Manifold.sharpVector_eq_chartPush`.
-/

open Bundle Module Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The derivative of the inverse of a preferred chart is the change of coordinates of tangent
vectors. -/
theorem chartPush_chartAt (x₀ : M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target) :
    (chartPush (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      tangentCoordChange (𝓡 n) x₀ ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y)
        ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) (x₀ := x₀)
    (φ.map_target hy)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    show extChartAt (𝓡 n) x₀ (φ.symm y) = y from φ.right_inv hy] at h
  exact h

/-- A form in the chart on vectors is the form on the images of the vectors. -/
theorem formInChartB_eq_chartPush {q : ℕ} (x₀ : M)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    formInChartB (𝓡 n) x₀ η y v = η ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y)
      (fun t => chartPush (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y (v t)) := by
  have h := chartPush_chartAt x₀ hy
  refine Eq.trans ?_ (congrArg (η ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y))
    (funext fun t => (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      L (v t)) h).symm))
  rfl

/-- A component of a one-form in the chart at `x₀`. -/
def formComponent (x₀ : M) (a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  formInChartB (𝓡 n) x₀ a y ![EuclideanSpace.single j 1]

/-- The components of a smooth one-form are smooth on the image of the chart. -/
theorem contDiffOn_formComponent (x₀ : M)
    {a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 n) a)
    (j : Fin n) :
    ContDiffOn ℝ ∞ (formComponent x₀ a j) (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target := by
  have h := ha x₀
  rw [extChartAt_target] at h
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id_eq,
    range_id, inter_univ, id_eq] at h
  exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
    ![EuclideanSpace.single j (1 : ℝ)]).contDiff.comp_contDiffOn h)

/-- **The exterior derivative of a one-form in a chart.** -/
theorem extDeriv_chartPush_pair (x₀ : M)
    {a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 n) a)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target)
    (m l : Fin n) :
    extDeriv (𝓡 n) a ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y)
        ![chartPush (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y (EuclideanSpace.single m 1),
          chartPush (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y (EuclideanSpace.single l 1)] =
      fderiv ℝ (formComponent x₀ a l) y (EuclideanSpace.single m 1) -
        fderiv ℝ (formComponent x₀ a m) y (EuclideanSpace.single l 1) := by
  have hz : y ∈ (extChartAt (𝓡 n) x₀).target := by simpa [extChartAt_target] using hy
  have hd : DifferentiableAt ℝ (formInChartB (𝓡 n) x₀ a) y := by
    have h := ha.differentiableWithinAt_of_mem_target x₀ hz
    rwa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at h
  have happ : ∀ j (u : EuclideanSpace ℝ (Fin n)), fderiv ℝ (formComponent x₀ a j) y u =
      fderiv ℝ (formInChartB (𝓡 n) x₀ a) y u ![EuclideanSpace.single j 1] := fun j u => by
    have h := ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      ![EuclideanSpace.single j (1 : ℝ)]).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L u) h
  have h2 : extDeriv (𝓡 n) a ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y)
      ![chartPush (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y (EuclideanSpace.single m 1),
        chartPush (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y (EuclideanSpace.single l 1)] =
      formInChartB (𝓡 n) x₀ (extDeriv (𝓡 n) a) y
        ![EuclideanSpace.single m 1, EuclideanSpace.single l 1] := by
    rw [formInChartB_eq_chartPush x₀ _ hy]
    exact congrArg _ (funext fun t => by fin_cases t <;> rfl)
  rw [h2, formInChart_extDeriv ha x₀ hz, extDerivWithin_apply_pair, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, happ, happ]

variable (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The vector dual to a one-form in the metric. -/
def sharpVector (x : M) (a : TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ) : TangentSpace (𝓡 n) x :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  haveI : CompleteSpace (TangentSpace (𝓡 n) x) := FiniteDimensional.complete ℝ _
  (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 n) x)).symm
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 n) x) ℝ (0 : Fin 1)).symm a)

variable {g}

/-- The dual vector represents the form. -/
theorem inner_sharpVector (x : M) (a : TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ)
    (v : TangentSpace (𝓡 n) x) : g.inner x (sharpVector g x a) v = a ![v] := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : CompleteSpace (TangentSpace (𝓡 n) x) := FiniteDimensional.complete ℝ _
  refine (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v)).trans ?_
  exact congrArg a (funext fun t => by fin_cases t; rfl)

/-- **The dual vector in a chart.** -/
theorem sharpVector_eq_chartPush (x₀ : M)
    (a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target) :
    sharpVector g _ (a ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm y)) =
      chartPush (chartAt (EuclideanSpace ℝ (Fin n)) x₀) y
        (∑ j, formComponent x₀ a j y • chartCoframe g (chartAt (EuclideanSpace ℝ (Fin n)) x₀) j y) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with hφ'
  have hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x₀
  set p := φ.symm y
  set w := chartPush φ y (∑ j, formComponent x₀ a j y • chartCoframe g φ j y) with hw
  have hv : ∀ v, g.inner p w v = a p ![v] := fun v => by
    obtain ⟨b, rfl⟩ := exists_chartPush_eq hφ hy v
    simp only [hw, map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hb : a p ![chartPush φ y b] = formInChartB (𝓡 n) x₀ a y ![b] := by
      rw [formInChartB_eq_chartPush x₀ a hy]
      exact congrArg _ (funext fun t => by fin_cases t; rfl)
    rw [hb]
    calc ∑ j, formComponent x₀ a j y * g.inner p (chartPush φ y (chartCoframe g φ j y))
          (chartPush φ y b)
        = ∑ j, b j * formInChartB (𝓡 n) x₀ a y ![EuclideanSpace.single j 1] :=
          Finset.sum_congr rfl fun j _ => by
            rw [inner_chartPush_chartCoframe hφ hy, mul_comm]
            rfl
      _ = (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1)).symm
            (formInChartB (𝓡 n) x₀ a y) (∑ j, b j • EuclideanSpace.single j 1) := by
          simp only [map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ => congrArg (b j * ·)
            (congrArg (formInChartB (𝓡 n) x₀ a y) (funext fun t => by fin_cases t; rfl))
      _ = formInChartB (𝓡 n) x₀ a y ![b] := by
          rw [sum_apply_smul_single]
          exact congrArg _ (funext fun t => by fin_cases t; rfl)
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  exact ext_inner_right ℝ fun v => (inner_sharpVector p (a p) v).trans (hv v).symm

end Manifold
