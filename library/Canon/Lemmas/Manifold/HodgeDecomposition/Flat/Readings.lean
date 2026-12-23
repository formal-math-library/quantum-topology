/-
Readings of families of forms of all degrees against their coordinates.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Local
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner

/-!
# Readings of families of forms

A family of forms of all degrees has readings in the frame of a chart that are smooth in a
parameter and the point exactly when its components in the coordinates of the chart are.

## Main results

* `Manifold.contDiffOn_reading_of_forms`: readings from coordinates.
* `Manifold.contDiffOn_formInChartB_of_reading`: coordinates from readings.
* `Manifold.hasSmoothGerm_formSingle`: a form smooth in a chart near a point.
-/

open Module Set
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {u : P → ∀ x : M, FormsAt n x} {c : M} {O : Set (P × EuclideanSpace ℝ (Fin n))}
  (hO : ∀ z ∈ O, z.2 ∈ (extChartAt (𝓡 n) c).target)

include hO

/-- Smooth components in the coordinates give smooth readings. -/
theorem contDiffOn_reading_of_forms
    (h : ∀ q, ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) =>
      formInChartB (𝓡 n) c (fun x => u z.1 x q) z.2) O) :
    ContDiffOn ℝ ∞
      (fun z : P × EuclideanSpace ℝ (Fin n) => (formCharts g o).reading c (u z.1) z.2) O := by
  have hc : ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) => chartCoeff c (u z.1) z.2) O :=
    contDiffOn_euclidean.2 fun S => (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (FormCoeff.stdBasis n ∘ FormCoeff.enum S)).contDiff.comp_contDiffOn (h S.card)
  exact ((FormCoeff.contDiff_pull.comp_contDiffOn ((contDiffOn_positiveFrameInChart c).comp
    contDiff_snd.contDiffOn hO)).clm_apply hc).congr fun z hz => reading_formCharts c _ (hO z hz)

/-- Smooth readings give smooth components in the coordinates. -/
theorem contDiffOn_formInChartB_of_reading
    (h : ContDiffOn ℝ ∞
      (fun z : P × EuclideanSpace ℝ (Fin n) => (formCharts g o).reading c (u z.1) z.2) O) (q : ℕ) :
    ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) =>
      formInChartB (𝓡 n) c (fun x => u z.1 x q) z.2) O := by
  have hc : ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) => chartCoeff c (u z.1) z.2) O := by
    refine ((FormCoeff.contDiff_pull.comp_contDiffOn (f := fun z : P × EuclideanSpace ℝ (Fin n) =>
      (positiveFrameInChart g o c z.2).inverse) fun z hz => ?_).clm_apply h).congr
        fun z hz => chartCoeff_eq c _ (hO z hz)
    exact (isInvertible_positiveFrameInChart (hO z hz)).contDiffAt_map_inverse.comp_contDiffWithinAt z
      (((contDiffOn_positiveFrameInChart c).comp contDiff_snd.contDiffOn hO) z hz)
  let R : FormCoeff.Coeff n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => FormCoeff.forms (FormCoeff.ofCoeff v) q
        map_add' := fun v w => by simp [map_add]
        map_smul' := fun r w => by simp [map_smul] }
  exact (R.contDiff.comp_contDiffOn hc).congr fun z _ =>
    (congrFun (FormCoeff.forms_ofCoeff fun j =>
      formInChartB (𝓡 n) c (fun x => u z.1 x j) z.2) q).symm

omit hO

include g o in
/-- A form that is smooth in a chart near a point has there a smooth germ among the forms of all
degrees. -/
theorem hasSmoothGerm_formSingle [T2Space M] {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (hx : x ∈ (extChartAt (𝓡 n) c).source) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hxU : extChartAt (𝓡 n) c x ∈ U) (hUt : U ⊆ (extChartAt (𝓡 n) c).target)
    (h : ContDiffOn ℝ ∞ (formInChartB (𝓡 n) c η) U) : HasSmoothGerm (formSingle k η) x := by
  have hq : ∀ q, ContDiffOn ℝ ∞ (formInChartB (𝓡 n) c fun y => formSingle k η y q) U := fun q => by
    rcases eq_or_ne q k with rfl | hq
    · rw [formSingle_same]
      exact h
    · rw [formSingle_of_ne hq, formInChart_zero]
      exact contDiffOn_const
  have hr := contDiffOn_reading_of_forms g o (P := ℝ) (u := fun _ => formSingle k η) (c := c)
    (O := univ ×ˢ U) (fun z hz => hUt hz.2)
    fun q => (hq q).comp contDiff_snd.contDiffOn fun z hz => hz.2
  have hr' : ContDiffOn ℝ ∞ ((formCharts g o).reading c (formSingle k η)) U := by
    have h2 := hr.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
      (s := U) fun z hz => ⟨mem_univ _, hz⟩
    exact h2
  exact hasSmoothGerm_of_contDiffOn (g := g) (o := o) hx hU hxU hr'

end Manifold

end
