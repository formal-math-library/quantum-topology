import Canon.Geometry.Manifold.ChernSimons.Action
import Mathlib.Topology.Instances.Matrix

open MeasureTheory
open scoped Manifold ContDiff Real

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ChernSimons.EuclideanModels

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The standard orientation of `ℝ³`: every (identity) chart is positive. -/
def stdOrientation : HQFT.ManifoldOrientation (𝓡 3) 𝔼 where
  sign _ := 1
  eventually_coherent x := Filter.Eventually.of_forall fun y ↦ by
    have hT : tangentCoordChange (𝓡 3) x y y = ContinuousLinearMap.id ℝ 𝔼 := by
      rw [tangentCoordChange_def, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
      simp
    rw [hT]
    simp

/-- The standard basis of `ℝ³`. -/
abbrev stdBasis : Module.Basis (Fin 3) ℝ 𝔼 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The standard volume form `dx₀ ∧ dx₁ ∧ dx₂ = det` on `ℝ³`. -/
def detForm : 𝔼 [⋀^Fin 3]→L[ℝ] ℝ where
  toMultilinearMap := stdBasis.det.toMultilinearMap
  cont := by
    change Continuous fun v ↦ stdBasis.det v
    simp only [Module.Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp only [Module.Basis.toMatrix_apply]
    exact ((stdBasis.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
  map_eq_zero_of_eq' := stdBasis.det.map_eq_zero_of_eq

/-- `detForm` on the tangent space at `x`. -/
def tangentDet (x : 𝔼) : TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ := detForm

/-- The oriented volume of `ℝ³` with its standard orientation: Lebesgue measure and the volume form
`ν = dx₀ ∧ dx₁ ∧ dx₂`, so `μ = |ν|`. -/
def stdVolume : OrientedVolume 𝔼 stdOrientation where
  μ := volume
  ν := tangentDet
  pos x := by
    have hd : (detForm fun i ↦ EuclideanSpace.single i 1) = 1 := by
      have h : (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : 𝔼)) = ⇑stdBasis := by
        funext i; simp
      change stdBasis.det (fun i ↦ EuclideanSpace.single i 1) = 1
      rw [h, Module.Basis.det_self]
    change 0 < _ * detForm fun i ↦ EuclideanSpace.single i 1
    rw [hd]
    simp [stdOrientation]
  map_chart x := by
    have hd : (detForm fun i ↦ EuclideanSpace.single i 1) = 1 := by
      have h : (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : 𝔼)) = ⇑stdBasis := by
        funext i; simp
      change stdBasis.det (fun i ↦ EuclideanSpace.single i 1) = 1
      rw [h, Module.Basis.det_self]
    have h (y : 𝔼) : (tangentDet y fun i ↦ tangentCoordChange (𝓡 3) x y y
        (EuclideanSpace.single i 1)) = 1 := by
      have hT : tangentCoordChange (𝓡 3) x y y = ContinuousLinearMap.id ℝ 𝔼 := by
        rw [tangentCoordChange_def, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
        simp
      simp only [hT, ContinuousLinearMap.id_apply]
      exact hd
    simp only [h, abs_one, ENNReal.ofReal_one]
    rw [chartAt_self_eq, extChartAt_model_space_eq_id]
    simp
  continuousOn_chart x := by
    have hd : (detForm fun i ↦ EuclideanSpace.single i 1) = 1 := by
      have h : (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : 𝔼)) = ⇑stdBasis := by
        funext i; simp
      change stdBasis.det (fun i ↦ EuclideanSpace.single i 1) = 1
      rw [h, Module.Basis.det_self]
    have h (y : 𝔼) : (tangentDet y fun i ↦ tangentCoordChange (𝓡 3) x y y
        (EuclideanSpace.single i 1)) = 1 := by
      have hT : tangentCoordChange (𝓡 3) x y y = ContinuousLinearMap.id ℝ 𝔼 := by
        rw [tangentCoordChange_def, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
        simp
      simp only [hT, ContinuousLinearMap.id_apply]
      exact hd
    exact (continuousOn_const (c := (1 : ℝ))).congr fun y _ ↦ h _

/-- The `𝔲(1)` trace `(x, y) ↦ −xy` on the abelian Lie algebra `ℝ`, with basis `{1}`. -/
def u1Trace : GaugeTrace ℝ Unit where
  form := -LinearMap.mul ℝ ℝ
  basis := Module.Basis.singleton Unit ℝ
  exists_realisation := by
    let ρ : ℝ →ₗ⁅ℝ⁆ Matrix (Fin 1) (Fin 1) ℂ :=
      { toFun := fun x ↦ (Complex.I * x) • 1
        map_add' := fun x y ↦ by rw [Complex.ofReal_add, mul_add, add_smul]
        map_smul' := fun r x ↦ by ext; simp [Complex.real_smul]; ring
        map_lie' := fun {x y} ↦ by ext; simp [Ring.lie_def]; ring }
    refine ⟨1, ρ, linearIndependent_unique_iff.2 ?_, fun x y ↦ ?_⟩
    · intro h
      have := congrFun (congrFun h 0) 0
      simp [ρ] at this
    · simp [ρ, Matrix.trace_fin_one]
      linear_combination (-(x : ℂ) * y) * Complex.I_mul_I
  isOrthonormal := ⟨fun _ ↦ Or.inr (by simp), fun a b h ↦ absurd (Subsingleton.elim a b) h⟩

/-- The zero `𝔲(1)` gauge field on `ℝ³`: both coefficient forms vanish. -/
def zeroField : GaugeField Unit 𝔼 := ⟨fun _ ↦ 0, fun _ ↦ 0⟩

end ChernSimons.EuclideanModels
