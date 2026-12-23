/-
One-forms that are smooth on smooth vector fields.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.Disproofs.HitchinConnection.ChartForm

/-!
# One-forms given on vector fields

A one-form that is smooth on smooth vector fields is a smooth differential form, and its exterior
derivative is the two-form of `QuantumRep.SUn.HasCurvatureForm`.
-/

open Set Filter QuantumRep.SUn
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace K P] [IsManifold J ∞ P] [T2Space P]
  {θ : Π p : P, TangentSpace J p →L[ℝ] ℝ}

/-- A field of covectors as a differential form. -/
def covectorForm (θ : Π p : P, TangentSpace J p →L[ℝ] ℝ) (p : P) :
    TangentSpace J p [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace J p) ℝ (0 : Fin 1) (θ p)

variable (hθ : ∀ X : Π p : P, TangentSpace J p,
    ContMDiff J J.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle J P)) →
      ContMDiff J 𝓘(ℝ) ∞ fun p => θ p (X p))
include hθ

/-- A one-form that is smooth on smooth vector fields is a smooth form. -/
theorem isSmoothForm_covectorForm : Manifold.IsSmoothForm J (covectorForm θ) := fun x₀ => by
  let e : OpenPartialHomeomorph P F := (chartAt K x₀).transHomeomorph J.toHomeomorph
  have he : ContMDiffOn J 𝓘(ℝ, F) ∞ e e.source := contMDiffOn_extChartAt
  have ht : (extChartAt J x₀).target = e.target := by
    rw [extChartAt_target, J.range_eq_univ, inter_univ]
    rfl
  have hei : ContMDiffOn 𝓘(ℝ, F) J ∞ e.symm e.target := ht ▸ contMDiffOn_extChartAt_symm x₀
  have h1 := Disproofs.contDiffOn_pullForm hθ he hei
  refine ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ)
    (0 : Fin 1)).contDiff.comp_contDiffOn (ht ▸ h1)).congr fun z hz => ?_
  have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := J)
    (e.map_target (ht ▸ hz))
  have h3 : extChartAt J x₀ (e.symm z) = z := e.right_inv (ht ▸ hz)
  rw [h3, J.range_eq_univ, mfderivWithin_univ] at h2
  ext v
  exact (congrArg (fun T : F →L[ℝ] F => (θ (e.symm z) : F →L[ℝ] ℝ) (T (v 0))) h2).symm

/-- The exterior derivative of a connection form is the multiple `-2π` of its curvature form. -/
theorem extDeriv_covectorForm {C : Π p : P, TangentSpace J p → TangentSpace J p → ℝ}
    (hC : HasCurvatureForm J θ C) (p : P) (v : Fin 2 → TangentSpace J p) :
    Manifold.extDeriv J (covectorForm θ) p v = -(2 * Real.pi) * C p (v 0) (v 1) := by
  choose X hX hXp using fun i => exists_contMDiff_vectorField_eq J (v i)
  have h1 := Manifold.extDeriv_apply_vectorFields (isSmoothForm_covectorForm hθ) hX 0 1 p
  have h2 : v = ![X 0 p, X 1 p] := funext fun i => by fin_cases i <;> exact (hXp _).symm
  rw [← hXp 0, ← hXp 1, ← hC _ _ (hX 0) (hX 1) p, h2]
  exact h1

end StatementNotions

end
