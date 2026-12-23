/-
The Ricci tensor is the trace of the curvature of the Levi-Civita connection.
-/
import Canon.Lemmas.Manifold.LeviCivitaCurvature
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# The Ricci tensor as a trace

The Ricci tensor is defined by a sum in the preferred chart at a point.  Here it is the trace of the
curvature tensor of the Levi-Civita connection, which involves no chart.

## Main result

* `Riemannian.exists_curvature_and_ricciTensor_eq_trace`
-/

open Bundle Manifold
open scoped ContDiff

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **The Ricci tensor is the trace of the curvature of the Levi-Civita connection.** At every point
`x` exactly one trilinear map `R` on the tangent space has
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` at `x` for all smooth vector fields, and
`Ric(v, w)` is the trace of `u ↦ R(u, v) w`. -/
theorem exists_curvature_and_ricciTensor_eq_trace
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) :
    ∃ R : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ]
        TangentSpace (𝓡 n) x,
      (∀ R', (∀ X Y Z : (x : M) → TangentSpace (𝓡 n) x,
          ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)) →
          ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) →
          ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) →
          R' (X x) (Y x) (Z x) = leviCivita g (fun y => leviCivita g Z y (Y y)) x (X x) -
            leviCivita g (fun y => leviCivita g Z y (X y)) x (Y x) -
              leviCivita g Z x (VectorField.mlieBracket (𝓡 n) X Y x)) ↔ R' = R) ∧
      ∀ v w, ricciTensor g x v w =
        LinearMap.trace ℝ (TangentSpace (𝓡 n) x) ((R.flip v).flip w) := by
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  refine ⟨curvatureLM (leviCivita.isMetricOn_chartMetric g x) hy, fun R' => ⟨fun hR => ?_, ?_⟩,
    fun v w => ?_⟩
  · refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_apply_eq (I := 𝓡 n) x u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_apply_eq (I := 𝓡 n) x v
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_vectorField_apply_eq (I := 𝓡 n) x w
    exact (hR X Y Z hX hY hZ).trans (leviCivita.curvature_eq hX hY hZ x).symm
  · rintro rfl X Y Z hX hY hZ
    exact leviCivita.curvature_eq hX hY hZ x
  · have h := Filter.eventually_of_mem
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds hy)
      fun z hz => (leviCivita.chartMetric_eq g hz).symm
    refine Eq.trans ?_ (ricci_eq_trace (leviCivita.isMetricOn_chartMetric g x) hy v w)
    unfold ricciTensor ricci
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i)
      (LocalModels.curvature_congr h _ v w)

end Riemannian
