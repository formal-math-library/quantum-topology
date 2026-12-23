/-
The class of a coordinate torus at a constant connection, for a flat metric that is not diagonal.
-/
import Canon.InstantonFloer.Admissible.UniversalClass
import Canon.Lemmas.InstantonFloer.Admissible.TorusLayers
import Canon.Lemmas.Supplements.InstantonFloer.SkewMetric

/-!
# A skew metric on the flat torus

On the flat torus we take the constant metric in which the first two coordinate vectors have the
square length two and the inner product one.  At the constant irreducible connection the curvature
of the universal connection on two constant horizontal vectors, one along the first coordinate and
one along the second, comes from the mixed entries of the inverse metric alone.

## Main results

* `Supplements.SkewTorus.isSurfaceClassValue_skew`: the value of the class of the torus `x₂ = 0`
  on two such vectors.
* `Supplements.SkewTorus.volumeCoefficient_wideMetric`: twice the lengths give eight times the
  volume form.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible InstantonFloer.Admissible.TorusModel

noncomputable section

namespace Supplements.SkewTorus

/-- The curvature of the universal connection on two constant forms along the first and the second
coordinate. -/
theorem isVerticalCurvature_skewMetric :
    IsVerticalCurvature skewMetric bundle connection (constForm ![![2, -1, 0], 0, 0])
      (constForm ![0, ![-1, 2, 0], 0]) (constZero (so3 0 0 (3 / 2))) := by
  refine ⟨isZeroForm_constZero (star_so3 _ _ _), fun i x hx => ?_⟩
  rw [covAdjoint_skewMetric (v := ![![0, -(3 / 2), 0], ![3 / 2, 0, 0], 0]) (fun y hy μ => ?_) hx]
  · show _ = (-2 : ℝ) • ∑ μ, ∑ ν, skewGram⁻¹ μ ν • _
    simp only [constForm_apply _ hx, bracket_so3, inv_skewGram, Fin.sum_univ_three, smul_so3,
      add_so3]
    congr 1 <;> simp
    norm_num
  · rw [covDeriv_constZero _ _ hy, connection_apply hy]
    fin_cases μ <;> simp [components, bracket_so3]

/-- A coclosed form that is constant on the charts is its own horizontal part. -/
theorem isHorizontalPart_skewMetric {v : Fin 3 → Fin 3 → ℝ} (h₀ : v 0 2 = 0) (h₁ : v 1 2 = 0)
    (h : 2 * v 1 0 + v 1 1 = v 0 0 + 2 * v 0 1) :
    IsHorizontalPart skewMetric bundle connection (constForm v) (constForm v) :=
  ⟨isOneForm_constForm v, exists_horizontal_skewMetric h₀ h₁ h⟩

/-- **The class of the torus `x₂ = 0` for the skew metric**, on a vector along the first coordinate
and one along the second. -/
theorem isSurfaceClassValue_skew :
    IsSurfaceClassValue skewMetric bundle standard (layers 2 1 one_ne_zero) connection
      ![constForm ![![2, -1, 0], 0, 0], constForm ![0, ![-1, 2, 0], 0]]
      (-(11 / (16 * Real.pi ^ 2))) := by
  rw [IsSurfaceClassValue, dualForm_layers]
  obtain ⟨Ω, hΩ⟩ := exists_apply_chart (-(11 / (16 * Real.pi ^ 2)))
  have hI : bundle.IsIrreducible connection :=
    ⟨isConnection_connection, fun _ => eq_zero_of_parallel⟩
  refine ⟨isClosed_coordForm 2 _, hI,
    Fin.forall_fin_two.2 ⟨isOneForm_constForm _, isOneForm_constForm _⟩,
    ![constForm ![![2, -1, 0], 0, 0], constForm ![0, ![-1, 2, 0], 0]], _, Ω,
    Fin.forall_fin_two.2 ⟨isHorizontalPart_skewMetric ?_ ?_ ?_, isHorizontalPart_skewMetric ?_ ?_ ?_⟩,
    isVerticalCurvature_skewMetric, fun i x hx => (hΩ i x hx).trans ?_,
    (integral_of_apply_chart hΩ).symm⟩
  iterate 6 simp
  have hk (k : Fin 3) : chartComponent (coordForm 2 (1 : ℤ)) i x k = if k = 2 then 1 else 0 := by
    rw [chartComponent, coordForm_apply]
    simp
  simp only [hk, Fin.sum_univ_three, slantTwoForm, constZero_apply _ hx, curvature_connection hx]
  simp [components, bracket_so3, innerEnd_so3, constForm_apply _ hx]
  ring

/-- Twice the lengths give eight times the volume form. -/
theorem volumeCoefficient_wideMetric (i : atlas.Index) (x : Coord 3) :
    volumeCoefficient wideMetric standard i x = 8 * volumeCoefficient metric standard i x := by
  rw [volumeCoefficient, volumeCoefficient, sqrt_det_wideMetric, gram_metric, Matrix.det_one,
    Real.sqrt_one, mul_one, mul_comm]

end Supplements.SkewTorus

end
