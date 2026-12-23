/-
The sphere minus four discs is orientable.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.RiemannSurface.FourHoledSphere
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Complex

/-!
# An orientation of the sphere minus four discs

The changes of coordinates of the sphere minus four discs are holomorphic, read in the plane
through one linear identification with `ℂ`, so their determinants are squared absolute values and
the constant orientation of the model plane is an orientation of the surface.

## Main result

* `Canon.Models.FourHoledSphere.nonempty_orientation`: the surface has an orientation.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Models.FourHoledSphere

open EuclideanHalfSpace

/-- A real-linear conjugate of the multiplication by a complex number has non-negative
determinant. -/
theorem det_conj_mul_nonneg (e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ) (w : ℂ) :
    0 ≤ LinearMap.det (e.symm.toLinearMap ∘ₗ Algebra.lmul ℝ ℂ w ∘ₗ e.toLinearMap) := by
  have h := LinearMap.det_conj (Algebra.lmul ℝ ℂ w) e.symm
  rw [LinearEquiv.symm_symm] at h
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg w

/-- The model plane as the complex plane, second coordinate real. -/
def planeCoordEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := planeCoord
      map_add' := map_add planeCoord
      map_smul' := map_smul planeCoord
      invFun := fun z => WithLp.toLp 2 ![z.im, z.re]
      left_inv := fun w => PiLp.ext <| Fin.forall_fin_two.2
        ⟨by simp [planeCoord_apply], by simp [planeCoord_apply]⟩
      right_inv := fun z => by simp [planeCoord_apply] }

/-- The changes of the tangent coordinates preserve the orientation of the plane. -/
theorem det_tangentCoordChange_pos {x x₀ : Surface}
    (h : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 < (tangentCoordChange (𝓡∂ 2) x x₀ x).det := by
  set i := chartIndex (val x)
  set j := chartIndex (val x₀)
  set u : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) x x
  set w : ℂ := deriv (coord j ∘ coordInv i) (planeCoord u)
  have hs : (chart i x) ∈ ((chart i).symm ≫ₕ chart j).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(chart i).map_source (mem_coordSource_chartIndex x), ?_⟩
    rw [mem_preimage, (chart i).left_inv (mem_coordSource_chartIndex x)]
    exact h
  have hv : ∀ v ∈ range (𝓡∂ 2), toComplex ((𝓡∂ 2).symm v) = planeCoord v := fun v hv => by
    have h := (𝓡∂ 2).right_inv hv
    simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
    rw [planeCoord_apply, toComplex, h]
  have hu : u ∈ range (𝓡∂ 2) := ⟨chart i x, rfl⟩
  have hu' : (𝓡∂ 2).symm u = chart i x := (𝓡∂ 2).left_inv _
  have hdom : planeCoord u ∈ transDomain i j := by
    rw [← hv u hu, hu']
    exact (trans_spec hs).1
  have hG : HasFDerivWithinAt
      (fun v => planeCoordEquiv.symm (coord j (coordInv i (planeCoordEquiv v))))
      ((planeCoordEquiv.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.mul ℝ ℂ w).comp planeCoordEquiv.toContinuousLinearMap)))
      (range (𝓡∂ 2)) u := by
    have hd : HasFDerivAt (coord j ∘ coordInv i) (ContinuousLinearMap.mul ℝ ℂ w) (planeCoord u) := by
      refine ((((differentiableOn_trans i j).differentiableAt
        ((isOpen_transDomain i j).mem_nhds hdom)).hasDerivAt.hasFDerivAt).restrictScalars
          ℝ).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
      simp [w, mul_comm]
    exact (planeCoordEquiv.symm.hasFDerivAt.comp u (hd.comp u planeCoordEquiv.hasFDerivAt)).hasFDerivWithinAt
  have heq : ((extChartAt (𝓡∂ 2) x₀) ∘ (extChartAt (𝓡∂ 2) x).symm) =ᶠ[𝓝[range (𝓡∂ 2)] u]
      fun v => planeCoordEquiv.symm (coord j (coordInv i (planeCoordEquiv v))) := by
    have hopen : (𝓡∂ 2).symm ⁻¹' ((chart i).symm ≫ₕ chart j).source ∈ 𝓝 u :=
      (((chart i).symm ≫ₕ chart j).open_source.preimage (𝓡∂ 2).continuous_symm).mem_nhds
        (by rw [mem_preimage, hu']; exact hs)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with v hv' hvr
    obtain ⟨-, h2, h3⟩ := trans_spec hv'
    rw [hv v hvr] at h2 h3
    show (chart j ((chart i).symm ((𝓡∂ 2).symm v))).val = _
    rw [h3]
    exact PiLp.ext <| Fin.forall_fin_two.2
      ⟨(ofComplex_val h2).1, (ofComplex_val h2).2⟩
  have hd := (hG.congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin hu)).fderivWithin ((𝓡∂ 2).uniqueDiffOn u hu)
  have hne : (tangentCoordChange (𝓡∂ 2) x x₀ x).det ≠ 0 :=
    right_ne_zero_of_mul_eq_one (Manifold.det_tangentCoordChange_mul_det
      (mem_chart_source _ x) h)
  refine lt_of_le_of_ne ?_ hne.symm
  rw [tangentCoordChange_def, hd]
  exact det_conj_mul_nonneg planeCoordEquiv.toLinearEquiv w

/-- The sphere minus four discs has an orientation. -/
theorem nonempty_orientation : Nonempty (Manifold.Orientation (𝓡∂ 2) Surface) := by
  obtain ⟨o, -⟩ := Manifold.Orientation.exists_of_sign (I := 𝓡∂ 2) (M := Surface)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation (fun _ => 1) fun x₀ => by
      filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x₀] with x hx
      simpa using det_tangentCoordChange_pos hx
  exact ⟨o⟩

end Canon.Models.FourHoledSphere
