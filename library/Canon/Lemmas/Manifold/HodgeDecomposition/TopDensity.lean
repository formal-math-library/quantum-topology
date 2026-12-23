/-
Forms of top degree as multiples of the volume form, through their values on positive frames.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Frames
import Canon.Lemmas.Riemannian.VolumeMeasureForm

/-!
# The density of a form of top degree

A form of top degree takes one value on all positive orthonormal bases of a tangent space.  This
function is continuous for a smooth form, and the integral of the form is the integral of the
function for the volume measure.

## Main definitions

* `Manifold.topDensity g o α x`: the value of `α` on a positive orthonormal basis at `x`.

## Main results

* `Manifold.apply_eq_topDensity`: it is the value on every such basis.
* `Manifold.continuous_topDensity`: it is continuous.
* `Manifold.integral_eq_integral_topDensity`: it integrates to the integral of the form.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)
  (α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ)

/-- The value of a form of top degree on a positive orthonormal basis. -/
def topDensity (x : M) : ℝ :=
  α x fun i => positiveFrameMap g o x x (FormCoeff.stdBasis n i)

variable {g o α}

omit [NeZero n] in
/-- A form of top degree on a positive basis is the root of the Gram determinant times its value
on a positive orthonormal basis. -/
theorem apply_eq_sqrt_det_mul {x : M} {B d : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)}
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (hBo : (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation = o.toFun x)
    (hdo : (d.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation = o.toFun x) :
    α x d = √(Matrix.of fun i j => g.inner x (d i) (d j)).det * α x B := by
  have hpos : 0 < B.det d := by
    rw [← Basis.orientation_eq_iff_det_pos]
    refine (_root_.Orientation.reindex ℝ (TangentSpace (𝓡 n) x)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).injective ?_
    rw [← Basis.orientation_reindex, ← Basis.orientation_reindex, hBo, hdo]
  have hval : α x d = B.det d * α x B := by
    have h := congrArg (fun F => F ⇑d) ((α x).toAlternatingMap.eq_smul_basis_det B)
    simpa [mul_comm] using h
  have hgram : (Matrix.of fun i j => g.inner x (d i) (d j)) =
      (B.toMatrix d).transpose * B.toMatrix d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    conv_lhs => arg 1; arg 2; rw [← B.sum_repr (d i)]
    conv_lhs => arg 2; rw [← B.sum_repr (d j)]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hB,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.transpose_apply, Basis.toMatrix_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hval, hgram, Matrix.det_mul, Matrix.det_transpose, ← Basis.det_apply,
    Real.sqrt_mul_self hpos.le]

/-- **The density is the value on every positive orthonormal basis.** -/
theorem apply_eq_topDensity {x : M} {B : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)}
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (hBo : (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation = o.toFun x) :
    α x B = topDensity g o α x := by
  obtain ⟨C, hC, hCn, hCo⟩ :=
    isPosOrthoFrame_positiveFrameMap (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 n) x)
  have h : (Matrix.of fun i j => g.inner x (B i) (B j)) = 1 := by
    ext i j
    simp [hB, Matrix.one_apply]
  simp only [topDensity, hC]
  rw [apply_eq_sqrt_det_mul hCn hCo hBo, h, Matrix.det_one, Real.sqrt_one, one_mul]

/-- The density is the value on every positive orthonormal frame map. -/
theorem IsPosOrthoFrame.apply_eq_topDensity {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L) :
    α x (fun i => L (FormCoeff.stdBasis n i)) = topDensity g o α x := by
  obtain ⟨d, hd, hdn, hdo⟩ := hL
  simp only [hd]
  exact Manifold.apply_eq_topDensity hdn hdo

/-- **The density of a smooth form is continuous.** -/
theorem continuous_topDensity (hα : IsSmoothForm (𝓡 n) α) : Continuous (topDensity g o α) := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  set ψ := extChartAt (𝓡 n) c
  have hev : ∀ x ∈ ψ.source, topDensity g o α x =
      formInChartB (𝓡 n) c α (ψ x)
        (fun i => positiveFrameInChart g o c (ψ x) (FormCoeff.stdBasis n i)) := fun x hx => by
    rw [← (isPosOrthoFrame_positiveFrameMap hx).apply_eq_topDensity, positiveFrameMap_eq hx,
      formInChartB, ψ.left_inv hx]
    rfl
  have hc : ContinuousOn (fun z => formInChartB (𝓡 n) c α z
      (fun i => positiveFrameInChart g o c z (FormCoeff.stdBasis n i))) ψ.target :=
    continuous_eval.comp_continuousOn ((hα c).continuousOn.prodMk
      (continuousOn_pi.2 fun i =>
        ((contDiffOn_positiveFrameInChart c).continuousOn.clm_apply continuousOn_const)))
  exact ((hc.comp (continuousOn_extChartAt c) ψ.mapsTo).congr hev).continuousAt
    ((isOpen_extChartAt_source c).mem_nhds (mem_extChartAt_source c))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The integral of a smooth form of top degree is that of its density.** -/
theorem integral_eq_integral_topDensity (hα : IsSmoothForm (𝓡 n) α) :
    integral (𝓡 n) o α = ∫ x, topDensity g o α x ∂Riemannian.volumeMeasure g :=
  Riemannian.integral_eq_integral_volumeMeasure g o (continuous_topDensity hα) fun x d hd => by
    obtain ⟨B, hB, hBn, hBo⟩ :=
      isPosOrthoFrame_positiveFrameMap (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 n) x)
    rw [apply_eq_sqrt_det_mul hBn hBo hd, apply_eq_topDensity hBn hBo]

end Manifold
