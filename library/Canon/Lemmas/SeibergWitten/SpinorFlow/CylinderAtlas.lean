/-
The charts of the product of a line and a framed three-manifold keep the orientation.
-/
import Canon.Lemmas.Manifold.FrameJacobianIntegral
import Canon.Lemmas.Manifold.SignedZeros.Product
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.SpinorFlow.Zeros

/-!
# Charts of a framed three-manifold

The charts in which the frame is positive overlap smoothly and keep the orientation.  So do those of
the product with a line.

## Main results

* `SeibergWitten.SpinorFlow.isOrientedAtlas_frameChart`
* `SeibergWitten.SpinorFlow.isOrientedAtlas_cylinderChart`
-/

open InstantonFloer.Closed (OrientedFrame)
open Module Set Manifold Filter
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.SpinorFlow

/-- The derivative of a map read in a chart. -/
theorem mfderiv_eq_fderiv_comp_symm {E H X V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {κ : OpenPartialHomeomorph X V} {x : X} (hx : x ∈ κ.source)
    (hκ : MDifferentiableAt I 𝓘(ℝ, V) κ x) (hκ' : MDifferentiableAt 𝓘(ℝ, V) I κ.symm (κ x))
    {F : X → W} (hF : MDifferentiableAt I 𝓘(ℝ, W) F x) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, W) F x v = fderiv ℝ (F ∘ κ.symm) (κ x) (mfderiv I 𝓘(ℝ, V) κ x v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) (F ∘ κ.symm) (κ x) :=
    MDifferentiableAt.comp (κ x) ((κ.left_inv hx).symm ▸ hF) hκ'
  have h2 : F =ᶠ[𝓝 x] (F ∘ κ.symm) ∘ κ := by
    filter_upwards [κ.open_source.mem_nhds hx] with z hz using congrArg F (κ.left_inv hz).symm
  have h3 := h2.mfderiv_eq.trans (mfderiv_comp x h1 hκ)
  rw [mfderiv_eq_fderiv] at h3
  exact DFunLike.congr_fun h3 v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {y z : M}

/-- The frame at `y` goes to the standard basis. -/
theorem frameEquiv_apply (y : M) (j : Fin 3) :
    frameEquiv e y (e.toFun j y) = EuclideanSpace.basisFun (Fin 3) ℝ j := by
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := e.isFrame.toBasisAt (mem_univ y)
  have h1 : b j = e.toFun j y := e.isFrame.toBasisAt_coe (mem_univ y) j
  rw [← h1]
  exact (b.equiv_apply j _ _).trans (congrFun (OrthonormalBasis.coe_toBasis _) j)

theorem contMDiffAt_frameChart (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (frameChart e y) z :=
  (frameEquiv e y).contDiff.contDiffAt.contMDiffAt.comp z
    (contMDiffOn_chart.contMDiffAt ((chartAt _ y).open_source.mem_nhds hz))

/-- The derivative of the chart at `y`. -/
theorem frameDeriv_frameChart (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source)
    (j : Fin 3) : frameDeriv e.toFun j (frameChart e y) z = frameEquiv e y
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (chartAt (EuclideanSpace ℝ (Fin 3)) y) z
        (e.toFun j z)) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := frameEquiv e y
  exact frameDeriv_clm_apply e.toFun j L ((contMDiffOn_chart.contMDiffAt
    ((chartAt _ y).open_source.mem_nhds hz)).mdifferentiableAt (I := 𝓡 3) (n := ∞) (by simp))

/-- In the chart at `y` the frame is the standard basis at `y`. -/
theorem frameDeriv_frameChart_self (y : M) (j : Fin 3) :
    frameDeriv e.toFun j (frameChart e y) y = EuclideanSpace.basisFun (Fin 3) ℝ j := by
  rw [frameDeriv_frameChart e (mem_chart_source _ y), ← frameEquiv_apply e]
  exact congrArg (frameEquiv e y) ((congrArg
    (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (e.toFun j y))
      (mfderiv_extChartAt_eq_tangentCoordChange (mem_chart_source _ y))).trans
        (tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) y)))

/-- The Jacobian of the chart at `y` in the frame. -/
theorem det_frameDeriv_frameChart (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      frameDeriv e.toFun j (frameChart e y) z) = (Matrix.of fun i j => frameEquiv e y
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (chartAt (EuclideanSpace ℝ (Fin 3)) y) z
          (e.toFun j z)) i).det := by
  rw [Basis.det_apply]
  congr 1
  ext i j
  simp only [frameDeriv_frameChart e hz]
  rfl

/-- The frame is positive in the chart at `y`. -/
theorem mem_frameChart_source : z ∈ (frameChart e y).source ↔
    z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source ∧
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
        frameDeriv e.toFun j (frameChart e y) z := by
  refine and_congr_right fun hz => ⟨fun h => ?_, fun h => mem_interior_iff_mem_nhds.2 ?_⟩
  · exact (interior_subset h).trans_eq (det_frameDeriv_frameChart e hz).symm
  · have hO := (chartAt (EuclideanSpace ℝ (Fin 3)) y).open_source
    filter_upwards [((continuousOn_det_frameDeriv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      e.isFrame hO fun z hz => contMDiffAt_frameChart e hz).continuousAt
        (hO.mem_nhds hz)).eventually (lt_mem_nhds h), hO.mem_nhds hz] with w hw hw'
    exact hw.trans_eq (det_frameDeriv_frameChart e hw')

theorem contMDiffAt_frameChart_symm (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (frameChart e y).symm
      (frameChart e y z) := by
  have h : (frameEquiv e y).symm (frameChart e y z) = chartAt (EuclideanSpace ℝ (Fin 3)) y z :=
    (frameEquiv e y).symm_apply_apply _
  refine ContMDiffAt.comp (f := (frameEquiv e y).symm)
    (g := (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm) (frameChart e y z) ?_
      (frameEquiv e y).symm.contDiff.contDiffAt.contMDiffAt
  rw [h]
  exact contMDiffOn_chart_symm.contMDiffAt ((chartAt _ y).open_target.mem_nhds
    ((chartAt _ y).map_source hz))

/-- **The charts of a framed three-manifold** keep the orientation. -/
theorem isOrientedAtlas_frameChart : SignedZeros.IsOrientedAtlas (frameChart e) where
  mem_source y := by
    refine (mem_frameChart_source e).2 ⟨mem_chart_source _ y, ?_⟩
    simp only [frameDeriv_frameChart_self, ← OrthonormalBasis.coe_toBasis, Basis.det_self,
      zero_lt_one]
  contDiffAt {x y z} hx hy := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (frameChart e x z) ?_
      (contMDiffAt_frameChart_symm e hx.1))
    rw [(frameChart e x).left_inv hx]
    exact contMDiffAt_frameChart e hy.1
  det_pos {x y z} hx hy := by
    have h1 := ((mem_frameChart_source e).1 hx).2
    have h2 := ((mem_frameChart_source e).1 hy).2
    have h3 (j : Fin 3) : frameDeriv e.toFun j (frameChart e y) z =
        (fderiv ℝ (frameChart e y ∘ (frameChart e x).symm) (frameChart e x z) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) (frameDeriv e.toFun j (frameChart e x) z) :=
      mfderiv_eq_fderiv_comp_symm hx ((contMDiffAt_frameChart e hx.1).mdifferentiableAt (by simp))
        ((contMDiffAt_frameChart_symm e hx.1).mdifferentiableAt (by simp))
        ((contMDiffAt_frameChart e hy.1).mdifferentiableAt (by simp)) _
    simp only [h3] at h2
    refine pos_of_mul_pos_left ?_ h1.le
    exact h2.trans_eq (Basis.det_comp _ _ _)

theorem isOrientedAtlas_cylinderChart : SignedZeros.IsOrientedAtlas (cylinderChart e) :=
  SignedZeros.isOrientedAtlas_refl.prod (isOrientedAtlas_frameChart e)

end SeibergWitten.SpinorFlow
