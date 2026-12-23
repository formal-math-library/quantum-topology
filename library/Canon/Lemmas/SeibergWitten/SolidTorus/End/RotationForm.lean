/-
The one-form of the rotation to the end frame, on the end.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.SpinConnection
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Frame

/-!
# The rotation form of the end frame

On the end the matrix of the end frame is a function of the angle of the disc, and the component
along the core field of its angular velocity is minus the differential of the angle.  So in the
coordinates the rotation form is `s du 0 + du 1`.

## Main results

* `SeibergWitten.SolidTorus.frameRotationForm_endFrame_endMap`: the form.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Real Filter Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s : ℝ}

/-- The rows of the matrix of the end frame on the end as functions of the angle. -/
def endRow (j : Fin 3) (θ : ℝ) : Fin 3 → ℝ :=
  ![![sin θ, cos θ * sin θ, -(cos θ * cos θ)], ![-cos θ, sin θ * sin θ, -(sin θ * cos θ)],
    ![0, cos θ, sin θ]] j

/-- Their derivatives. -/
def endRowDeriv (j : Fin 3) (θ : ℝ) : Fin 3 → ℝ :=
  ![![cos θ, cos θ * cos θ - sin θ * sin θ, 2 * sin θ * cos θ],
    ![sin θ, 2 * sin θ * cos θ, sin θ * sin θ - cos θ * cos θ], ![0, -sin θ, cos θ]] j

theorem hasDerivAt_endRow (j : Fin 3) (θ : ℝ) :
    HasDerivAt (endRow j) (endRowDeriv j θ) θ := by
  have hs := hasDerivAt_sin θ
  have hc := hasDerivAt_cos θ
  refine hasDerivAt_pi.2 fun l => ?_
  fin_cases j <;> fin_cases l
  exacts [hs, (hc.mul hs).congr_deriv (by simp [endRowDeriv]; ring),
    (hc.mul hc).neg.congr_deriv (by simp [endRowDeriv]; ring),
    hc.neg.congr_deriv (by simp [endRowDeriv]), (hs.mul hs).congr_deriv (by simp [endRowDeriv]; ring),
    (hs.mul hc).neg.congr_deriv (by simp [endRowDeriv]; ring), hasDerivAt_const θ 0, hc, hs]

/-- The component along the first axis of half the sum of the cross products is `-1`. -/
theorem sum_cross_endRow (θ : ℝ) : ∑ j, (endRowDeriv j θ ⨯₃ endRow j θ) 0 = -2 := by
  simp [endRow, endRowDeriv, Fin.sum_univ_three, cross_apply]
  linear_combination (-3 - (sin θ ^ 2 + cos θ ^ 2 - 1)) * sin_sq_add_cos_sq θ

theorem endRow_eq (s : ℝ) (u : Fin 3 → ℝ) (j : Fin 3) :
    (normalTurn s u * endRotation s u) j = endRow j (endAngle s u) := by
  funext l
  fin_cases j <;> fin_cases l <;>
    simp [normalTurn, endRotation, endRow, Matrix.mul_apply, Fin.sum_univ_three]

/-- The fields of the solid torus through the coordinate fields. -/
theorem frameField_endMap {u : Fin 3 → ℝ} (hq : q (exp (2 * u 2)) = (exp (2 * u 2))⁻¹)
    (k : Fin 3) :
    frameField q s k (endMap s u) =
      ∑ i, endRotation s u i k • fderiv ℝ (endMap s) u (Pi.single i 1) := by
  simp only [fderiv_endMap_single hq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ l, ∑ i, endRotation s u i k * endRotation s u i l = if k = l then 1 else 0 :=
    fun l => by
      have h0 : (endRotation s u)ᵀ * endRotation s u = 1 :=
        mul_eq_one_comm.1 (endRotation_mul_transpose s u)
      have h1 := congrFun (congrFun h0 k) l
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      exact h1
  simp [h]

/-- A derivative along a field of the solid torus on the end, in the coordinates. -/
theorem frameDeriv_torusFrame_endMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 3 → ℝ) → V} {u : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (endMap s u))
    (hq : q (exp (2 * u 2)) = (exp (2 * u 2))⁻¹) (k : Fin 3) :
    frameDeriv (torusFrame q s) k f (endMap s u) =
      ∑ i, endRotation s u i k • fderiv ℝ (f ∘ endMap s) u (Pi.single i 1) := by
  rw [frameDeriv_torusFrame, frameField_endMap hq, map_sum,
    fderiv_comp u hf ((contDiff_endMap (n := 1)).differentiable one_ne_zero u)]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- **The rotation form on the end** is `s du 0 + du 1`. -/
theorem frameRotationForm_endFrame_endMap (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {u : Fin 3 → ℝ} (hu : 2 < exp (2 * u 2)) (hqu : q (exp (2 * u 2)) = (exp (2 * u 2))⁻¹)
    (k : Fin 3) :
    frameRotationForm (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) (torusFrame q s 0)
        k (endMap s u) = endRotation s u 0 k * s + endRotation s u 1 k := by
  have hθ : HasFDerivAt (endAngle s)
      (-(ContinuousLinearMap.proj 1 + s • ContinuousLinearMap.proj 0 :
        (Fin 3 → ℝ) →L[ℝ] ℝ)) u :=
    ((hasFDerivAt_apply 1 u).add ((hasFDerivAt_apply 0 u).const_mul s)).neg
  have hd : ∀ j, frameDeriv (torusFrame q s) k
      (fun z => frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) z j)
      (endMap s u) = -(endRotation s u 0 k * s + endRotation s u 1 k) •
        endRowDeriv j (endAngle s u) := fun j => by
    have hA : (fun z => frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) z j) =
        fun z => endFrameMatrix z j := funext fun z => by rw [frameMatrix_endFrame hqs hq]
    have hev : ((fun z => endFrameMatrix z j) ∘ endMap s) =ᶠ[𝓝 u] endRow j ∘ endAngle s := by
      filter_upwards [((continuous_apply 2).const_mul (2 : ℝ)).rexp.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hu)] with z hz
      show endFrameMatrix (endMap s z) j = endRow j (endAngle s z)
      rw [endFrameMatrix_endMap (le_of_lt hz), endRow_eq]
    have hr := hasDerivAt_endRow j (endAngle s u)
    have hrow := hr.hasFDerivAt.comp u hθ
    rw [hA, frameDeriv_torusFrame_endMap
      (differentiableAt_pi.2 fun l => (contDiff_endFrameMatrix j l).differentiable (by simp) _) hqu,
      hev.fderiv_eq, hrow.fderiv, Fin.sum_univ_three]
    simp [smul_smul]
    module
  unfold frameRotationForm angularVelocity
  rw [direction_torusFrame hqs hq]
  simp only [hd, map_smul, LinearMap.smul_apply]
  rw [← Finset.smul_sum, single_dotProduct, one_mul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hA : ∀ j, frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s)
      (endMap s u) j = endRow j (endAngle s u) := fun j => by
    rw [frameMatrix_endFrame hqs hq, endFrameMatrix_endMap hu.le, endRow_eq]
  simp only [hA, Finset.sum_apply, sum_cross_endRow]
  ring

end SeibergWitten.SolidTorus

end
