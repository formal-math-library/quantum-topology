/-
Integration over the unit circle.
-/
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.RealLine
import Canon.Surface.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integral of a one-form over the circle

The unit circle of `ℂ`, with its counterclockwise orientation `Surface.circleOrientation`, is a
closed manifold of dimension one.  Its angular form `dθ` takes the value `1` on the velocity of
the rotation.  For every continuous function `f` on the circle, the sum of the chart integrals of
`f dθ` over a partition of unity is `∫ t in -π..π, f (exp (i t))` (`Manifold.chartSum_circle`).
-/

open scoped Manifold ContDiff Topology Real
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

/-- The angular form `dθ` of the unit circle: the one-form whose value on the velocity of the
counterclockwise rotation at unit speed (`Surface.circleTangent`) is `1`. -/
def circleAngleForm (x : Circle) : TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 1)) ℝ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap
      (show EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ from (Surface.circleFrame x).coord 0))

theorem circleAngleForm_apply (x : Circle) (v : Fin 1 → TangentSpace (𝓡 1) x) :
    circleAngleForm x v = (Surface.circleFrame x).coord 0 (v 0) := rfl

theorem circleAngleForm_circleTangent (x : Circle) (v : Fin 1 → TangentSpace (𝓡 1) x)
    (hv : v 0 = Surface.circleTangent x) : circleAngleForm x v = 1 := by
  rw [circleAngleForm_apply, hv, ← Surface.circleFrame_apply x 0, Basis.coord_apply,
    Basis.repr_self]
  simp

/-- A one-form on the circle is the angular form times its value on the velocity of the
rotation. -/
theorem eq_smul_circleAngleForm (x : Circle) (η : TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ) :
    η = η (fun _ => Surface.circleTangent x) • circleAngleForm x := by
  ext v
  have hv : v = Function.update (fun _ : Fin 1 => Surface.circleTangent x) 0
      ((Surface.circleFrame x).coord 0 (v 0) • Surface.circleTangent x) := by
    funext i
    have h := (Surface.circleFrame x).sum_repr (v 0)
    rw [Fin.sum_univ_one, Surface.circleFrame_apply] at h
    rw [Subsingleton.elim i 0, Function.update_self]
    exact h.symm
  rw [ContinuousAlternatingMap.smul_apply, circleAngleForm_apply]
  conv_lhs => rw [hv, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self]
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- The parametrization `t ↦ exp (i t)` of the circle, with the line `EuclideanSpace ℝ (Fin 1)`
as its source. -/
def circleParam (z : EuclideanSpace ℝ (Fin 1)) : Circle := Circle.exp (z 0)

theorem mdifferentiableAt_circleParam (z : EuclideanSpace ℝ (Fin 1)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) circleParam z :=
  (mdifferentiableAt_circleExp (z 0)).comp z
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).mdifferentiableAt

/-- The derivative of the parametrization of the circle sends the basis vector of the line to
the velocity of the rotation. -/
theorem mfderiv_circleParam (z : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 1))
    (hv : v 0 = 1) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) circleParam z v =
      Surface.circleTangent (circleParam z) := by
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) circleParam z =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (z 0)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ)
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) z) :=
    mfderiv_comp z (mdifferentiableAt_circleExp (z 0))
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).mdifferentiableAt
  rw [h1, ContinuousLinearMap.mfderiv_eq]
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (z 0) (v 0) = _
  rw [hv]
  exact (Surface.circleTangent_exp (z 0)).trans (one_smul _ _) |>.symm

/-- Every point of the circle other than `exp (i π) = -1` is `exp (i t)` for a unique `t` with
`-π < t < π`. -/
theorem exists_circleParam_eq {w : Circle} (hw : w ≠ Circle.exp π) :
    ∃ z : EuclideanSpace ℝ (Fin 1), z 0 ∈ Ioo (-π) π ∧ circleParam z = w := by
  refine ⟨EuclideanSpace.single (0 : Fin 1) (Complex.arg (w : ℂ)), ?_, ?_⟩
  · have h1 : -π < Complex.arg (w : ℂ) := Complex.neg_pi_lt_arg _
    have h2 : Complex.arg (w : ℂ) ≤ π := Complex.arg_le_pi _
    have h3 : Complex.arg (w : ℂ) ≠ π := fun h => hw (by rw [← h, Circle.exp_arg])
    simpa using ⟨h1, lt_of_le_of_ne h2 h3⟩
  · unfold circleParam
    simp [Circle.exp_arg]

theorem injOn_circleParam :
    InjOn circleParam {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Ioo (-π) π} := by
  intro z hz z' hz' h
  have h1 := Circle.arg_exp hz.1 hz.2.le
  have h2 := Circle.arg_exp hz'.1 hz'.2.le
  have h3 : z 0 = z' 0 := by
    rw [← h1, ← h2]
    exact congrArg (fun w : Circle => Complex.arg (w : ℂ)) h
  ext i
  rw [Subsingleton.elim i 0]
  exact h3

/-- The one-form `f dθ` on the circle, for a continuous function `f`, is continuous in charts. -/
theorem continuousInCharts_smul_circleAngleForm {f : Circle → ℝ} (hf : Continuous f) :
    ContinuousInCharts (𝓡 1) (fun x : Circle => f x • circleAngleForm x) := by
  refine continuousInCharts_of_frame (𝓡 1) Surface.circleFrame (fun i => ?_) ?_
  · simp only [Surface.circleFrame_apply]
    exact continuous_circle_vectorField Surface.circleTangent_exp
  · refine hf.congr fun x => ?_
    show f x = f x * circleAngleForm x _
    rw [circleAngleForm_circleTangent x _ (Surface.circleFrame_apply x 0), mul_one]

/-- **The integral over the circle.**  For every continuous real function `f` on the unit
circle, the sum of the chart integrals of the one-form `f dθ`, over any partition of unity
subordinate to chart domains and for the counterclockwise orientation, is
`∫ t in -π..π, f (exp (i t))`. -/
theorem chartSum_circle (f : Circle → ℝ) (hf : Continuous f)
    (hk : 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    {ι : Type*} (ρ : PartitionOfUnity ι Circle) (c : ι → Circle)
    (hρ : ρ.IsSubordinate fun i => (extChartAt (𝓡 1) (c i)).source) :
    chartSum (𝓡 1) Surface.circleOrientation (fun x => f x • circleAngleForm x) hk b b.addHaar
        (fun i => ⇑(ρ i)) c =
      ∫ t in (-π)..π, f (Circle.exp t) := by
  have hα := continuousInCharts_smul_circleAngleForm hf
  have hc : IsCompact (closure {x : Circle | f x • circleAngleForm x ≠ 0}) :=
    isClosed_closure.isCompact
  have hU : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Ioo (-π) π} :=
    lineCoord.measurable measurableSet_Ioo
  have hnull : ∀ x : Circle, lineBasis.addHaar ((extChartAt (𝓡 1) x).target \
      (extChartAt (𝓡 1) x).symm ⁻¹'
        (circleParam '' {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Ioo (-π) π})) = 0 := by
    intro x
    refine measure_mono_null ?_ (measure_singleton (extChartAt (𝓡 1) x (Circle.exp π)))
    rintro y ⟨hy, hy'⟩
    by_contra hne
    apply hy'
    have hw : (extChartAt (𝓡 1) x).symm y ≠ Circle.exp π := by
      intro h
      apply hne
      rw [mem_singleton_iff, ← h, (extChartAt (𝓡 1) x).right_inv hy]
    obtain ⟨z, hz, hzw⟩ := exists_circleParam_eq hw
    exact ⟨z, hz, hzw⟩
  rw [chartSum_basis (𝓡 1) Surface.circleOrientation _ hk lineBasis b,
    chartSum_eq_setIntegral_of_parametrization (𝓡 1) Surface.circleOrientation hα hc hk
      lineBasis ρ c hρ hU (fun z _ => mdifferentiableAt_circleParam z) injOn_circleParam hnull]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
    ← setIntegral_line (Ioo (-π) π) fun t => f (Circle.exp t)]
  refine setIntegral_congr_fun hU fun z _ => ?_
  have hframe : ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) circleParam z (lineBasis i) =
      Surface.circleTangent (circleParam z) := fun i =>
    mfderiv_circleParam z _ (lineBasis_apply_zero i)
  have hsign : frameSign (Surface.circleOrientation.toFun (circleParam z))
      (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) circleParam z (lineBasis i)) = 1 := by
    have : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) circleParam z (lineBasis i)) =
        ⇑((Surface.circleFrame (circleParam z)).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)) := by
      funext i
      rw [hframe i, Basis.reindex_apply, Surface.circleFrame_apply]
    rw [this]
    exact frameSign_basis_of_eq rfl
  rw [hsign, one_smul]
  show f (circleParam z) * circleAngleForm (circleParam z) _ = f (Circle.exp (z 0))
  rw [circleAngleForm_circleTangent _ _ (hframe _), mul_one]
  rfl

end Manifold
