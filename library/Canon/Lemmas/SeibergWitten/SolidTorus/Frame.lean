/-
The frame of a solid torus with a rotationally symmetric metric on the disc and a twist.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameVolumeModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The frame of a twisted solid torus

On three-space with coordinates `x = y 0` and `w = (y 1, y 2)`, `σ = |w|²`, let `q > 0` be a
function of `σ` and `s` a real number.  The fields `∂ₓ + s (w₂ ∂₁ - w₁ ∂₂)`, `q ^ (-1/2) ∂₁`,
`q ^ (-1/2) ∂₂` form a frame invariant under the translation of `x` by one; the quotient is the
product of the plane with the metric `q |dw|²` and a line, divided by a translation combined with
the rotation by `s`.

## Main definitions

* `SeibergWitten.SolidTorus.torusFrame`: the frame.
* `SeibergWitten.SolidTorus.gaussCurvature`: the curvature of `q |dw|²`.

## Main results

* `SeibergWitten.SolidTorus.structureFunction_torusFrame`: the structure functions.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The square of the distance from the core. -/
def coreDistSq (y : Fin 3 → ℝ) : ℝ := y 1 ^ 2 + y 2 ^ 2

theorem coreDistSq_nonneg (y : Fin 3 → ℝ) : 0 ≤ coreDistSq y := by
  unfold coreDistSq
  positivity

theorem contDiff_coreDistSq {n : ℕ∞ω} : ContDiff ℝ n coreDistSq :=
  ((contDiff_apply ℝ ℝ 1).pow 2).add ((contDiff_apply ℝ ℝ 2).pow 2)

theorem hasFDerivAt_coreDistSq (y : Fin 3 → ℝ) :
    HasFDerivAt coreDistSq ((2 * y 1) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
      (2 * y 2) • ContinuousLinearMap.proj 2) y := by
  refine (((hasFDerivAt_apply 1 y).pow 2).add ((hasFDerivAt_apply 2 y).pow 2)).congr_fderiv ?_
  ext v
  simp

variable (q : ℝ → ℝ) (s : ℝ)

/-- The length of the coordinate vectors of the plane, inverted, as a function of `σ`. -/
def radialScale (σ : ℝ) : ℝ := (Real.sqrt (q σ))⁻¹

/-- The factor of the two plane fields. -/
def scale (y : Fin 3 → ℝ) : ℝ := radialScale q (coreDistSq y)

/-- The partial derivatives of the factor in the plane. -/
def scaleDeriv (i : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  2 * (if i = 0 then 0 else y i) * deriv (radialScale q) (coreDistSq y)

/-- The Gauss curvature of the metric `q σ |dw|²` on the plane. -/
def gaussCurvature (σ : ℝ) : ℝ :=
  4 * radialScale q σ * (deriv (radialScale q) σ + σ * deriv (deriv (radialScale q)) σ) -
    4 * σ * deriv (radialScale q) σ ^ 2

/-- The three vectors of the frame as functions of the point. -/
def frameField (i : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if i = 0 then ![1, s * y 2, -(s * y 1)] else scale q y • Pi.single i 1

/-- The frame. -/
def torusFrame (i : Fin 3) (y : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := frameField q s i y

variable {q s}

/-- The derivative along a field of the frame. -/
theorem frameDeriv_torusFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 3)
    (f : (Fin 3 → ℝ) → V) (y : Fin 3 → ℝ) :
    frameDeriv (torusFrame q s) i f y = fderiv ℝ f y (frameField q s i y) := by
  rw [frameDeriv, mfderiv_eq_fderiv]
  rfl

/-- The frame is invariant under the translations along the first coordinate. -/
theorem frameField_add (i : Fin 3) (y : Fin 3 → ℝ) (t : ℝ) :
    frameField q s i (y + Pi.single 0 t) = frameField q s i y := by
  simp [frameField, scale, coreDistSq]

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)

include hqs hq

theorem contDiffAt_radialScale {σ : ℝ} (hσ : 0 ≤ σ) : ContDiffAt ℝ ∞ (radialScale q) σ :=
  (hqs.contDiffAt.sqrt (hq σ hσ).ne').inv (Real.sqrt_pos.2 (hq σ hσ)).ne'

theorem contDiff_scale : ContDiff ℝ ∞ (scale q) :=
  contDiff_iff_contDiffAt.2 fun y => (contDiffAt_radialScale hqs hq (coreDistSq_nonneg y)).comp y
    contDiff_coreDistSq.contDiffAt

omit hqs in
theorem scale_pos (y : Fin 3 → ℝ) : 0 < scale q y :=
  inv_pos.2 (Real.sqrt_pos.2 (hq _ (coreDistSq_nonneg y)))

omit hqs in
theorem scale_sq (y : Fin 3 → ℝ) : scale q y ^ 2 * q (coreDistSq y) = 1 := by
  rw [scale, radialScale, inv_pow, Real.sq_sqrt (hq _ (coreDistSq_nonneg y)).le]
  exact inv_mul_cancel₀ (hq _ (coreDistSq_nonneg y)).ne'

theorem fderiv_scale (y v : Fin 3 → ℝ) :
    fderiv ℝ (scale q) y v = scaleDeriv q 1 y * v 1 + scaleDeriv q 2 y * v 2 := by
  have h := ((contDiffAt_radialScale hqs hq (coreDistSq_nonneg y)).differentiableAt
    (by simp)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_coreDistSq y)
  rw [show scale q = radialScale q ∘ coreDistSq from rfl, h.fderiv]
  simp [scaleDeriv]
  ring

theorem contDiff_scaleDeriv (i : Fin 3) : ContDiff ℝ ∞ (scaleDeriv q i) := by
  have h1 : ∀ σ, 0 ≤ σ → ContDiffAt ℝ ∞ (deriv (radialScale q)) σ := fun σ hσ =>
    ((contDiffAt_radialScale hqs hq hσ).fderiv_right (by simp)).clm_apply contDiffAt_const
  refine (contDiff_const.mul ?_).mul
    (contDiff_iff_contDiffAt.2 fun y => (h1 _ (coreDistSq_nonneg y)).comp y
      contDiff_coreDistSq.contDiffAt)
  split_ifs
  exacts [contDiff_const, contDiff_apply ℝ ℝ i]

theorem contDiff_frameField (i : Fin 3) : ContDiff ℝ ∞ (frameField q s i) := by
  rcases eq_or_ne i 0 with rfl | h
  · exact contDiff_pi.2 fun j => by fin_cases j <;> simp [frameField] <;> fun_prop
  · rw [show frameField q s i = fun y => scale q y • Pi.single i 1 from
      funext fun y => by simp [frameField, h]]
    exact (contDiff_scale hqs hq).smul contDiff_const

omit hqs hq in
/-- A combination of the three fields. -/
theorem sum_smul_frameField (y c : Fin 3 → ℝ) :
    ∑ k, c k • frameField q s k y = ![c 0, c 0 * (s * y 2) + c 1 * scale q y,
      -(c 0 * (s * y 1)) + c 2 * scale q y] := by
  funext j
  fin_cases j <;> simp [Fin.sum_univ_three, frameField]

/-- The fields form a frame. -/
theorem isLocalFrameOn_torusFrame :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ (torusFrame q s) univ := by
  refine ⟨fun {y} _ => ?_, fun {y} _ => ?_, fun i => ?_⟩
  · show LinearIndependent ℝ fun i => frameField q s i y
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have hg := (scale_pos hq y).ne'
    have h := (sum_smul_frameField y c).symm.trans hc
    have h0 : c 0 = 0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [h0, hg] at h1 h2
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  · show ⊤ ≤ Submodule.span ℝ (range fun i => frameField q s i y)
    rintro v -
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨![v 0, (v 1 - v 0 * (s * y 2)) / scale q y, (v 2 + v 0 * (s * y 1)) / scale q y], ?_⟩
    refine (sum_smul_frameField y _).trans ?_
    have hg := (scale_pos hq y).ne'
    funext j
    fin_cases j <;> simp [hg]
  · rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact (contDiff_frameField hqs hq i).contDiffOn

/-- The coefficients of a vector in the frame. -/
theorem coeff_torusFrame (y v : Fin 3 → ℝ) (j : Fin 3) :
    (isLocalFrameOn_torusFrame (s := s) hqs hq).coeff j y v =
      ![v 0, (v 1 - v 0 * (s * y 2)) / scale q y, (v 2 + v 0 * (s * y 1)) / scale q y] j := by
  set c : Fin 3 → ℝ :=
    ![v 0, (v 1 - v 0 * (s * y 2)) / scale q y, (v 2 + v 0 * (s * y 1)) / scale q y]
  have hg := (scale_pos hq y).ne'
  have h : v = ∑ k, c k • frameField q s k y := by
    rw [sum_smul_frameField]
    funext i
    fin_cases i <;> simp [c, hg]
  have h2 := IsLocalFrameOn.coeff_sum_smul (isLocalFrameOn_torusFrame (s := s) hqs hq)
    (mem_univ y) c j
  change (isLocalFrameOn_torusFrame (s := s) hqs hq).coeff j y (∑ k, c k • frameField q s k y) =
    c j at h2
  exact (congrArg _ h).trans h2

/-- The derivatives of the fields. -/
theorem fderiv_frameField (i : Fin 3) (y v : Fin 3 → ℝ) :
    fderiv ℝ (frameField q s i) y v =
      if i = 0 then ![0, s * v 2, -(s * v 1)]
      else (scaleDeriv q 1 y * v 1 + scaleDeriv q 2 y * v 2) • Pi.single i 1 := by
  split_ifs with h
  · subst h
    let L : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ![0, s • ContinuousLinearMap.proj 2, -(s • ContinuousLinearMap.proj 1)]
    have h1 : HasFDerivAt (frameField q s 0) (ContinuousLinearMap.pi L) y := by
      refine hasFDerivAt_pi.2 fun j => ?_
      fin_cases j
      · exact hasFDerivAt_const _ _
      · exact (hasFDerivAt_apply 2 y).const_mul s
      · exact ((hasFDerivAt_apply 1 y).const_mul s).neg
    rw [h1.fderiv]
    funext j
    fin_cases j <;> simp [L]
  · rw [show frameField q s i = fun z => scale q z • Pi.single i 1 from
      funext fun z => by simp [frameField, h],
      (((contDiff_scale hqs hq).differentiable (by simp) y).hasFDerivAt.smul_const
      (Pi.single i 1 : Fin 3 → ℝ)).fderiv]
    simp [fderiv_scale hqs hq]

/-- **The structure functions**: `[e 0, e 1] = s e 2`, `[e 0, e 2] = -s e 1` and
`[e 1, e 2] = g₁ e 2 - g₂ e 1`. -/
theorem structureFunction_torusFrame (i j k : Fin 3) (y : Fin 3 → ℝ) :
    structureFunction (isLocalFrameOn_torusFrame (s := s) hqs hq) i j k y =
      (![![![0, 0, 0], ![0, 0, s], ![0, -s, 0]],
        ![![0, 0, -s], ![0, 0, 0], ![0, -scaleDeriv q 2 y, scaleDeriv q 1 y]],
        ![![0, s, 0], ![0, scaleDeriv q 2 y, -scaleDeriv q 1 y], ![0, 0, 0]]] i) j k := by
  have hb : (VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (torusFrame q s i) (torusFrame q s j) y :
      Fin 3 → ℝ) = fderiv ℝ (frameField q s j) y (frameField q s i y) -
        fderiv ℝ (frameField q s i) y (frameField q s j y) := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (frameField q s i) (frameField q s j) univ y = _
    rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
  have hg := (scale_pos hq y).ne'
  refine Eq.trans (congrArg ((isLocalFrameOn_torusFrame (s := s) hqs hq).coeff k y) hb) ?_
  rw [coeff_torusFrame hqs hq]
  simp only [fderiv_frameField hqs hq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [frameField, scaleDeriv, hg] <;> field_simp <;> ring

end SeibergWitten.SolidTorus

end
