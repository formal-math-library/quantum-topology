/-
The change of the functional at a harmonic spinor along a path of metrics.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.MonopoleFloer.Levels.Slow
import Canon.Lemmas.MonopoleFloer.Levels.TimeDerivative
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.LargeField.Divergence

/-!
# The functional at a harmonic spinor

The frames of a path of data stand for the metrics, and the perturbations are the curls of one-forms
`l`.  At a pair whose spinor solves the Dirac equation, the derivative of the perturbed functional
in the time depends only on the changes of the metric and of the one-forms `l`, and not on the
rotation of the frames.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.hasDerivAt_value_of_diracOperator_eq_zero`: the derivative.
* `FurtherProofs.MonopoleKnot.DataPath.hasDerivAt_value_of_diracOperator_eq_zero_or`: it is enough
  that the spinor solves the equation where the frames change.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {f : ℝ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ) {t : ℝ}

/-- The velocity of a path of frames at the time `t`, in the frame at this time. -/
def frameSpeed (t : ℝ) (i j : Fin 3) (y : Y) : ℝ :=
  deriv (fun s => frameMatrix (hf t) (f s) y i j) t

variable {hf} (hA : ∀ i j, IsSmoothFunctionFamily fun s y => frameMatrix (hf t) (f s) y i j)

include hA in
/-- The derivative of the structure functions of a path of frames. -/
private theorem hasDerivAt_structureFunction (i j n : Fin 3) (y : Y) :
    HasDerivAt (fun s => structureFunction (hf s) i j n y)
      (∑ k, frameSpeed hf t i k y * structureFunction (hf t) k j n y +
        ∑ k, frameSpeed hf t j k y * structureFunction (hf t) i k n y -
        ∑ m, structureFunction (hf t) i j m y * frameSpeed hf t m n y +
        frameDeriv (f t) i (frameSpeed hf t j n) y - frameDeriv (f t) j (frameSpeed hf t i n) y)
      t := by
  have hB (i j : Fin 3) : HasDerivAt (fun s => frameMatrix (hf t) (f s) y i j)
      (frameSpeed hf t i j y) t := ((hA i j).differentiableAt y t).hasDerivAt
  have hE : LargeField.IsFrameFamily f := ⟨f t, hf t, hA⟩
  have hc (m : Fin 3) := ((hE.structureFunction hf i j m).differentiableAt y t).hasDerivAt
  have hd (i j n : Fin 3) : HasDerivAt
      (fun s => frameDeriv (f s) i (fun y => frameMatrix (hf t) (f s) y j n) y)
      (frameDeriv (f t) i (frameSpeed hf t j n) y) t := by
    have h1 (k : Fin 3) : HasDerivAt
        (fun s => frameDeriv (f t) k (fun y => frameMatrix (hf t) (f s) y j n) y)
        (frameDeriv (f t) k (frameSpeed hf t j n) y) t := by
      have h2 := (((hA j n).frameDeriv (hf t) k).differentiableAt y t).hasDerivAt
      rwa [deriv_frameDeriv (hA j n)] at h2
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hB i k).fun_mul (h1 k)).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · exact frameDeriv_eq_sum_frameMatrix_smul (hf t) (f s) i _ y
    · simp [frameMatrix_self, Matrix.one_apply, frameDeriv_fun_const]
  have hL := HasDerivAt.fun_sum (u := Finset.univ) fun m _ => (hc m).fun_mul (hB m n)
  have hR := (((HasDerivAt.fun_sum (u := Finset.univ) fun k _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun l _ => (((hB i k).fun_mul (hB j l)).mul_const
      (structureFunction (hf t) k l n y))).add (hd i j n)).sub (hd j i n))
  have h := hL.unique (hR.congr_of_eventuallyEq (.of_forall fun s =>
    sum_structureFunction_mul_frameMatrix (hf t) (hf s) i j n y))
  refine (hc n).congr_deriv ?_
  simp [frameMatrix_self, Matrix.one_apply, Finset.sum_add_distrib, add_mul] at h
  linarith

variable (hf) in
/-- The rotation of a path of frames at the time `t`, doubled. -/
def frameTurn (t : ℝ) (k : Fin 3) (y : Y) : ℝ :=
  frameSpeed hf t (k + 1) (k + 2) y - frameSpeed hf t (k + 2) (k + 1) y

include hA in
theorem contMDiff_frameTurn (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (frameTurn hf t k) :=
  ((hA _ _).deriv.contMDiff t).sub ((hA _ _).deriv.contMDiff t)

include hA in
/-- The derivative of the term of order zero in the Dirac operators of a path of frames. -/
private theorem hasDerivAt_re_spinCoeff (y : Y) :
    HasDerivAt (fun s => (∑ i, imQ (Pi.single i 1) * (spinCoeff (hf s) i y -
      ∑ j, frameMatrix (hf t) (f s) y i j • spinCoeff (hf t) j y)).re)
      (-(1 / 2) * ∑ k, (frameDeriv (f t) k (frameTurn hf t k) y +
        frameDivergence (hf t) k y * frameTurn hf t k y)) t := by
  have hB (i j : Fin 3) : HasDerivAt (fun s => frameMatrix (hf t) (f s) y i j)
      (frameSpeed hf t i j y) t := ((hA i j).differentiableAt y t).hasDerivAt
  have h1 := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_structureFunction hA i (i + 1) (i + 2) y).const_mul (-(1 / 2))).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ)
        fun j _ => (hB i j).mul_const (frameLeviCivitaCoeff (hf t) j (i + 1) (i + 2) y))
  refine (h1.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · have hI (s : ℝ) (i : Fin 3) :
        (spinCoeff (hf s) i y).imI = frameLeviCivitaCoeff (hf s) i 1 2 y := rfl
    have hJ (s : ℝ) (i : Fin 3) :
        (spinCoeff (hf s) i y).imJ = frameLeviCivitaCoeff (hf s) i 2 0 y := rfl
    have hK (s : ℝ) (i : Fin 3) :
        (spinCoeff (hf s) i y).imK = frameLeviCivitaCoeff (hf s) i 0 1 y := rfl
    simp [Fin.sum_univ_three, Quaternion.re_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hI, hJ, hK,
      frameLeviCivitaCoeff]
    ring
  · have h2 (k : Fin 3) : frameDeriv (f t) k (frameTurn hf t k) y =
        frameDeriv (f t) k (frameSpeed hf t (k + 1) (k + 2)) y -
          frameDeriv (f t) k (frameSpeed hf t (k + 2) (k + 1)) y :=
      congrFun (congrFun (pathDeriv_sub (e := f t) (hA _ _).deriv (hA _ _).deriv (some k)) t) y
    have h3 := Manifold.structureFunction_swap (hf t) 1 0 (x := y)
    have h4 := Manifold.structureFunction_swap (hf t) 2 0 (x := y)
    have h5 := Manifold.structureFunction_swap (hf t) 2 1 (x := y)
    have h6 (i k : Fin 3) : structureFunction (hf t) i i k y = 0 :=
      self_eq_neg.1 (Manifold.structureFunction_swap (hf t) i i k y)
    simp [h2, h3, h4, h5, h6, Fin.sum_univ_three, frameTurn, frameDivergence, frameLeviCivitaCoeff]
    ring

end

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

/-- The product of a one-form with the exterior derivative of another one, in two frames. -/
theorem frameRatio_mul_sum_frameCurl {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (a : Fin 3 → ℝ) {y : Y}
    (hdet : 0 < (frameMatrix he e' y).det) :
    frameRatio he e' y * ∑ k, frameCurl he' (fun i y => (frameMatrix he e' y *ᵥ b y) i) k y *
      (frameMatrix he e' y *ᵥ a) k = ∑ k, a k * frameCurl he (fun i y => b y i) k y := by
  have h0 {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) : direction he 0 = 0 :=
    funext fun y => by simp [direction]
  let β : Fin 3 → Fin 3 → ℝ := curvature he 0 y (b y) fun i j => frameDeriv e i (fun y => b y j) y
  have h1 {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (b : Y → Fin 3 → ℝ)
      (k : Fin 3) : starCurvature he 0 b y k = frameCurl he (fun i y => b y i) k y := by
    simp [starCurvature, curvature, h0, frameCurl]
  have h2 := FlowAsymptotics.starCurvature_mulVec he he' ((h0 he').trans (h0 he).symm) hb y
  have h3 := sum_mul_twoForm (frameMatrix he e' y) (β := β) fun i j => curvature_swap ..
  have h4 : ∑ k, (∑ i, ∑ j, frameMatrix he e' y (k + 1) i * frameMatrix he e' y (k + 2) j * β i j) *
      (frameMatrix he e' y *ᵥ a) k =
        (frameMatrix he e' y).det * ∑ l, a l * β (l + 1) (l + 2) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum (s := Finset.univ) (f := fun l => _ * a l)]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, ← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [← h1, h2]
  rw [frameRatio, abs_of_pos hdet]
  exact (congrArg _ h4).trans (inv_mul_cancel_left₀ hdet.ne' _)

/-- A consequence of the Dirac equation. -/
private theorem mul_sub_mul_of_sum_eq_zero {V : Fin 3 → ℍ[ℝ]}
    (h : ∑ i, imQ (Pi.single i 1) * V i = 0) (k : Fin 3) :
    imQ (Pi.single (k + 1) 1) * V (k + 2) - imQ (Pi.single (k + 2) 1) * V (k + 1) = -V k := by
  have h1 := Quaternion.ext_iff.1 h
  simp [Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1
  obtain ⟨h1, h2, h3, h4⟩ := h1
  fin_cases k <;> ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith

variable {f : ℝ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ) {t : ℝ}
  (hA : ∀ i j, IsSmoothFunctionFamily fun s y => frameMatrix (hf t) (f s) y i j)
  (hdet : ∀ s y, 0 < (frameMatrix (hf t) (f s) y).det)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (hf t) u))
  (hn : ∀ y, direction (hf t) u y ⬝ᵥ direction (hf t) u y = 1) {m b : ℝ → Y → Fin 3 → ℝ}
  (hm : IsSmoothFunctionFamily m)
  (hb : ∀ s k y, frameCurl (hf s) (fun i y => (frameMatrix (hf t) (f s) y *ᵥ m s y) i) k y =
    b s y k)
  {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)

include hA hdet hu hn hm hb hx in
/-- The derivative of the density of the functional where the spinor is harmonic. -/
theorem hasDerivAt_functionalChange {y : Y}
    (hD : diracOperator (hf t) u x.1 x.2 y = 0 ∨ ∀ᶠ z in 𝓝 y, ∀ s k, f s k z = f t k z) :
    HasDerivAt (fun s => functionalChange (hf t) (hf s) u (b s) x y)
      (1 / 4 * ∑ k, x.1 y k * frameCurl (hf t) (fun k y => deriv (fun s => m s y k) t) k y -
        1 / 2 * (∑ j, ∑ k, (frameSpeed hf t j k y + frameSpeed hf t k j y) / 2 *
          ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (hf t) u y (x.1 y) (x.2 y)
            (fun i => frameDeriv (f t) i x.2 y) j⟫) +
        1 / 8 * ∑ k, (frameDeriv (f t) k (fun y => frameTurn hf t k y * ‖x.2 y‖ ^ 2) y +
          frameDivergence (hf t) k y * (frameTurn hf t k y * ‖x.2 y‖ ^ 2))) t := by
  set V := spinorDeriv (hf t) u y (x.1 y) (x.2 y) fun i => frameDeriv (f t) i x.2 y
  -- the one-forms
  have h1 (s : ℝ) : frameRatio (hf t) (f s) y * ∑ k, b s y k *
      (frameMatrix (hf t) (f s) y *ᵥ x.1 y) k =
        ∑ k, x.1 y k * frameCurl (hf t) (fun i y => m s y i) k y := by
    simpa only [hb] using frameRatio_mul_sum_frameCurl (hf t) (hf s) (hm.contMDiff s) (x.1 y)
      (hdet s y)
  have h2 (k : Fin 3) : HasDerivAt (fun s => frameCurl (hf t) (fun i y => m s y i) k y)
      (frameCurl (hf t) (fun k y => deriv (fun s => m s y k) t) k y) t := by
    have h := ((LargeField.isSmoothFunctionFamily_starCurvature hu hm k).differentiableAt y
      t).hasDerivAt
    rw [LargeField.deriv_starCurvature hm] at h
    exact (h.add_const (areaComponent (f t) (direction (hf t) u) (k + 1) (k + 2)
      y)).congr_of_eventuallyEq (.of_forall fun s => (sub_add_cancel _ _).symm)
  have h3 := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (h2 k).const_mul (x.1 y k)).const_mul (1 / 4)
  -- the spinors
  have hB (i j : Fin 3) : HasDerivAt (fun s => frameMatrix (hf t) (f s) y i j)
      (frameSpeed hf t i j y) t := ((hA i j).differentiableAt y t).hasDerivAt
  have hr : IsSmoothFunctionFamily fun s y => frameRatio (hf t) (f s) y :=
    contMDiff_frameRatio_family (hf t) hdet hA
  have h4 := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun j _ => (hB i j).mul_const
      ⟪x.2 y, imQ (Pi.single i 1) * V j⟫).const_mul (-(1 / 2))).fun_sub
        (((hasDerivAt_re_spinCoeff hA y).mul_const (‖x.2 y‖ ^ 2)).const_mul (1 / 4))
  have h5 := ((hr.differentiableAt y t).hasDerivAt.fun_mul h4).fun_add h3
  refine (h5.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [functionalChange, ← h1]
    ring
  rcases hD with h6 | h6
  swap
  · -- the frames do not move near `y`
    have h7 : ∀ᶠ z in 𝓝 y, ∀ s, frameMatrix (hf t) (f s) z = 1 := h6.mono fun z hz s => by
      rw [← frameMatrix_self (hf t)]
      exact Matrix.ext fun i j => congrArg ((hf t).coeff j z) (hz s i)
    have h8 : ∀ᶠ z in 𝓝 y, ∀ i j, frameSpeed hf t i j z = 0 := h7.mono fun z hz i j => by
      simp [frameSpeed, hz]
    have h9 (k : Fin 3) : frameTurn hf t k =ᶠ[𝓝 y] fun _ => 0 := h8.mono fun z hz => by
      simp [frameTurn, hz]
    have h10 (k : Fin 3) : (fun y => frameTurn hf t k y * ‖x.2 y‖ ^ 2) =ᶠ[𝓝 y] fun _ => 0 :=
      (h9 k).mono fun z hz => by simp [hz]
    have h11 {g : Y → ℝ} (hg : g =ᶠ[𝓝 y] 0) (k : Fin 3) : frameDeriv (f t) k g y = 0 :=
      (frameDeriv_eq_of_eventuallyEq hg k).trans (frameDeriv_fun_const (f t) k 0 y)
    simp [frameRatio, h7.self_of_nhds, h8.self_of_nhds, (h9 _).self_of_nhds, h11 (h9 _),
      h11 (h10 _)]
  replace h6 : ∑ i, imQ (Pi.single i 1) * V i = 0 := neg_eq_zero.1 h6
  have h7 (k : Fin 3) : ⟪x.2 y, imQ (Pi.single (k + 1) 1) * V (k + 2)⟫ -
      ⟪x.2 y, imQ (Pi.single (k + 2) 1) * V (k + 1)⟫ = -⟪x.2 y, V k⟫ := by
    rw [← inner_sub_right, mul_sub_mul_of_sum_eq_zero h6, inner_neg_right]
  have h8 (k : Fin 3) : frameDeriv (f t) k (fun y => ‖x.2 y‖ ^ 2) y = 2 * ⟪x.2 y, V k⟫ := by
    have h := congrFun (congrFun (LargeField.pathDeriv_inner (a := fun _ => x.1) hu hn (some k)
      (LargeField.isSmoothFunctionFamily_const (P := ℝ) hx.2)
        (LargeField.isSmoothFunctionFamily_const hx.2)) 0) y
    rw [real_inner_comm, ← two_mul, LargeField.covariantPath_some] at h
    simp only [real_inner_self_eq_norm_sq] at h
    exact h
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ‖x.2 y‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp_contMDiff hx.2
  have h9 (k : Fin 3) : frameDeriv (f t) k (fun y => frameTurn hf t k y * ‖x.2 y‖ ^ 2) y =
      frameTurn hf t k y * (2 * ⟪x.2 y, V k⟫) +
        frameDeriv (f t) k (frameTurn hf t k) y * ‖x.2 y‖ ^ 2 := by
    rw [← h8]
    exact frameDeriv_fun_mul (f t) k ((contMDiff_frameTurn hA k).mdifferentiableAt (by simp))
      (hN.mdifferentiableAt (by simp))
  have h10 := congrArg (⟪x.2 y, ·⟫) h6
  simp only [inner_sum, inner_zero_right] at h10
  have h11 : frameRatio (hf t) (f t) y = 1 := by simp [frameRatio, frameMatrix_self]
  have h12 : ∑ i, ∑ j, frameMatrix (hf t) (f t) y i j * ⟪x.2 y, imQ (Pi.single i 1) * V j⟫ = 0 := by
    simpa [frameMatrix_self, Matrix.one_apply] using h10
  have h13 : ∑ i, imQ (Pi.single i 1) * (spinCoeff (hf t) i y -
      ∑ j, frameMatrix (hf t) (f t) y i j • spinCoeff (hf t) j y) = 0 := by
    simp [frameMatrix_self, Matrix.one_apply]
  rw [h11, h12, h13]
  simp only [h9, Finset.sum_add_distrib]
  have h14 := h7 0
  have h15 := h7 1
  have h16 := h7 2
  simp [Fin.sum_univ_three, frameTurn] at h14 h15 h16 ⊢
  linear_combination -(1 / 4) * (frameSpeed hf t 1 2 y - frameSpeed hf t 2 1 y) * h14 -
    1 / 4 * (frameSpeed hf t 2 0 y - frameSpeed hf t 0 2 y) * h15 -
    1 / 4 * (frameSpeed hf t 0 1 y - frameSpeed hf t 1 0 y) * h16

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

include hA hdet hu hn hm hb hx in
/-- The derivative of the functional at a harmonic spinor. -/
private theorem integral_deriv_functionalChange
    (hD : ∀ y, diracOperator (hf t) u x.1 x.2 y = 0 ∨ ∀ᶠ z in 𝓝 y, ∀ s k, f s k z = f t k z) :
    ∫ y, deriv (fun s => functionalChange (hf t) (hf s) u (b s) x y) t ∂frameVolume (f t) =
      1 / 4 * ∫ y, (fun k => deriv (fun s => m s y k) t) ⬝ᵥ
        (starCurvature (hf t) u x.1 y - starCurvature (hf t) u 0 y) ∂frameVolume (f t) -
      1 / 2 * ∫ y, ∑ j, ∑ k, (frameSpeed hf t j k y + frameSpeed hf t k j y) / 2 *
        ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (hf t) u y (x.1 y) (x.2 y)
          (fun i => frameDeriv (f t) i x.2 y) j⟫ ∂frameVolume (f t) := by
  have hm' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => deriv (fun s => m s y k) t :=
    contMDiff_pi_space.2 fun k => IsSmoothFunctionFamily.contMDiff (IsSmoothFunctionFamily.deriv
      (u := fun s y => m s y k) (contMDiff_pi_space.1 hm k)) t
  have h1 (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) 1 fun y => frameTurn hf t k y * ‖x.2 y‖ ^ 2 :=
    ((contMDiff_frameTurn hA k).mul ((contDiff_norm_sq ℝ).comp_contMDiff hx.2)).of_le (by simp)
  have h2 (k : Fin 3) := HasCompactSupport.of_compactSpace fun y => frameTurn hf t k y * ‖x.2 y‖ ^ 2
  have i1 : Integrable (fun y => ∑ k, x.1 y k *
      frameCurl (hf t) (fun k y => deriv (fun s => m s y k) t) k y) (frameVolume (f t)) :=
    integrable_frameVolume (hf t) (hx.1.continuous.dotProduct
      (FrameHodge.contMDiff_frameCurl_pi (hf t) hm').continuous)
  have i2 : Integrable (fun y => ∑ j, ∑ k, (frameSpeed hf t j k y + frameSpeed hf t k j y) / 2 *
      ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (hf t) u y (x.1 y) (x.2 y)
        (fun i => frameDeriv (f t) i x.2 y) j⟫) (frameVolume (f t)) := by
    refine integrable_frameVolume (hf t) (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => .mul ?_ (hx.2.continuous.inner (continuous_const.mul ?_)))
    · exact (((hA j k).deriv.contMDiff t).continuous.add
        ((hA k j).deriv.contMDiff t).continuous).div_const 2
    · exact (contMDiff_spinorDeriv_family (hf t) hu (P := ℝ) (z := fun _ => x)
        ⟨contMDiff_family_of_point hx.1, contMDiff_family_of_point hx.2⟩ j).continuous.comp
          (f := fun y : Y => ((0 : ℝ), y)) (by fun_prop)
  have i3 (k : Fin 3) := integrable_frameDeriv_add_frameDivergence_smul (hf t) k (h1 k) (h2 k)
  have h3 : ∫ y, ∑ k, (frameDeriv (f t) k (fun y => frameTurn hf t k y * ‖x.2 y‖ ^ 2) y +
      frameDivergence (hf t) k y * (frameTurn hf t k y * ‖x.2 y‖ ^ 2)) ∂frameVolume (f t) = 0 :=
    (integral_finsetSum _ fun k _ => i3 k).trans (Finset.sum_eq_zero fun k _ =>
      integral_frameDeriv_add_frameDivergence_smul (hf t) k (h1 k) (h2 k))
  have h4 (y : Y) (k : Fin 3) : starCurvature (hf t) u x.1 y k - starCurvature (hf t) u 0 y k =
      frameCurl (hf t) (fun i y => x.1 y i) k y := by
    simp [starCurvature, curvature, frameCurl, frameDeriv_fun_const]
  simp only [(hasDerivAt_functionalChange hf hA hdet hu hn hm hb hx (hD _)).deriv]
  refine (integral_add (by exact (i1.const_mul _).sub (i2.const_mul _))
    (by exact (integrable_finsetSum _ fun k _ => i3 k).const_mul _)).trans ?_
  rw [integral_const_mul, h3, mul_zero, add_zero, integral_sub (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul,
    FrameHodge.integral_sum_mul_frameCurl_comm (hf t) hx.1 hm']
  simp only [dotProduct, Pi.sub_apply, h4]

end

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

variable (P : DataPath Y) {l : ℝ → Y → Fin 3 → ℝ}
  (hl : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => l p.1 p.2)
  (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = P.form t y k) {t : ℝ}
  {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hl in
/-- A smooth path of one-forms in the frame at one time. -/
theorem isSmoothFunctionFamily_mulVec (t : ℝ) : IsSmoothFunctionFamily fun s y =>
    frameMatrix (P.isLocalFrameOn s) (P.frame t) y *ᵥ l s y := by
  refine contMDiff_pi_space.2 fun i => ?_
  have h (s : ℝ) (y : Y) : frameMatrix (P.isLocalFrameOn s) (P.frame t) y =
      (frameMatrix (P.isLocalFrameOn t) (P.frame s) y)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [P.frameMatrix_mul, frameMatrix_self]
  simp only [h]
  exact .sum (t := Finset.univ) fun j _ => (contMDiff_inv_frameMatrix_family (P.isLocalFrameOn t)
    P.isLocalFrameOn (P.contMDiff_frameMatrix t) i j).mul (contMDiff_pi_space.1 hl j)

include hl hdl hx

/-- **The derivative of the value** in the time, if the perturbations are the curls of the one-forms
`l`, and if the spinor is harmonic where the frames change. -/
theorem hasDerivAt_value_of_diracOperator_eq_zero_or
    (hD : ∀ y, diracOperator (P.isLocalFrameOn t) (P.datum t).field x.1 x.2 y = 0 ∨
      ∀ᶠ z in 𝓝 y, ∀ s k, P.frame s k z = P.frame t k z) (m : ℤ) :
    HasDerivAt (fun s => (P.datum s).value (P.transfer t s x) m)
      (1 / 4 * ∫ y, P.formSpeed l t y ⬝ᵥ
          (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
            starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) -
        1 / 2 * ∫ y, ∑ j, ∑ k, P.strain t y j k *
          ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (P.isLocalFrameOn t) (P.datum t).field y (x.1 y)
            (x.2 y) (fun i => frameDeriv (P.frame t) i x.2 y) j⟫ ∂frameVolume (P.frame t)) t := by
  borelize Y
  have hA (i j : Fin 3) : IsSmoothFunctionFamily fun s y =>
      frameMatrix (P.isLocalFrameOn t) (P.frame s) y i j := P.contMDiff_frameMatrix t i j
  have hu := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn (y : Y) := dotProduct_direction_self (P.isLocalFrameOn t) (P.datum t).field
    ((P.datum t).field_ne_zero y)
  -- the one-forms in the frame at the time `t`
  set M : ℝ → Y → Fin 3 → ℝ := fun s y => frameMatrix (P.isLocalFrameOn s) (P.frame t) y *ᵥ l s y
  have hM : IsSmoothFunctionFamily M := isSmoothFunctionFamily_mulVec P hl t
  have hMl (s : ℝ) (y : Y) : frameMatrix (P.isLocalFrameOn t) (P.frame s) y *ᵥ M s y = l s y := by
    rw [Matrix.mulVec_mulVec, P.frameMatrix_mul, frameMatrix_self, Matrix.one_mulVec]
  exact (hasDerivAt_value hx t t m).congr_deriv (integral_deriv_functionalChange P.isLocalFrameOn hA
    (P.det_frameMatrix_pos · t) hu hn hM (fun s k y => by simpa only [hMl] using hdl s k y) hx hD)

/-- **The derivative of the value at a harmonic spinor** in the time. -/
theorem hasDerivAt_value_of_diracOperator_eq_zero
    (hD : diracOperator (P.isLocalFrameOn t) (P.datum t).field x.1 x.2 = 0) (m : ℤ) :
    HasDerivAt (fun s => (P.datum s).value (P.transfer t s x) m)
      (1 / 4 * ∫ y, P.formSpeed l t y ⬝ᵥ
          (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
            starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) -
        1 / 2 * ∫ y, ∑ j, ∑ k, P.strain t y j k *
          ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (P.isLocalFrameOn t) (P.datum t).field y (x.1 y)
            (x.2 y) (fun i => frameDeriv (P.frame t) i x.2 y) j⟫ ∂frameVolume (P.frame t)) t :=
  hasDerivAt_value_of_diracOperator_eq_zero_or P hl hdl hx (fun y => .inl (congrFun hD y)) m

end DataPath

end FurtherProofs.MonopoleKnot
