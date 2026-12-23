/-
The scalar curvature of the metric of a frame, and the remainder of the Weitzenböck formula.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ScalarCurvature

/-!
# The scalar curvature of the metric of a frame

On a three-manifold with a frame the curvature tensor of the metric for which the frame is
orthonormal is written with the Levi-Civita coefficients.  The trace of the curvature of the spin
connection is minus a quarter of the scalar curvature.

## Main definitions and results

* `SeibergWitten.frameRiemannCoeff`: the components of the curvature tensor.
* `SeibergWitten.frameScalarCurvature`: the scalar curvature.
* `SeibergWitten.four_mul_quarterScalar`: four times `SeibergWitten.quarterScalar` is the scalar
  curvature.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The component `g (R (e i, e j) (e k), e l)` of the curvature tensor
`R (X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` of the metric `g` for which the frame `e` is orthonormal,
written with the Levi-Civita coefficients `g (∇_{e i} e j, e k)` and the structure functions. -/
def frameRiemannCoeff (he : IsLocalFrameOn I E ∞ e univ) (i j k l : Fin 3) (x : M) : ℝ :=
  frameDeriv e i (frameLeviCivitaCoeff he j k l) x
    - frameDeriv e j (frameLeviCivitaCoeff he i k l) x
    + ∑ m, (frameLeviCivitaCoeff he j k m x * frameLeviCivitaCoeff he i m l x
      - frameLeviCivitaCoeff he i k m x * frameLeviCivitaCoeff he j m l x
      - structureFunction he i j m x * frameLeviCivitaCoeff he m k l x)

/-- The scalar curvature of the metric for which the frame `e` is orthonormal: the sum over `i` and
`j` of `g (R (e i, e j) (e j), e i)`, positive on spheres. -/
def frameScalarCurvature (he : IsLocalFrameOn I E ∞ e univ) (x : M) : ℝ :=
  ∑ i, ∑ j, frameRiemannCoeff he i j j i x

variable [FiniteDimensional ℝ E]

/-- **Minus the trace of the curvature of the spin connection is a quarter of the scalar
curvature.** -/
theorem four_mul_quarterScalar (he : IsLocalFrameOn I E ∞ e univ) (x : M) :
    4 * quarterScalar he x = frameScalarCurvature he x := by
  have hω : ∀ i j k, frameLeviCivitaCoeff he i j k = fun y => -frameLeviCivitaCoeff he i k j y :=
    fun i j k => funext fun y => by
      simp only [frameLeviCivitaCoeff]
      rw [structureFunction_swap he i k j, structureFunction_swap he k j i,
        structureFunction_swap he j i k]
      ring
  have hd : ∀ i j k l, frameDeriv e i (frameLeviCivitaCoeff he j k l) x =
      -frameDeriv e i (frameLeviCivitaCoeff he j l k) x := fun i j k l => by
    rw [hω j k l]
    unfold frameDeriv
    rw [show (fun y => -frameLeviCivitaCoeff he j l k y) = -frameLeviCivitaCoeff he j l k from rfl,
      mfderiv_neg]
    rfl
  have hre : ∀ j y, (spinCoeff he j y).re = 0 := fun j y => rfl
  have hI : ∀ j y, (spinCoeff he j y).imI = frameLeviCivitaCoeff he j 1 2 y := fun j y => rfl
  have hJ : ∀ j y, (spinCoeff he j y).imJ = frameLeviCivitaCoeff he j 2 0 y := fun j y => rfl
  have hK : ∀ j y, (spinCoeff he j y).imK = frameLeviCivitaCoeff he j 0 1 y := fun j y => rfl
  have hk : ∀ k j y, ⟪imQ (Pi.single k 1), spinCoeff he j y⟫ =
      frameLeviCivitaCoeff he j (k + 1) (k + 2) y := fun k j y => by
    rw [Quaternion.inner_def]
    fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hre, hI, hJ, hK]
  have hS : ∀ i j k, ⟪imQ (Pi.single k 1), frameDeriv e i (spinCoeff he j) x⟫ =
      frameDeriv e i (frameLeviCivitaCoeff he j (k + 1) (k + 2)) x := fun i j k => by
    have h := frameDeriv_clm_apply e i (innerSL ℝ (imQ (Pi.single k 1)))
      ((contMDiff_spinCoeff (he := he) j).mdifferentiableAt (x := x) (by simp))
    exact h.symm.trans (congrArg (fun f => frameDeriv e i f x) (funext fun y => hk k j y))
  have h0 : ∀ i j, frameLeviCivitaCoeff he i j j x = 0 := fun i j => by
    have h : frameLeviCivitaCoeff he i j j x = -frameLeviCivitaCoeff he i j j x :=
      congrFun (hω i j j) x
    linarith
  have h1 : ∀ i j k, frameLeviCivitaCoeff he i j k x = -frameLeviCivitaCoeff he i k j x :=
    fun i j k => congrFun (hω i j k) x
  have hs : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => structureFunction_swap he i j k x
  have hs0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hs i i k]
  have hd0 : ∀ i j k, frameDeriv e i (frameLeviCivitaCoeff he j k k) x = 0 := fun i j k => by
    linarith [hd i j k k]
  have hc : ∀ k : Fin 3, ⟪imQ (Pi.single k 1), spinCurvature he k x⟫ =
      (1 / 2) * (frameDeriv e (k + 1) (frameLeviCivitaCoeff he (k + 2) (k + 1) (k + 2)) x
        - frameDeriv e (k + 2) (frameLeviCivitaCoeff he (k + 1) (k + 1) (k + 2)) x
        - ∑ m, structureFunction he (k + 1) (k + 2) m x *
          frameLeviCivitaCoeff he m (k + 1) (k + 2) x)
      + (1 / 2) * (frameLeviCivitaCoeff he (k + 1) (k + 2) k x
          * frameLeviCivitaCoeff he (k + 2) k (k + 1) x
        - frameLeviCivitaCoeff he (k + 1) k (k + 1) x
          * frameLeviCivitaCoeff he (k + 2) (k + 2) k x) :=
    fun k => by
      have hm : ∀ a b, ⟪imQ (Pi.single k 1), spinCoeff he a x * spinCoeff he b x⟫ -
          ⟪imQ (Pi.single k 1), spinCoeff he b x * spinCoeff he a x⟫ =
          2 * (frameLeviCivitaCoeff he a (k + 2) k x * frameLeviCivitaCoeff he b k (k + 1) x
            - frameLeviCivitaCoeff he a k (k + 1) x * frameLeviCivitaCoeff he b (k + 2) k x) :=
        fun a b => by
          rw [Quaternion.inner_def, Quaternion.inner_def]
          fin_cases k <;>
            simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, hre, hI, hJ, hK] <;> ring
      simp only [spinCurvature, leftCurvature, inner_add_right, inner_sub_right, inner_smul_right,
        inner_sum, hS, hk, hm]
      ring
  simp only [quarterScalar, hc, frameScalarCurvature, frameRiemannCoeff, Fin.sum_univ_three]
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [zero_add, e11, e12, e21, e22, h0, hs0, hd0, h1 _ 1 0, h1 _ 2 0, h1 _ 2 1, hs 1 0,
    hs 2 0, hs 2 1, hd _ _ 1 0, hd _ _ 2 0, hd _ _ 2 1]
  ring

end SeibergWitten

end
