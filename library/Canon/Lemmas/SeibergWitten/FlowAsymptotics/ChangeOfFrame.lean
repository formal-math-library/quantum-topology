/-
The Chern-Simons-Dirac functional of a connection in two frames.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.SeibergWitten.FrameTransport.Pointwise

/-!
# The functional of a connection in another frame

At a pair without spinor, the Chern-Simons-Dirac functional is the integral of a three-form: the
product of the one-form with the sum of two curvatures. So it does not depend on the frame, if the
two fields have the same direction.

## Main results

* `SeibergWitten.FlowAsymptotics.starCurvature_mulVec`: the curvature in another frame.
* `SeibergWitten.FlowAsymptotics.frameRatio_mul_functionalDensity_mulVec`: the density of the
  functional in another frame.
* `SeibergWitten.FlowAsymptotics.chernSimonsDirac_mulVec`: the functional in another frame.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {a : Y → Fin 3 → ℝ}

include he' in
/-- The components of a smooth one-form in another frame are smooth. -/
theorem contMDiff_mulVec (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => frameMatrix he e' y *ᵥ a y := by
  refine contMDiff_pi_space.2 fun j => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact contMDiff_finsetSum fun l _ =>
    (contMDiff_frameMatrix he he' j l).mul (contMDiff_pi_space.1 ha l)

include he' in
/-- The derivatives of the components of a one-form in another frame. -/
theorem frameDeriv_mulVec (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (i j : Fin 3) (y : Y) :
    frameDeriv e' i (fun z => (frameMatrix he e' z *ᵥ a z) j) y =
      ∑ l, (frameDeriv e' i (fun z => frameMatrix he e' z j l) y * a y l +
        frameMatrix he e' y j l *
          ∑ k, frameMatrix he e' y i k * frameDeriv e k (fun z => a z l) y) := by
  have hA (j l : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => frameMatrix he e' z j l) y :=
    (contMDiff_frameMatrix he he' j l).mdifferentiableAt (by simp)
  have ha' (l : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => a z l) y :=
    (contMDiff_pi_space.1 ha l).mdifferentiableAt (by simp)
  refine (frameDeriv_finsetSum e' i Finset.univ
    (f := fun l z => frameMatrix he e' z j l * a z l) fun l _ => (hA j l).mul (ha' l)).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [frameDeriv_fun_mul e' i (hA j l) (ha' l),
    frameDeriv_eq_sum_frameMatrix_smul he e' i (fun z => a z l), add_comm]
  simp

/-- **The curvature in another frame.** -/
theorem starCurvature_mulVec (h : direction he' u' = direction he u)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (y : Y) (k : Fin 3) :
    starCurvature he' u' (fun y => frameMatrix he e' y *ᵥ a y) y k =
      ∑ i, ∑ l, frameMatrix he e' y (k + 1) i * frameMatrix he e' y (k + 2) l *
        curvature he u y (a y) (fun i j => frameDeriv e i (fun z => a z j) y) i l := by
  refine Eq.trans ?_ (curvature_transportJet he he' h y (a y)
    (fun i j => frameDeriv e i (fun z => a z j) y) (k + 1) (k + 2))
  simp only [starCurvature, frameDeriv_mulVec he he' ha]
  rfl

/-- The density of the functional at a pair without spinor in another frame. -/
theorem frameRatio_mul_functionalDensity_mulVec (h : direction he' u' = direction he u)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {y : Y} (hdet : 0 < (frameMatrix he e' y).det) :
    frameRatio he e' y * functionalDensity he' u' (fun y => frameMatrix he e' y *ᵥ a y, 0) y =
      functionalDensity he u (a, 0) y := by
  let β (i j : Fin 3) : ℝ :=
    curvature he u y (a y) (fun i j => frameDeriv e i (fun z => a z j) y) i j +
      curvature he u y 0 (fun i j => frameDeriv e i (fun _ => 0) y) i j
  have hβ (i j : Fin 3) : β j i = -β i j := by
    simp only [β, neg_add]
    exact congrArg₂ (· + ·) (curvature_swap ..) (curvature_swap ..)
  have h1 (k : Fin 3) : starCurvature he' u' (fun y => frameMatrix he e' y *ᵥ a y) y k +
      starCurvature he' u' 0 y k = ∑ i, ∑ j, frameMatrix he e' y (k + 1) i *
        frameMatrix he e' y (k + 2) j * β i j := by
    have h0 := starCurvature_mulVec he he' h (contMDiff_const (c := (0 : Fin 3 → ℝ))) y k
    simp only [Matrix.mulVec_zero] at h0
    simp only [β, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (starCurvature_mulVec he he' h ha y k) h0
  have h2 := sum_mul_twoForm (frameMatrix he e' y) hβ
  have h3 : ∑ k, (frameMatrix he e' y *ᵥ a y) k * ∑ i, ∑ j, frameMatrix he e' y (k + 1) i *
      frameMatrix he e' y (k + 2) j * β i j =
        (frameMatrix he e' y).det * ∑ l, a y l * β (l + 1) (l + 2) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, ← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [functionalDensity, h1, h3, Pi.zero_apply, inner_zero_left, mul_zero, zero_add,
    frameRatio, abs_of_pos hdet]
  rw [mul_left_comm, inv_mul_cancel_left₀ hdet.ne']
  rfl

/-- **The functional at a pair without spinor does not depend on the frame.** -/
theorem chernSimonsDirac_mulVec [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} (e e' : InstantonFloer.Closed.OrientedFrame o)
    {u u' : (x : Y) → TangentSpace (𝓡 3) x} (h : direction e'.isFrame u' = direction e.isFrame u)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    chernSimonsDirac e'.isFrame u' (fun y => frameMatrix e.isFrame e'.toFun y *ᵥ a y, 0) =
      chernSimonsDirac e.isFrame u (a, 0) := by
  rw [chernSimonsDirac_eq _ _ ⟨contMDiff_mulVec e.isFrame e'.isFrame ha, contMDiff_const⟩,
    chernSimonsDirac_eq _ _ ⟨ha, contMDiff_const⟩,
    integral_frameVolume_eq_integral_frameRatio_smul e.isFrame e'.isFrame]
  exact integral_congr_ae (ae_of_all _ fun y => frameRatio_mul_functionalDensity_mulVec _ _ h ha
    (FarTopology.InstantonClosed.det_transition_pos e e' y))

end SeibergWitten.FlowAsymptotics
