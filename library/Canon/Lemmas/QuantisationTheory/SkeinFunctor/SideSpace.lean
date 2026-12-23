/-
A space for the arc of a handle in which both coordinates of the first disc are seen.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PoleDiscs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# An arc seen from the side

A map of the cylinder over the sphere to the half space keeps the two poles apart and is regular
along the arc over the first of them: there the disc fills the first and the last coordinate and
the height is the second.

## Main results

* `QuantisationTheory.SkeinFunctor.sideSpace`: the map.
* `QuantisationTheory.SkeinFunctor.mfderiv_sideArc`: the differential of the coordinates about the
  arc below the top.
-/

open BordismB FarTopology.RoundSphere FarTopology.PoleDiscs OpenPartialHomeomorph Set
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.SkeinFunctor

/-- The second coordinate across the axis less that along it, the height and the first coordinate
across the axis. -/
def sideSpace (t : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    EuclideanHalfSpace (2 + 1) :=
  ⟨!₂[x.1 2 - x.1 0 + 2, t, x.1 1], by
    show (0 : ℝ) ≤ x.1 2 - x.1 0 + 2
    nlinarith [sum_sq x, sq_nonneg (x.1 1), sq_nonneg (x.1 2 + 1), sq_nonneg (x.1 0 - 1)]⟩

/-- The coordinates about the arc in this space. -/
def sideArc (w : ℝ × ℂ) : EuclideanHalfSpace (2 + 1) :=
  if w.1 ≤ 1 then sideSpace w.1 (poleDisc pos w.2)
  else sideSpace (2 - w.1) (poleDisc neg (starRingEnd ℂ w.2))

/-- Below the top the differential along the arc takes `i` to the first coordinate, the height
to the second and `1` to the last. -/
theorem mfderiv_sideArc {t : ℝ} (ht : t < 1) (v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) sideArc (t, 0) v =
      (!₂[2 * v.2.im, v.1, 2 * v.2.re] : EuclideanSpace ℝ (Fin 3)) := by
  let f : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => polePoint pos (univUnitBall z)
  let g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun w =>
    !₂[f w.2 2 - f w.2 0 + 2, w.1, f w.2 1]
  have hev : (fun w => (sideArc w).1) =ᶠ[nhds (t, 0)] g := by
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds ht)] with w hw
    simp only [g, f, sideArc, if_pos hw.le]
    rfl
  have hf : HasFDerivAt f (fderiv ℝ (polePoint pos) 0) 0 := by
    have h1 : HasFDerivAt (polePoint pos) (fderiv ℝ (polePoint pos) 0) (univUnitBall (0 : ℂ)) := by
      rw [univUnitBall_apply_zero]
      exact ((contDiff_polePoint pos).differentiable (by simp) 0).hasFDerivAt
    exact (h1.comp (0 : ℂ) hasFDerivAt_univUnitBall_zero :).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hfi : ∀ i : Fin 3, HasFDerivAt (fun z => f z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (polePoint pos) 0)) 0 := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _ hf :)
  have hcomp : ∀ i : Fin 3, HasFDerivAt (fun w : ℝ × ℂ => f w.2 i)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (polePoint pos) 0)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, (0 : ℂ)) := fun i =>
    HasFDerivAt.comp (t, (0 : ℂ)) (g := fun z => f z i) (f := Prod.snd) (hfi i) hasFDerivAt_snd
  have hd : HasFDerivAt g (fderiv ℝ g (t, 0)) (t, 0) := by
    refine DifferentiableAt.hasFDerivAt (differentiableAt_euclidean.2 fun i => ?_)
    fin_cases i <;> simp [g]
    · exact (hcomp 2).differentiableAt.sub (hcomp 0).differentiableAt
    · exact (hcomp 1).differentiableAt
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) sideArc (t, 0) (fderiv ℝ g (t, 0)) := by
    have hd' := hd.congr_of_eventuallyEq hev
    refine ⟨(Topology.IsEmbedding.subtypeVal.continuousAt_iff).2 hd'.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq]
    simp [modelWithCornersEuclideanHalfSpace]
    exact hd'.hasFDerivWithinAt
  rw [hm.mfderiv]
  show fderiv ℝ g (t, 0) v = _
  refine PiLp.ext fun i => ?_
  rw [show fderiv ℝ g (t, 0) v i = fderiv ℝ (fun w => g w i) (t, 0) v from (DFunLike.congr_fun
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _ hd).fderiv v).symm]
  fin_cases i <;> simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceFinMk]
  · refine (DFunLike.congr_fun (((hcomp 2).sub (hcomp 0)).add_const 2).fderiv v).trans ?_
    simp [fderiv_polePoint, pos]
  · simp [fderiv_fst]
  · refine (DFunLike.congr_fun (hcomp 1).fderiv v).trans ?_
    simp [fderiv_polePoint]

end QuantisationTheory.SkeinFunctor

end
