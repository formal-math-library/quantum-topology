/-
A space for the arc of a handle between the poles of the round sphere.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PoleDiscs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The arc between the poles

A map of the cylinder over the sphere to the half space keeps the discs about the two poles apart;
along the arc over the first disc and back over the second the differential is computed.

## Main results

* `QuantisationTheory.SkeinFunctor.poleSpace`, `QuantisationTheory.SkeinFunctor.poleArc`: the map and
  the coordinates about the arc.
* `QuantisationTheory.SkeinFunctor.mfderiv_poleArc`: the differential along the arc.
-/

open BordismB FarTopology.RoundSphere FarTopology.PoleDiscs OpenPartialHomeomorph Set
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.SkeinFunctor

/-- A space of the arc between the poles: the distance from the second pole along the axis, the
height and the first coordinate across the axis. -/
def poleSpace (t : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    EuclideanHalfSpace (2 + 1) :=
  ⟨!₂[x.1 0 + 1, t, x.1 1], by
    show (0 : ℝ) ≤ x.1 0 + 1
    nlinarith [sum_sq x, sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 0 + 1)]⟩

/-- The coordinates about the arc through the discs about the two poles. -/
def poleArc (w : ℝ × ℂ) : EuclideanHalfSpace (2 + 1) :=
  if w.1 ≤ 1 then poleSpace w.1 (poleDisc pos w.2)
  else poleSpace (2 - w.1) (poleDisc neg (starRingEnd ℂ w.2))

/-- Along the arc over the two discs about the poles the height rises and then falls, and the
image of `1` under either disc points along the last coordinate. -/
theorem mfderiv_poleArc {t : ℝ} (ht : t ≠ 1) (v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) poleArc (t, 0) v =
      (!₂[0, (if t < 1 then v.1 else -v.1), 2 * v.2.re] : EuclideanSpace ℝ (Fin 3)) := by
  set χ := poleArc with hχ
  let σ : Sign := if t < 1 then pos else neg
  let k : ℂ →L[ℝ] ℂ := if t < 1 then ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE
  let f : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => polePoint σ (univUnitBall (k z))
  let g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun w =>
    !₂[f w.2 0 + 1, (if t < 1 then w.1 else 2 - w.1), f w.2 1]
  have hev : (fun w => (χ w).1) =ᶠ[nhds (t, 0)] g := by
    rcases lt_or_gt_of_ne ht with h | h
    · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with w hw
      simp only [hχ, g, f, σ, k, poleArc, if_pos h, if_pos hw.le]
      rfl
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with w hw
      simp only [hχ, g, f, σ, k, poleArc, if_neg (not_lt.2 h.le), if_neg (not_le.2 hw)]
      rfl
  have hf : HasFDerivAt f ((fderiv ℝ (polePoint σ) 0).comp k) 0 := by
    have h2 : HasFDerivAt (fun z => univUnitBall (k z))
        ((ContinuousLinearMap.id ℝ ℂ).comp k) (0 : ℂ) :=
      HasFDerivAt.comp (0 : ℂ)
        (by rw [map_zero]; exact hasFDerivAt_univUnitBall_zero) k.hasFDerivAt
    have h1 : HasFDerivAt (polePoint σ) (fderiv ℝ (polePoint σ) 0) (univUnitBall (k 0)) := by
      rw [map_zero, univUnitBall_apply_zero]
      exact ((contDiff_polePoint σ).differentiable (by simp) 0).hasFDerivAt
    exact (h1.comp (0 : ℂ) h2 :)
  have hfi : ∀ i : Fin 3, HasFDerivAt (fun z => f z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ (polePoint σ) 0).comp k)) 0 := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _ hf :)
  have hcomp : ∀ i : Fin 3, HasFDerivAt (fun w : ℝ × ℂ => f w.2 i)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ (polePoint σ) 0).comp k)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, (0 : ℂ)) := fun i =>
    HasFDerivAt.comp (t, (0 : ℂ)) (g := fun z => f z i) (f := Prod.snd) (hfi i) hasFDerivAt_snd
  have hd : HasFDerivAt g (fderiv ℝ g (t, 0)) (t, 0) := by
    refine DifferentiableAt.hasFDerivAt (differentiableAt_euclidean.2 fun i => ?_)
    fin_cases i <;> simp [g]
    · exact (hcomp 0).differentiableAt
    · by_cases h : t < 1 <;> simp [h]
    · exact (hcomp 1).differentiableAt
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) (fderiv ℝ g (t, 0)) := by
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
  have hre : (k v.2).re = v.2.re := by
    by_cases h : t < 1 <;> simp [k, h]
  fin_cases i <;> simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceFinMk]
  · refine (DFunLike.congr_fun ((hcomp 0).add_const 1).fderiv v).trans ?_
    simp [fderiv_polePoint]
  · by_cases h : t < 1 <;> simp [h, fderiv_const_sub, fderiv_fst]
  · refine (DFunLike.congr_fun (hcomp 1).fderiv v).trans ?_
    simp [fderiv_polePoint, hre]

end QuantisationTheory.SkeinFunctor

end
