/-
A toy space for the arc of a handle over the round sphere.
-/
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A toy space of a handle

The height and the second coordinate of a point of the sphere map the cylinder over the sphere to
the half space; along the arc which rises over the pole and comes down again the differential is
computed.
-/

open BordismB FarTopology.RoundSphere
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.HandleToy

/-- A map of the cylinder over the sphere to the half space: height and second coordinate. -/
def toySpace (t : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) : EuclideanHalfSpace (2 + 1) :=
  ⟨!₂[0, t, x.1 1], by simp⟩

/-- The coordinates about the arc through two copies of the pole's disc in the toy space. -/
def toyArc (w : ℝ × ℂ) : EuclideanHalfSpace (2 + 1) :=
  if w.1 ≤ 1 then toySpace w.1 (poleInverse pos w.2)
  else toySpace (2 - w.1) (poleInverse pos (starRingEnd ℂ w.2))

/-- Below the height `1` the toy arc has the height as second coordinate and twice the real part,
to first order, as third; above it runs backwards. -/
theorem mfderiv_toyArc {t : ℝ} (ht : t ≠ 1) (v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) toyArc (t, 0) v =
      (!₂[0, (if t < 1 then v.1 else -v.1), 2 * v.2.re] : EuclideanSpace ℝ (Fin 3)) := by
  set g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun w =>
    !₂[0, (if t < 1 then w.1 else 2 - w.1), polePoint pos w.2 1] with hg
  have hev : (fun w => (toyArc w).1) =ᶠ[nhds (t, 0)] g := by
    rcases lt_or_gt_of_ne ht with h | h
    · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with w hw
      simp [toyArc, hg, if_pos h, if_pos hw.le, toySpace, poleInverse]
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with w hw
      simp only [toyArc, hg]
      rw [if_neg (not_le.2 hw)]
      simp [if_neg (not_lt.2 h.le), toySpace, poleInverse, polePoint, Complex.normSq_conj]
  have hp : DifferentiableAt ℝ (polePoint pos) 0 :=
    (contDiff_polePoint pos).differentiable (by simp) 0
  have hd : HasFDerivAt g (fderiv ℝ g (t, 0)) (t, 0) := by
    refine DifferentiableAt.hasFDerivAt (differentiableAt_euclidean.2 fun i => ?_)
    fin_cases i <;> simp [hg]
    · by_cases h : t < 1 <;> simp [h]
    · exact DifferentiableAt.fun_comp' (g := fun z : ℂ => polePoint pos z 1) (t, (0 : ℂ))
        (differentiableAt_euclidean.1 hp 1) differentiableAt_snd
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      toyArc (t, 0) (fderiv ℝ g (t, 0)) := by
    have hd' := hd.congr_of_eventuallyEq hev
    refine ⟨?_, ?_⟩
    · exact (Topology.IsEmbedding.subtypeVal.continuousAt_iff).2 hd'.continuousAt
    · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq]
      simp [modelWithCornersEuclideanHalfSpace]
      exact hd'.hasFDerivWithinAt
  rw [hm.mfderiv]
  show fderiv ℝ g (t, 0) v = _
  refine PiLp.ext fun i => ?_
  have hi : fderiv ℝ g (t, 0) v i = fderiv ℝ (fun w => g w i) (t, 0) v :=
    (DFunLike.congr_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _ hd).fderiv v).symm
  rw [hi]
  fin_cases i <;> simp only [hg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceFinMk]
  · simp
  · by_cases h : t < 1 <;> simp [h, fderiv_const_sub, fderiv_fst]
  · have h1 : fderiv ℝ (fun w : ℝ × ℂ => polePoint pos w.2 1) (t, 0) v =
        fderiv ℝ (fun z => polePoint pos z 1) 0 v.2 :=
      DFunLike.congr_fun (HasFDerivAt.comp (g := fun z : ℂ => polePoint pos z 1)
        (f := (Prod.snd : ℝ × ℂ → ℂ)) (t, (0 : ℂ))
        (differentiableAt_euclidean.1 hp 1).hasFDerivAt (hasFDerivAt_snd (𝕜 := ℝ))).fderiv v
    rw [h1]
    have h2 : fderiv ℝ (fun z => polePoint pos z 1) 0 v.2 = fderiv ℝ (polePoint pos) 0 v.2 1 :=
      DFunLike.congr_fun
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp (0 : ℂ) hp.hasFDerivAt).fderiv v.2
    rw [h2, fderiv_polePoint]
    simp [pos]

end FarTopology.HandleToy

end
