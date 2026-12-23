/-
The perturbation of the solid torus with flat end is closed.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.FrameRotation.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Decay

/-!
# The perturbation is a smooth closed two-form

The curvature depends only on the distance from the core, so it is constant along the core field,
which has no divergence: neither has `r + K` times it, in the frame of the solid torus and hence
in the end frame.  Descended to a manifold covered like the solid torus this says that the
perturbation is closed.

## Main results

* `SeibergWitten.SolidTorus.IsSolidTorusCover.isSmoothForm_pieceForm`: it is smooth.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.integral_pieceForm`: it is closed.
* `SeibergWitten.SolidTorus.seibergWittenAt_pieceReference`: the reference is a solution.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ}

/-- The curvature is smooth from the core on. -/
theorem contDiffAt_gaussCurvature (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {σ : ℝ}
    (hσ : 0 ≤ σ) : ContDiffAt ℝ ∞ (gaussCurvature q) σ := by
  have hR := contDiffAt_radialScale hqs hq hσ
  have h1 : ContDiffAt ℝ ∞ (deriv (radialScale q)) σ :=
    (hR.fderiv_right (by simp)).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (deriv (deriv (radialScale q))) σ :=
    (h1.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ((contDiffAt_const.mul hR).mul (h1.add (contDiffAt_id.mul h2))).sub
    ((contDiffAt_const.mul contDiffAt_id).mul (h1.pow 2))

/-- The curvature is a smooth function on three-space. -/
theorem contDiff_gaussCurvature_coreDistSq (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) : ContDiff ℝ ∞ fun y => gaussCurvature q (coreDistSq y) :=
  contDiff_iff_contDiffAt.2 fun y => (contDiffAt_gaussCurvature hqs hq (coreDistSq_nonneg y)).comp
    y contDiff_coreDistSq.contDiffAt

/-- A function of the distance from the core is constant along the core field. -/
theorem frameDeriv_zero_comp_coreDistSq {g : ℝ → ℝ} {y : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g (coreDistSq y)) :
    frameDeriv (torusFrame q s) 0 (fun z => g (coreDistSq z)) y = 0 := by
  rw [frameDeriv_torusFrame,
    show (fun z => g (coreDistSq z)) = g ∘ coreDistSq from rfl,
    (hg.hasFDerivAt.comp y (hasFDerivAt_coreDistSq y)).fderiv]
  simp [frameField]
  ring_nf

/-- The components of the perturbation in the end frame. -/
theorem contDiff_endComponent (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (k : Fin 3) :
    ContDiff ℝ ∞ fun y => (r + gaussCurvature q (coreDistSq y)) *
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y k := by
  simp only [direction_endFrame_eq hqs hq]
  exact (contDiff_const.add (contDiff_gaussCurvature_coreDistSq hqs hq)).mul
    (contDiff_endFrameMatrix k 0)

/-- **The core field times `r + K` has no divergence**, read in the end frame. -/
theorem sum_frameDeriv_endComponent_add (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (y : Fin 3 → ℝ) :
    ∑ i, (frameDeriv (endFrame q s) i (fun z => (r + gaussCurvature q (coreDistSq z)) *
        direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) z i) y +
      frameDivergence (isLocalFrameOn_endFrame (s := s) hqs hq) i y *
        ((r + gaussCurvature q (coreDistSq y)) *
          direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y i)) = 0 := by
  set ht := isLocalFrameOn_torusFrame (s := s) hqs hq
  set g : (Fin 3 → ℝ) → ℝ := fun z => r + gaussCurvature q (coreDistSq z)
  have hM : ∀ z, frameMatrix ht (endFrame q s) z = endFrameMatrix z :=
    frameMatrix_endFrame hqs hq
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_gaussCurvature_coreDistSq hqs hq)
  have h0 : frameDeriv (torusFrame q s) 0 g y = 0 := by
    refine frameDeriv_zero_comp_coreDistSq (g := fun σ => r + gaussCurvature q σ)
      ((differentiableAt_const r).add
        ((contDiffAt_gaussCurvature hqs hq (coreDistSq_nonneg y)).differentiableAt (by simp)))
  have h := sum_frameDeriv_add_frameDivergence_mul_of_rotation ht
    (isLocalFrameOn_endFrame (s := s) hqs hq)
    (fun z => by rw [hM]; exact endFrameMatrix_mul_transpose z)
    (fun z => by rw [hM]; exact det_endFrameMatrix z) y (fun l => if l = 0 then g y else 0)
    fun k l => if l = 0 then frameDeriv (torusFrame q s) k g y else 0
  simp only [frameDivergence_torusFrame hqs hq, Fin.sum_univ_three, h0] at h
  simp [hM] at h
  have hi : ∀ i, frameDeriv (endFrame q s) i (fun z => g z *
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) z i) y =
      frameDeriv (endFrame q s) i (fun z => endFrameMatrix z i 0) y * g y +
        endFrameMatrix y i 0 * ∑ k, endFrameMatrix y i k * frameDeriv (torusFrame q s) k g y :=
      fun i => by
    rw [show (fun z => g z * direction (isLocalFrameOn_endFrame (s := s) hqs hq)
        (torusFrame q s 0) z i) = fun z => endFrameMatrix z i 0 * g z from
      funext fun z => by rw [direction_endFrame_eq hqs hq, mul_comm],
      frameDeriv_fun_mul (endFrame q s) i
        ((contDiff_endFrameMatrix i 0).contMDiff.mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiableAt (by simp)),
      frameDeriv_eq_sum_frameMatrix_smul ht (endFrame q s) i g]
    simp [hM, add_comm]
  refine (Finset.sum_congr rfl fun i _ => congrArg (· + _) (hi i)).trans ?_
  simp only [Fin.sum_univ_three, h0, direction_endFrame_eq hqs hq]
  linear_combination h

namespace IsSolidTorusCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {Φ : (Fin 3 → ℝ) → M}
  (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
  {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ}
include hΦ hqs hq

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem contMDiff_pieceComponent (k : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => coverMap Φ (fun y => (r + gaussCurvature q (coreDistSq y)) •
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y) x k := by
  refine hΦ.contMDiff_coverMap (f := fun y => (r + gaussCurvature q (coreDistSq y)) *
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y k) (fun y => ?_)
    (contDiff_endComponent hqs hq k)
  simp only [coreDistSq_add_single, periodic_direction_endFrame hqs hq y]

/-- **The perturbation is smooth.** -/
theorem isSmoothForm_pieceForm : IsSmoothForm I (pieceForm hqs hq s r he) :=
  isSmoothForm_frameTwoForm he (hΦ.contMDiff_pieceComponent hqs hq)

/-- **The perturbation is closed.** -/
theorem integral_pieceForm [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hcs : HasCompactSupport w) :
    ∫ x, ∑ i : Fin 3, frameDeriv (pieceFrame I Φ q s) i w x * pieceForm hqs hq s r he x
      ![pieceFrame I Φ q s (i + 1) x, pieceFrame I Φ q s (i + 2) x]
      ∂frameVolume (pieceFrame I Φ q s) = 0 := by
  set c : M → Fin 3 → ℝ := coverMap Φ fun y => (r + gaussCurvature q (coreDistSq y)) •
    direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y
  have hc := hΦ.contMDiff_pieceComponent (r := r) (s := s) hqs hq
  have hper : Periodic (fun y => (r + gaussCurvature q (coreDistSq y)) •
      direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) y)
      (Pi.single 0 ℓ) := fun y => by
    simp only [coreDistSq_add_single, periodic_direction_endFrame hqs hq y]
  simp only [pieceForm, frameTwoForm_apply_succ]
  rw [(integral_sum_frameDeriv_mul_eq_neg he (fun i => (hc i).of_le (by exact_mod_cast le_top))
    hw hcs).2, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨y, rfl⟩ := hΦ.surjective x
  refine mul_eq_zero_of_right _ ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_frameDeriv_endComponent_add (r := r) (s := s) hqs hq y)
  congr 1
  · refine (hΦ.frameDeriv_comp periodic_endFrame ((hc i).mdifferentiableAt (by simp)) i).symm.trans
      (congrArg (frameDeriv (endFrame q s) i · y) (funext fun z => ?_))
    exact (congrFun (hΦ.coverMap_apply hper z) i)
  · rw [hΦ.coverMap_apply hper]
    exact congrArg (· * _) (hΦ.frameDivergence_cover periodic_endFrame y i)

end IsSolidTorusCover

section Reference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Φ : (Fin 3 → ℝ) → M}
  (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hr : 0 < r)
include hΦ hr

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem contMDiff_pieceReference :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (pieceReference Φ hqs hq s r) := by
  obtain ⟨hR, hψ, ha⟩ := isTorusMonopole_zero (s := s) hqs hq hΦ.period_pos hr
  exact hΦ.contMDiff_coverMap (endMonopole_add hqs hq hR) (contDiff_endMonopole hqs hq hψ ha)

/-- **The reference solves the equations everywhere.** -/
theorem seibergWittenAt_pieceReference
    {he : IsLocalFrameOn I E ∞ (pieceFrame I Φ q s) univ} (y : Fin 3 → ℝ) :
    seibergWittenAt he (pieceField I Φ q s) (pieceForm hqs hq s r he) (Φ y)
      (pieceReference Φ hqs hq s r (Φ y),
        fun i => frameDeriv (pieceFrame I Φ q s) i (pieceReference Φ hqs hq s r) (Φ y)) = 0 := by
  obtain ⟨hR, hψ, ha⟩ := isTorusMonopole_zero (s := s) hqs hq hΦ.period_pos hr
  refine (hΦ.seibergWittenAt_piece hqs hq (contMDiff_pieceReference hΦ hqs hq hr) y).trans ?_
  have hcomp : pieceReference Φ hqs hq s r ∘ Φ = endMonopole hqs hq s r 0 0 0 :=
    funext fun z => hΦ.coverMap_apply (endMonopole_add hqs hq hR) z
  rw [hcomp, show pieceReference Φ hqs hq s r (Φ y) = endMonopole hqs hq s r 0 0 0 y from
    congrFun hcomp y]
  have hd := ((contDiff_endMonopole hqs hq hψ ha).differentiable (by simp) y).mdifferentiableAt
  rw [show (fun i => frameDeriv (endFrame q s) i (endMonopole hqs hq s r 0 0 0) y) = fun i =>
      (frameDeriv (endFrame q s) i (fun z => (endMonopole hqs hq s r 0 0 0 z).1) y,
        frameDeriv (endFrame q s) i (fun z => (endMonopole hqs hq s r 0 0 0 z).2) y) from
    funext fun i => Prod.ext
      (frameDeriv_clm_apply (endFrame q s) i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hd).symm
      (frameDeriv_clm_apply (endFrame q s) i
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) hd).symm]
  exact seibergWittenAt_endMonopole hqs hq hR y

end Reference

end SeibergWitten.SolidTorus

end
