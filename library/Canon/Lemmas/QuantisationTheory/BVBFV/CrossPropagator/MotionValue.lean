/-
The composite of two germs on horizontal motions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CornerGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.MotionComposite

/-!
# The composite on horizontal motions

On horizontal motions of the normal vectors the composite of two germs is the edge at the second
point less the mirror image of the first, times the integral of the edge over a hemisphere, as on
motions equal to zero.  The motions along a seam are among them.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.flatValue_germFlat_motion`: the composite.
* `QuantisationTheory.BVBFV.CrossPropagator.universalEdge_neg_motion`: the edge at the negative.
* `QuantisationTheory.BVBFV.CrossPropagator.seamGermMotion_apply_zero`: motions along a seam.
-/

open MeasureTheory Set Function Module AngularForm
open scoped ContDiff Topology RealInnerProductSpace
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

section Value

variable {A : Coord (n + 1) →L[ℝ] Coord N} {g : Coord N → ℝ} {ε : ℝ}

/-- **The composite of two germs on horizontal motions**: the edge of the second point less the
mirror image of the first, times the integral of the edge over a hemisphere. -/
theorem flatValue_germFlat_motion (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) (hA : A ∈ immersive)
    (horth : ∀ a, a 0 = 0 → ⟪A a, A normalVector⟫ = 0) (c c' : ℝ)
    {v : Coord (n + 1) × Coord (n + 1)} (hv : 0 < v.1 0) (hw : 0 < v.2 0)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × (Coord (n + 1) × Coord (n + 1)))
    (hπ : ∀ i z, rangeProj A z = 0 → (ξ i).1 z 0 = 0) :
    flatValue (fun θ => c • germFlat g A ((-1) ^ (n + 1)) θ)
        (fun θ => c' • germFlat g A ((-1) ^ (n + 1)) θ) v ξ =
      16 * c * c' * (∫ b : Coord n, universalEdge g A (A (normalVector + seamInclusion b))
          fun j => (0, A (seamInclusion (seamFrame j)))) *
        universalEdge g A (A (v.2 - mirror v.1))
          fun i => ((ξ i).1, A ((ξ i).2.2 - mirror (ξ i).2.1)) := by
  obtain ⟨C, hC⟩ := exists_universalEdge_motion hg hε hrad hA
  have hF : ∀ (c : ℝ) θ η, (∀ i z, rangeProj A z = 0 → (η i).1 z 0 = 0) →
      (c • germFlat g A ((-1) ^ (n + 1)) θ) η =
        c * (4 * (-1) ^ (n + 1) * C) *
          ∫ z : normalVectors A, motionForm A (z : Coord N) θ η := fun c θ η hη => by
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      germFlat_motion hg hε hrad hA horth θ η hη, hC]
    ring
  have hmass : ∀ b : Coord n, universalEdge g A (A (normalVector + seamInclusion b))
      (fun j => (0, A (seamInclusion (seamFrame j)))) = C * ∫ z : normalVectors A,
        (‖A (normalVector + seamInclusion b) + (z : Coord N)‖ ^ N)⁻¹ := fun b => by
    rw [hC _ fun j => (0, seamInclusion (seamFrame j))]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [motionForm_apply, zero_apply, sub_zero,
      coneForm_polar_frame, mul_one]
  rw [flatValue_motionForm hA horth (hF c) (hF c') hv hw ξ hπ,
    integral_congr_ae (ae_of_all _ hmass), integral_const_mul,
    hC _ fun i => ((ξ i).1, (ξ i).2.2 - mirror (ξ i).2.1)]
  have hs : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (16 * c * c' * C * C * (∫ b : Coord n, ∫ z : normalVectors A,
    (‖A (normalVector + seamInclusion b) + (z : Coord N)‖ ^ N)⁻¹) *
      ∫ z : normalVectors A, motionForm A (z : Coord N) (v.2 - mirror v.1)
        fun i => ((ξ i).1, (ξ i).2.2 - mirror (ξ i).2.1)) * hs

end Value

variable {A : Coord (n + 2) →L[ℝ] Coord N} {g : Coord N → ℝ} {ε : ℝ}

/-- The edge on motions at a point and at its negative. -/
theorem universalEdge_neg_motion (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) (hA : A ∈ immersive) (u : Coord (n + 2))
    (ξ : Fin (n + 1) → NormalMotions n N × Coord (n + 2)) :
    universalEdge g A (A u) (fun i => ((ξ i).1, A (ξ i).2)) =
      (-1) ^ n * universalEdge g A (A (-u)) fun i => ((ξ i).1, A (-(ξ i).2)) := by
  rw [universalEdge_motion_neg hg hε hrad hA, ← mul_assoc, ← pow_add,
    show n + (n + 1 + 1) = 2 * (n + 1) by ring, pow_mul]
  simp

/-- **The motions along a seam are horizontal** on the normal vectors: the normal is tangent at
every point of straightened coordinates. -/
theorem seamGermMotion_apply_zero {G : Coord (n + 2) → Coord N} {ν : Coord N}
    {U : Set (Coord (n + 2))} (hF : IsSeamChart G ν (heightForm (n + 1)) U)
    {b : Coord (n + 1)} (hb : seamInclusion b ∈ U) (a : Coord (n + 1)) (z : Coord N) :
    seamGermMotion G ν U b a z 0 = 0 := by
  set w := seamInclusion b
  set P := fun x => rangeProj (imageDeriv G ν x)
  have hν : ∀ x ∈ U, ∀ v : Coord N, ⟪ν, P x v⟫ = ⟪ν, v⟫ := fun x hx v => by
    obtain ⟨u, hu⟩ := hF.mem_range x hx
    have h := inner_sub_rangeProj (hF.immersive x hx) v u
    rw [hu, inner_sub_left, sub_eq_zero, real_inner_comm, real_inner_comm ν] at h
    exact h.symm
  have hn : U ∈ 𝓝 w := hF.isOpen.mem_nhds hb
  have hP : HasFDerivAt P (fderiv ℝ P w) w :=
    (((contDiffOn_rangeProj.comp hF.contDiffOn_seamDeriv hF.immersive).contDiffAt hn
      ).differentiableAt (by simp)).hasFDerivAt
  set L : (Coord N →L[ℝ] Coord N) →L[ℝ] ℝ :=
    (innerSL ℝ ν).comp (ContinuousLinearMap.apply ℝ (Coord N) z)
  have h1 : HasFDerivAt (fun x => ⟪ν, P x z⟫) (L.comp (fderiv ℝ P w)) w :=
    L.hasFDerivAt.comp w hP
  have h2 : HasFDerivAt (fun x => ⟪ν, P x z⟫) (0 : Coord (n + 2) →L[ℝ] ℝ) w :=
    (hasFDerivAt_const ⟪ν, z⟫ w).congr_of_eventuallyEq
      (Filter.eventually_of_mem hn fun x hx => hν x hx z)
  have h0 : ⟪ν, fderiv ℝ P w (seamInclusion a) z⟫ = 0 :=
    DFunLike.congr_fun (h1.unique h2) (seamInclusion a)
  show leftInv (imageDeriv G ν w) (fderivWithin ℝ P U w (seamInclusion a) z) 0 = 0
  rw [fderivWithin_of_isOpen hF.isOpen hb]
  refine Eq.trans (hF.inner_seamDeriv hb _).symm ?_
  rw [← rangeProj_apply]
  exact (hν w hb _).trans h0

end QuantisationTheory.BVBFV.CrossPropagator

end
