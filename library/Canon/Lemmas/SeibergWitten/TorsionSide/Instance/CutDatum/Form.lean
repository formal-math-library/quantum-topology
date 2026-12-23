/-
The closed two-form of a cut manifold, from the perturbations of the pieces.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.SeibergWitten.ClosedFormsFrames
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.Generic.Perturbations
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Reference

/-!
# The perturbation of a cut manifold

The perturbation of the datum of a piece is closed in every rotation of its frame, so its
components in the frame of the necks are co-closed.  In the collar of the seams they are `r` times
the direction, which is co-closed.  So they glue to a co-closed one-form of the manifold, whose
two-form is closed.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.sum_frameDeriv_pieceForm_add`: co-closed on a piece.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_coclosedForm`: the one-form of the manifold.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Module Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- **The components of the perturbation of a piece are co-closed** in its frame of the necks. -/
theorem sum_frameDeriv_pieceForm_add (a : ι) (z : (P a).carrier) :
    ∑ i, (frameDeriv (N.pieceFrame a) i (fun y => N.pieceForm a y i) z +
      frameDivergence (N.isFrame_piece a) i z * N.pieceForm a z i) = 0 := by
  have he := (d a).isFrame
  have he' := N.isFrame_piece a
  have := isOpenPosMeasure_frameVolume he'
  have := isLocallyFiniteMeasure_frameVolume he'
  have hc : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => N.pieceForm a y i :=
    contMDiff_pi_space.1 (N.contMDiff_pieceForm a)
  set g : (P a).carrier → ℝ := fun y => ∑ i, (frameDeriv (N.pieceFrame a) i
    (fun y => N.pieceForm a y i) y + frameDivergence he' i y * N.pieceForm a y i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' i) (hc i)).continuous.add
      ((continuous_frameDivergence he' i).mul (hc i).continuous)
  have hae : ∀ᵐ y ∂frameVolume (N.pieceFrame a), g y = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3) hg.locallyIntegrable
      fun w hw hcs => ?_
    have h1 := (integral_sum_frameDeriv_mul_eq_neg he' (c := N.pieceForm a)
      (fun i => (hc i).of_le (by simp)) hw hcs).2
    have h2 : ∫ y, ∑ i, frameDeriv (N.pieceFrame a) i w y * N.pieceForm a y i
        ∂frameVolume (N.pieceFrame a) = 0 := by
      rw [integral_frameVolume_eq_integral_frameRatio_smul he he']
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
        ((d a).integral_form (d a).endField w hw hcs)
      show frameRatio he (N.pieceFrame a) y • _ = _
      simp only [pieceForm, sum_frameDeriv_mul_of_frames he (N.pieceFrame a), frameRatio,
        N.det_frameMatrix a y, abs_one, inv_one, one_smul, one_mul]
    rw [h2] at h1
    simpa only [smul_eq_mul] using neg_eq_zero.1 h1.symm
  exact congrFun (Continuous.ae_eq_iff_eq _ hg continuous_const |>.1 hae) z

/-- **The perturbation of the manifold**: a co-closed one-form which is `r` times the direction on
the collar and has on the pieces the components of their perturbations. -/
theorem exists_coclosedForm (h : C.IsMatched d r) :
    ∃ κ ∈ coclosedForms N.isFrame,
      (∀ x ∈ C.seamRegion d 1, κ x = r • direction N.isFrame N.field x) ∧
      ∀ a z, κ (C.pushed d a z) = N.pieceForm a z := by
  classical
  let κ : M.carrier → Fin 3 → ℝ := fun x =>
    if hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = x then
      N.pieceForm hx.choose.1 hx.choose.2
    else r • direction N.isFrame N.field x
  have hp : ∀ a z, κ (C.pushed d a z) = N.pieceForm a z := fun a z => by
    have hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z := ⟨⟨a, z⟩, rfl⟩
    simp only [κ, dif_pos hx]
    have key : ∀ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = C.pushed d a z →
        N.pieceForm q.1 q.2 = N.pieceForm a z := by
      rintro ⟨a', z'⟩ e
      obtain rfl : a' = a := by
        by_contra hne
        exact disjoint_left.1 (C.disjoint_range_pushed d hne) ⟨z', e⟩ ⟨z, rfl⟩
      rw [(C.isOpenEmbedding_pushed d a').injective e]
    exact key _ hx.choose_spec
  have hU : ∀ x ∈ C.seamRegion d 1, κ x = r • direction N.isFrame N.field x := fun x hxU => by
    by_cases hx : ∃ q : Σ a, (P a).carrier, C.pushed d q.1 q.2 = x
    · obtain ⟨⟨a, z⟩, rfl⟩ := hx
      rw [hp, (N.pieceReference_eq_and_pieceForm_eq h a hxU).2]
    · simp only [κ, dif_neg hx]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ κ := fun x => by
    by_cases hx : x ∈ C.seamRegion d 1
    · exact ((contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ)) (c := r)).smul N.contMDiff_direction x).congr_of_eventuallyEq
        (eventually_of_mem ((IsMatched.isOpen_seamRegion 1).mem_nhds hx) hU)
    · obtain ⟨a, z, rfl⟩ := exists_pushed_eq_of_notMem hx
      refine ((C.isLocalDiffeomorph_pushed d a z).contMDiffAt_comp_iff).1 ?_
      rw [show κ ∘ C.pushed d a = N.pieceForm a from funext (hp a)]
      exact N.contMDiff_pieceForm a z
  refine ⟨κ, ⟨hsm, fun x => ?_⟩, hU, hp⟩
  by_cases hx : x ∈ C.seamRegion d 1
  · have hev : ∀ i, (fun y => κ y i) =ᶠ[𝓝 x] fun y => r * direction N.isFrame N.field y i :=
      fun i => eventually_of_mem ((IsMatched.isOpen_seamRegion 1).mem_nhds hx) fun y hy => by
        simp [hU y hy]
    have hd : ∀ i, frameDeriv N.frame i (fun y => κ y i) x =
        r * frameDeriv N.frame i (fun y => direction N.isFrame N.field y i) x := fun i => by
      refine Eq.trans ?_ (frameDeriv_clm_apply N.frame i (r • ContinuousLinearMap.id ℝ ℝ)
        ((contMDiff_pi_space.1 N.contMDiff_direction i).mdifferentiableAt (by simp)))
      unfold frameDeriv
      rw [(hev i).mfderiv_eq]
      rfl
    have h0 := congrArg (r * ·) (N.isRotatedFlatRegion.sum_frameDeriv_direction_add hx)
    simp only [Finset.mul_sum, mul_zero] at h0
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
    rw [hd i, hU x hx, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨a, z, rfl⟩ := exists_pushed_eq_of_notMem hx
    obtain ⟨m, j, -, hj, hzj, hid⟩ := N.exists_identification_at h a z
    have hρ := isNeckProfile_cappedProfile m
    have hC := N.isCollar h
    have hes := hC.isLocalFrameOn_stretchFrame hρ
    have hjz : j z = C.pushed d a z := by rw [hj]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (N.sum_frameDeriv_pieceForm_add a z)
    have h1 : frameDeriv (N.pieceFrame a) i (fun y => N.pieceForm a y i) z =
        frameDeriv N.frame i (fun y => κ y i) (C.pushed d a z) := by
      rw [show (fun y => N.pieceForm a y i) = (fun y => κ y i) ∘ j from funext fun y => by
          rw [comp_apply, hj, hp],
        hid.frameDeriv_comp hzj i ((contMDiff_pi_space.1 hsm i).mdifferentiableAt (by simp)),
        frameDeriv_stretchFrame, hjz,
        (hC.eventually_stretchFactor_eq_one hx hρ i).self_of_nhds, one_smul]
    have h2 : frameDivergence (N.isFrame_piece a) i z =
        frameDivergence N.isFrame i (C.pushed d a z) := by
      rw [hid.frameDivergence_eq (he := hes) hzj, hjz]
      simp only [frameDivergence, hC.structureFunction_stretchFrame hρ]
    rw [h1, h2, hp]

end SeibergWitten.TorsionSide.TorusCut.Neck

end
