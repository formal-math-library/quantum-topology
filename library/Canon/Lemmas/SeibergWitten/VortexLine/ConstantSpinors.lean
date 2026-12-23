/-
The extended Hessian at large constant spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.SliceTerm
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The extended Hessian at large constant spinors

At a large constant spinor the extended Hessian has no kernel: the term of the spinor is a mass, and
it anticommutes with the symbol.  How large the spinor has to be depends on bounds for the frame of
the three-manifold and for the field.

## Main results

* `SeibergWitten.VortexLine.exists_forall_norm_le_sliceOperator`: the lower bound.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed (FrameFields systemApply)
open SeibergWitten.FlowAsymptotics (norm_imQ_direction exists_norm_sliceTerm_zero_le)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The extended Hessian at a large constant spinor** is bounded below, with one constant for
bounded frames. -/
theorem exists_forall_norm_le_sliceOperator (K : ℝ) : ∃ s₀ : ℝ,
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      {u : (y : Y) → TangentSpace (𝓡 3) y}
      (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)), (∀ y, u y ≠ 0) →
      (∀ i j k y, |structureFunction he i j k y| ≤ K) →
      (∀ k y, ‖frameDeriv e k (fun z => imQ (direction he u z)) y‖ ≤ K) →
      ∀ {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsSmoothMap q)
        {a : MonopoleFloer.Field Y}, q = (fun _ => a) → ∀ s ≥ s₀,
        ∀ (hx : IsSmoothField ((0, fun _ => (s : ℍ[ℝ])) : MonopoleFloer.Field Y))
          (v : FrameFields he SpinorPair), ‖v‖ ≤ ‖sliceOperator hn hq hx v‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sliceTerm_zero_le (Y := Y) K
  refine ⟨1 + C + 6 * |K|, fun {e} he {u} hn hu hK hd {q} hq {a} ha s hs hx v => ?_⟩
  set N : Y → ℍ[ℝ] := fun y => imQ (direction he u y)
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ N := imQCLM.contMDiff.comp hn
  have hN1 (y : Y) : ‖N y‖ = 1 := norm_imQ_direction he (hu y)
  have hM (χ : ℍ[ℝ]) (w : SpinorPair) : ‖massTerm χ w‖ = ‖χ‖ * ‖w‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [norm_massTerm_sq, mul_pow])
  have hMv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => massTerm (N y) (v y) :=
    contMDiff_bilin massTerm hN v.contMDiff
  set M : FrameFields he SpinorPair := .mk he (fun y => massTerm (N y) (v y)) hMv
  have hMn : ‖M‖ ≤ ‖v‖ := by
    refine (norm_le_mul_norm_of_forall zero_le_one fun y => ?_).trans_eq (one_mul _)
    exact (hM _ _).trans_le (by rw [hN1])
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  have hdV := fun k => contMDiff_frameDeriv (hf k) v.contMDiff
  have hDc : Continuous fun y => ∑ k, sliceSymbol k (frameDeriv e k v y) :=
    continuous_finsetSum _ fun k _ => (sliceSymbol k).continuous.comp (hdV k).continuous
  have hZi : Integrable (fun y => ⟪sliceTerm u (0, fun _ => (s : ℍ[ℝ])) he y (v y),
      massTerm (N y) (v y)⟫) (frameVolume e) := integrable_frameVolume he
    (((contMDiff_sliceTerm_of_direction hn hx).continuous.clm_apply v.contMDiff.continuous).inner
      hMv.continuous)
  have h1 : -(6 * |K|) * ‖v‖ ^ 2 ≤
      ∫ y, ⟪∑ k, sliceSymbol k (frameDeriv e k v y), massTerm (N y) (v y)⟫ ∂frameVolume e := by
    have h2 := two_mul_integral_inner_massTerm he hN v.contMDiff
    have h3 : -(12 * |K|) * ‖v‖ ^ 2 ≤ ∫ y, ∑ k, ⟪v y, sliceSymbol k
        (massTerm (frameDeriv e k N y + frameDivergence he k y • N y) (v y))⟫ ∂frameVolume e := by
      rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, ← integral_const_mul]
      refine integral_mono ((FrameFields.integrable_inner v v).const_mul _)
        (integrable_frameVolume he (continuous_finsetSum _ fun k _ => v.contMDiff.continuous.inner
          ((sliceSymbol k).continuous.comp (contMDiff_bilin massTerm
            ((contMDiff_frameDeriv (hf k) hN).add ((contMDiff_frameDivergence he k).smul hN))
              v.contMDiff).continuous))) fun y => ?_
      have h4 (k : Fin 3) : -(4 * |K|) * ‖v y‖ ^ 2 ≤ ⟪v y, sliceSymbol k
          (massTerm (frameDeriv e k N y + frameDivergence he k y • N y) (v y))⟫ := by
        have h5 : |frameDivergence he k y| ≤ 3 * |K| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
            (hK j k j y).trans (le_abs_self K)).trans_eq ?_)
          simp
        have h6 : ‖frameDeriv e k N y + frameDivergence he k y • N y‖ ≤ 4 * |K| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, hN1, mul_one, Real.norm_eq_abs]
          linarith [(hd k y).trans (le_abs_self K)]
        rw [neg_mul]
        refine (neg_le_neg ?_).trans (neg_abs_le _)
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_sliceSymbol, hM, sq]
        nlinarith [mul_le_mul_of_nonneg_right h6 (mul_self_nonneg ‖v y‖)]
      refine (le_of_eq ?_).trans (Finset.sum_le_sum fun k _ => h4 k)
      simp only [real_inner_self_eq_norm_sq]
      simp
      ring
    linarith
  have h2 : (s - C) * ‖v‖ ^ 2 ≤ ∫ y, ⟪sliceTerm u (0, fun _ => (s : ℍ[ℝ])) he y (v y),
      massTerm (N y) (v y)⟫ ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, ← integral_const_mul]
    refine integral_mono ((FrameFields.integrable_inner v v).const_mul _) hZi fun y => ?_
    have h3 : sliceTerm u (0, fun _ => (s : ℍ[ℝ])) he y (v y) =
        sliceTerm u 0 he y (v y) + s • massTerm (N y) (v y) := by
      have h0 : imQ ((0 : Y → Fin 3 → ℝ) y) = 0 := map_zero imQCLM
      rw [sliceTerm_eq_add (v y) y, h0, Quaternion.coe_mul_eq_smul, map_smul]
      simp [N]
    have h4 := (abs_le.1 ((abs_real_inner_le_norm (sliceTerm u 0 he y (v y))
      (massTerm (N y) (v y))).trans (mul_le_mul_of_nonneg_right (hC he u y (fun i j k => hK i j k y)
        (hN1 y).le (fun k => hd k y) (v y)) (norm_nonneg _)))).1
    rw [hM, hN1, one_mul] at h4
    simp only [h3, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hM, hN1]
    nlinarith
  have h3 : ⟪sliceOperator hn hq hx v, M⟫ =
      (∫ y, ⟪∑ k, sliceSymbol k (frameDeriv e k v y), massTerm (N y) (v y)⟫ ∂frameVolume e) +
        ∫ y, ⟪sliceTerm u (0, fun _ => (s : ℍ[ℝ])) he y (v y), massTerm (N y) (v y)⟫
          ∂frameVolume e := by
    rw [← integral_add (integrable_frameVolume he (hDc.inner hMv.continuous)) hZi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h4 := congrFun (coe_sliceOperator_of_eq_const ha hn hq hx v) y
    show ⟪sliceOperator hn hq hx v y, massTerm (N y) (v y)⟫ = _
    rw [h4, systemApply, inner_add_left]
  have h4 := real_inner_le_norm (sliceOperator hn hq hx v) M
  have h5 : ‖v‖ * ‖v‖ ≤ ‖sliceOperator hn hq hx v‖ * ‖v‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hMn (norm_nonneg (sliceOperator hn hq hx v)),
      mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · exact h0.symm.trans_le (norm_nonneg _)
  · exact le_of_mul_le_mul_right h5 h0

end SeibergWitten.VortexLine
