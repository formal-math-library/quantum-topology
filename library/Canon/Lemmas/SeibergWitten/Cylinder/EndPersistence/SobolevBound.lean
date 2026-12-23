/-
The embedding of `L²_1` in `L⁴` on the piece with cylindrical ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.NeckFamily
import Canon.Lemmas.SeibergWitten.Cylinder.EndTransfer
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SobolevBound

/-!
# The Sobolev inequality on a manifold with cylindrical ends

The piece with cylindrical ends of a manifold with a collar is exhausted by long necks.  A jet
on the piece, cut off by the cut-offs of a neck, is a jet of the closed manifold, of norm
larger by a factor tending to one, and the cut-offs tend to one at every point.  So by Fatou's
lemma a bound of the `L⁴` norm by the `L²_1` norm, the same for all long necks, holds with the
same constant on the piece.

## Main results

* `SeibergWitten.Cylinder.IsCollar.eLpNorm_four_endFrame_le`: from a bound on long necks.
* `SeibergWitten.Cylinder.IsCollar.exists_eLpNorm_four_le_endFrame`: the inequality.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopology V]

/-- **The Sobolev inequality on the piece with cylindrical ends**, with the constant of the
long necks. -/
theorem IsCollar.eLpNorm_four_endFrame_le (hU : IsCollar he u U τ) {S : ℝ≥0}
    (hS : ∀ᶠ n : ℝ in atTop, ∀ J : ↥(frameSobolevJets V
        (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n))),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume (stretchFrame U τ (cappedProfile n) e)) ≤
        S * ENNReal.ofReal ‖J‖)
    (J : ↥(frameSobolevJets V hU.isLocalFrameOn_endFrame)) :
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume (endFrame hU)) ≤ S * ENNReal.ofReal ‖J‖ := by
  rcases isEmpty_or_nonempty (endPiece hU) with h | h
  · rw [eLpNorm_congr_ae (g := 0) (ae_of_all _ fun x => isEmptyElim x), eLpNorm_zero]
    exact zero_le
  have : SigmaCompactSpace (endPiece hU) := by
    refine ⟨⟨fun k => {x | endExhaustion U τ (x : M) ≤ k}, fun k => hU.isCompact_endExhaustion_le k,
      eq_univ_of_forall fun x => ?_⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (endExhaustion U τ (x : M))
    exact mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨N₀, j, δ, χ, χ', ψ, -, hδ, hj, hone⟩ := hU.exists_neckFamily
  have hval : AEStronglyMeasurable (fun x => (J.1 x).1) (frameVolume (endFrame hU)) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J.1)
  -- the bound of the jet cut off by a neck
  have hcut : ∀ᶠ n : ℝ in atTop,
      eLpNorm (fun x => χ n x • (J.1 x).1) 4 (frameVolume (endFrame hU)) ≤
        S * ENNReal.ofReal ((1 + δ n) * ‖J‖) ∧
      AEStronglyMeasurable (fun x => χ n x • (J.1 x).1) (frameVolume (endFrame hU)) := by
    filter_upwards [eventually_ge_atTop N₀, hS] with n hn hSn
    obtain ⟨-, hid, hcut, -, -⟩ := hj n hn
    set he' := hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)
    obtain ⟨C, hC, hC'⟩ := hid.symm.exists_cutJets (he := hU.isLocalFrameOn_endFrame) (he' := he')
      (V := V) hcut.contMDiff' hcut.tsupport_subset' hcut.nonneg hcut.abs_le
      hcut.abs_frameDeriv_le
    have hm : MemLp (fun y => ((C J).1 y).1) 4
        (frameVolume (stretchFrame U τ (cappedProfile n) e)) :=
      ⟨continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (C J).1),
        (hSn (C J)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
    refine ⟨?_, hcut.contMDiff.continuous.aestronglyMeasurable.smul hval⟩
    calc eLpNorm (fun x => χ n x • (J.1 x).1) 4 (frameVolume (endFrame hU))
        = eLpNorm ((j n).source.indicator ((fun y => ((C J).1 y).1) ∘ j n)) 4
            (frameVolume (endFrame hU)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [hid.ae_eq_comp (hC' J)] with x hx
          by_cases hxs : x ∈ (j n).source
          · rw [indicator_of_mem hxs, Function.comp_apply, hx hxs, (j n).left_inv hxs,
              hcut.apply_eq x hxs]
          · rw [indicator_of_notMem hxs, hcut.eq_zero hxs, zero_smul]
      _ ≤ eLpNorm (fun y => ((C J).1 y).1) 4
            (frameVolume (stretchFrame U τ (cappedProfile n) e)) :=
          (hid.memLp_indicator_comp hm).2
      _ ≤ S * ENNReal.ofReal ‖C J‖ := hSn (C J)
      _ ≤ S * ENNReal.ofReal ((1 + δ n) * ‖J‖) := by
          gcongr
          exact (C.le_opNorm J).trans (by gcongr)
  -- Fatou's lemma along the natural numbers
  obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hcut)
  have hto : Tendsto (fun i : ℕ => ((i + k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => (hk (i + k) (Nat.le_add_left k i)).2) _
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ?_)).trans ?_
  · filter_upwards [hto.eventually (hone {x} isCompact_singleton)] with i hi
    rw [(hi x (mem_singleton x)).self_of_nhds, one_smul]
  refine (liminf_le_liminf (Eventually.of_forall fun i =>
    (hk (i + k) (Nat.le_add_left k i)).1)).trans (le_of_eq (Tendsto.liminf_eq ?_))
  have h1 : Tendsto (fun i : ℕ => (1 + δ ((i + k : ℕ) : ℝ)) * ‖J‖) atTop (𝓝 ‖J‖) := by
    simpa using ((hδ.comp hto).const_add 1).mul_const ‖J‖
  exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr ENNReal.coe_ne_top)

omit [SecondCountableTopology V] in
/-- **`L²_1` embeds in `L⁴` on the piece with cylindrical ends.** -/
theorem IsCollar.exists_eLpNorm_four_le_endFrame [FiniteDimensional ℝ V]
    (hU : IsCollar he u U τ) (hE : Module.finrank ℝ E = 3) :
    ∃ S : ℝ≥0, ∀ J : ↥(frameSobolevJets V hU.isLocalFrameOn_endFrame),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume (endFrame hU)) ≤ S * ENNReal.ofReal ‖J‖ := by
  have := FiniteDimensional.proper ℝ V
  obtain ⟨S, hS0, hS⟩ := hU.exists_eLpNorm_four_le_stretchFrame (V := V) hE
  refine ⟨S.toNNReal, hU.eLpNorm_four_endFrame_le (Eventually.of_forall fun n J =>
    (hS _ (isNeckProfile_cappedProfile n) J).trans (le_of_eq ?_))⟩
  rw [ENNReal.ofReal_mul hS0, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal S hS0]

end SeibergWitten.Cylinder
