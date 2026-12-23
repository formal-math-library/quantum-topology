/-
The parity sign of a zero of the family is the sign of its monopole.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Sign.FrameCongruence
import Canon.Lemmas.SeibergWitten.Invariance.Sign.GaugeColumn
import Canon.Lemmas.SeibergWitten.Invariance.Sign.SliceFlow

/-!
# The signs at the zeros of the family

At a zero of the family which is carried to a non-degenerate monopole of the frame at its time,
with positive definite matrix in the reference frame, the parity of the flow of the bordered
derivatives from a reference time is the sign of the monopole.

## Main results

* `SeibergWitten.PathData.exists_isTripleFamily`: the congruent operators have the blocks.
* `SeibergWitten.PathData.paritySign_eq_monopoleSign`: the signs agree.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

namespace PathData

variable (P : PathData he u)

/-- **The congruent operators of the frame at time `t`** have the blocks of the linearised
operators. -/
theorem exists_isTripleFamily (hE : finrank ℝ E = 3) (t : ℝ)
    (hpos : ∀ x, (frameMatrix he (P.frame t) x).PosDef)
    {N : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hN : ∀ J, ∀ᵐ x ∂frameVolume e,
      (N J).1 x = (pairToTriple (J.1 x).1, fun i => pairToTriple ((J.1 x).2 i)))
    {F : ↥(frameSobolevJets ℝ he) →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i))) :
    ∃ (T : Configuration he →
        ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (K : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e)),
      (∀ c, T c = T 0 + K c) ∧ (∀ c, IsCompactOperator (K c)) ∧ P.IsTripleFamily t T N F ∧
      ∀ (c : Configuration he) (c' : Configuration (P.isFrame t)),
        (∀ᵐ x ∂frameVolume (P.frame t), c'.1 x = transportJet he (P.frame t) x (c.1 x)) →
        monopoleSign (P.isFrame t) (P.field t) c' =
          ((SpectralFlow.segmentFlow (tripleIncl he) T 0 c).negOnePow : ℤˣ) := by
  obtain ⟨T, ⟨K, hK, hKc⟩, hcr, hTe, hsign⟩ :=
    exists_frameCongruence hE he (P.isFrame t) hpos (P.field_regular t)
  have hdir := P.direction_eq t
  refine ⟨T, K, hK, hKc, ⟨hcr, fun c k y => ?_, inner_gaugeColumn_function hTe hdir hF,
    fun w y hy => ?_, fun w hw => gaugeColumn_zero_eq_zero hTe hdir hF hw, fun c G hG w => ?_⟩,
    hsign⟩
  · exact inner_frameOperator_pairToTriple hTe hdir (P.det_pos t) hN (P.lin_eq t) (P.quad_eq t)
      c k y
  · rw [real_inner_comm]
    exact inner_gaugeColumn_zero_spinor hTe hdir hF hy w
  · exact ⟨inner_gaugeColumn_nonneg hTe hdir hF hG w,
      fun h => eq_zero_of_inner_gaugeColumn_eq_zero hTe hdir hpos hF hG h⟩

/-- The constant of the line as a multiple of the constant function one. -/
theorem eq_neg_smul_one {κ : ℝ} {w : ↥(frameSobolevJets ℝ he)}
    (hw : ∀ᵐ x ∂frameVolume e, (w.1 x).1 = -κ) :
    w = (-κ) • FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const := by
  refine sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_)
  filter_upwards [Lp.coeFn_sub w.1 ((-κ) • (FrameHodge.smoothJet he
      (F := fun _ : M => (1 : ℝ)) contMDiff_const).1), hw,
    Lp.coeFn_smul (-κ) (FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const).1,
    FrameHodge.coeFn_smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const] with x h1 h2 h3 h4
  rw [show (w - (-κ) • FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const).1 x
    = _ from h1, Pi.sub_apply, h3, Pi.smul_apply, h4, Prod.fst_sub, h2]
  simp

/-- **The parity sign of a non-degenerate zero is the sign of its monopole.** -/
theorem paritySign_eq_monopoleSign [ConnectedSpace M] (hE : finrank ℝ E = 3)
    {J : sliceTarget he →L[ℝ] sliceTarget he}
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    (hskew : ∀ y y', ⟪J y, y'⟫ = -⟪y, J y'⟫) (hcube : ∀ y, J (J (J y)) = -J y)
    {JD : coclosedSlice he →L[ℝ] coclosedSlice he}
    (hlift : ∀ f, sliceIncl he (JD f) = J (sliceIncl he f))
    (a : ℝ) {z : ℝ × coclosedSlice he} (hz : P.family z = 0)
    (hpos : ∀ x, (frameMatrix he (P.frame z.1) x).PosDef)
    {c' : Configuration (P.isFrame z.1)}
    (hc' : ∀ᵐ x ∂frameVolume (P.frame z.1),
      c'.1 x = transportJet he (P.frame z.1) x (z.2.1.1 x))
    (hnd : IsNondegenerate (P.isFrame z.1) (P.field z.1) (P.pert z.1) c') :
    paritySign (sliceIncl he) J (spaceDeriv P.family) (a, 0) (z, 0, 1) =
      monopoleSign (P.isFrame z.1) (P.field z.1) c' := by
  obtain ⟨t, p⟩ := z
  obtain ⟨ι, ιX, π, hι, hincl, hιX, hπ⟩ := exists_sliceSplitting he
  obtain ⟨N, hN⟩ := exists_jetComp he pairToTriple
  obtain ⟨F, hF⟩ := exists_jetComp he functionTriple
  obtain ⟨q, hq⟩ := exists_jetComp he functionPart
  obtain ⟨Q, hQ⟩ := exists_jetComp he tripleToPair
  obtain ⟨w₁, hw₁e, hw₁, hval⟩ := exists_constant_functionTriple hιX hF hq
  obtain ⟨G, hG⟩ := exists_gaugeJetDirection hE he P.base_regular p.1
  obtain ⟨T, K, hK, hKc, hT, hsign⟩ := P.exists_isTripleFamily hE t hpos hN hF
  rw [P.paritySign_eq_pairFlow hJ hlift hE hskew hcube
      (fun z => P.compactResolvent_spaceDeriv hE z) a t p, hsign p.1 c' hc',
    P.segmentFlow_eq_pairFlow t hJ hlift hG hz hc' hnd hT hN hF hq hQ hι hincl hιX hπ hw₁e hw₁
      hK hE hKc (inv_pos.2 (Real.sqrt_pos.2 (frameVolume_real_univ_pos he)))
      (eq_neg_smul_one hval)]

end PathData

end SeibergWitten
