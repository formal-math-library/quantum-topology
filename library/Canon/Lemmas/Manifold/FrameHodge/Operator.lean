/-
The signature operator of a frame between the Sobolev space `L²_1` and `L²`.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Smooth
import Canon.Lemmas.Manifold.FrameHodge.Basic
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.Manifold.SobolevEmbedding.Density
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces
import Canon.Lemmas.SpectralFlow.CompactResolvent.Maximal
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The signature operator on `L²_1`

On a closed three-manifold with a frame the signature operator `(g, b) ↦ (d* b, dg + ∗db)` from
`L²_1` to `L²` is self-adjoint with compact resolvent, and a weak solution of it with smooth
right hand side is smooth.

## Main definitions

* `Manifold.FrameHodge.signatureLp he`: the operator from `L²_1` to `L²`.
* `Manifold.FrameHodge.smoothJet he hF`: the jet of a smooth function.

## Main results

* `Manifold.FrameHodge.compactResolvent_signatureLp`: self-adjointness and compact resolvent.
* `Manifold.FrameHodge.exists_contMDiff_ae_eq_of_weak`: smoothness of weak solutions.
* `Manifold.FrameHodge.exists_jet_of_weak`: weak solutions are of class `L²_1`.
-/

open Set Filter Topology MeasureTheory Quaternion Module
open Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace Manifold.FrameHodge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

section Jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [BoundarylessManifold I M] [T2Space M] [CompleteSpace V] in
/-- A smooth function with its derivatives along the frame is square integrable. -/
theorem memLp_jet (he : IsLocalFrameOn I E ∞ e univ) {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) :
    MemLp (fun x => (F x, fun i => frameDeriv e i F x)) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (hF.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hF.of_le (by simp))
      le_rfl)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The element of `L²_1` of a smooth function. -/
def smoothJet (he : IsLocalFrameOn I E ∞ e univ) {F : M → V} (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) :
    ↥(frameSobolevJets V he) :=
  sobolevJetOf he (fun x => (F x, fun i => frameDeriv e i F x)) (memLp_jet he hF)
    fun i => isWeakFrameDeriv_frameDeriv he i (hF.of_le (by simp))

/-- The jet of a smooth function is the function with its derivatives. -/
theorem coeFn_smoothJet (he : IsLocalFrameOn I E ∞ e univ) {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) :
    ∀ᵐ x ∂frameVolume e, (smoothJet he hF).1 x = (F x, fun i => frameDeriv e i F x) :=
  sobolevJetOf_ae he _ _ _

/-- **The jets of smooth functions are dense in `L²_1`.** -/
theorem exists_seq_smoothJet_tendsto [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets V he)) :
    ∃ (w : ℕ → M → V) (hw : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)),
      Tendsto (fun n => smoothJet he (hw n)) atTop (𝓝 J) := by
  obtain ⟨w, hw, hw0, hwd⟩ := exists_seq_contMDiff_tendsto he
    (f := fun x => (J.1 x).1) (g := fun i x => (J.1 x).2 i)
    ((ContinuousLinearMap.fst ℝ V (Fin 3 → V)).comp_memLp' (Lp.memLp J.1))
    (fun i => ((ContinuousLinearMap.proj i : (Fin 3 → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (Fin 3 → V))).comp_memLp' (Lp.memLp J.1))
    fun i => J.2 i
  refine ⟨w, hw, tendsto_subtype_rng.2 ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_)⟩
  have hsum : Tendsto (fun n => eLpNorm (w n - fun x => (J.1 x).1) 2 (frameVolume e) +
      ∑ i, eLpNorm (frameDeriv e i (w n) - fun x => (J.1 x).2 i) 2 (frameVolume e)) atTop
      (𝓝 0) := by
    simpa using hw0.add (tendsto_finsetSum _ fun i _ => hwd i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    fun n => ?_
  have := isLocallyFiniteMeasure_frameVolume he
  set a : M → ℝ := fun x => ‖w n x - (J.1 x).1‖
  set b : Fin 3 → M → ℝ := fun i x => ‖frameDeriv e i (w n) x - (J.1 x).2 i‖
  have ha : AEStronglyMeasurable a (frameVolume e) :=
    ((hw n).continuous.aestronglyMeasurable.sub
      (continuous_fst.comp_aestronglyMeasurable (Lp.memLp J.1).1)).norm
  have hb : ∀ i, AEStronglyMeasurable (b i) (frameVolume e) := fun i =>
    ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
      ((hw n).of_le (by simp)) le_rfl).aestronglyMeasurable.sub
      (((continuous_apply i).comp continuous_snd).comp_aestronglyMeasurable (Lp.memLp J.1).1)).norm
  calc eLpNorm (⇑(smoothJet he (hw n)).1 - ⇑J.1) 2 (frameVolume e)
      ≤ eLpNorm (a + ∑ i, b i) 2 (frameVolume e) := by
        refine eLpNorm_mono_ae ?_
        filter_upwards [coeFn_smoothJet he (hw n)] with x hx
        have hnn : 0 ≤ a x + ∑ i, b i x :=
          add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)
        rw [Pi.sub_apply, hx, Pi.add_apply, Finset.sum_apply, Real.norm_of_nonneg hnn,
          Prod.norm_def]
        refine max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _)) ?_
        refine ((pi_norm_le_iff_of_nonneg hnn).2 fun i => ?_)
        exact (Finset.single_le_sum (f := fun i => b i x) (fun i _ => norm_nonneg _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ eLpNorm a 2 (frameVolume e) + eLpNorm (∑ i, b i) 2 (frameVolume e) :=
        eLpNorm_add_le ha (Finset.aestronglyMeasurable_sum _ fun i _ => hb i) one_le_two
    _ ≤ _ := add_le_add (eLpNorm_norm _).le
        ((eLpNorm_sum_le (fun i _ => hb i) one_le_two).trans (Finset.sum_le_sum fun i _ =>
          (eLpNorm_norm (frameDeriv e i (w n) - fun x => (J.1 x).2 i)).le))

end Jets

/-- The signature operator from `L²_1` to `L²`. -/
def signatureLp (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e) :=
  (exists_coefficientLp (ν := frameVolume e) (continuous_signatureAt he)).choose ∘L
    (frameSobolevJets ℍ[ℝ] he).subtypeL

omit [T2Space M] in
/-- The operator is the pointwise one on the jet. -/
theorem coeFn_signatureLp (he : IsLocalFrameOn I E ∞ e univ) (J : ↥(frameSobolevJets ℍ[ℝ] he)) :
    ⇑(signatureLp he J) =ᵐ[frameVolume e] fun x => signatureAt he x (J.1 x) :=
  (exists_coefficientLp (ν := frameVolume e) (continuous_signatureAt he)).choose_spec J.1

/-- The operator on the jet of a smooth function. -/
theorem signatureLp_smoothJet (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]}
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ⇑(signatureLp he (smoothJet he hq)) =ᵐ[frameVolume e] signature he q := by
  filter_upwards [coeFn_signatureLp he (smoothJet he hq), coeFn_smoothJet he hq] with x hx hx'
  rw [hx, hx']
  rfl

/-- **Symmetry on `L²_1`.** -/
theorem inner_signatureLp (he : IsLocalFrameOn I E ∞ e univ)
    (a b : ↥(frameSobolevJets ℍ[ℝ] he)) :
    ⟪signatureLp he a, SeibergWitten.jetValue he ℍ[ℝ] b⟫ =
      ⟪SeibergWitten.jetValue he ℍ[ℝ] a, signatureLp he b⟫ := by
  obtain ⟨p, hp, hpa⟩ := exists_seq_smoothJet_tendsto he a
  obtain ⟨q, hq, hqb⟩ := exists_seq_smoothJet_tendsto he b
  set T := signatureLp he
  set j := SeibergWitten.jetValue he ℍ[ℝ]
  have hc : ∀ A B : ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e),
      Tendsto (fun n => ⟪A (smoothJet he (hp n)), B (smoothJet he (hq n))⟫) atTop
        (𝓝 ⟪A a, B b⟫) := fun A B =>
    ((A.continuous.tendsto _).comp hpa).inner ((B.continuous.tendsto _).comp hqb)
  refine tendsto_nhds_unique (hc T j) ((hc j T).congr fun n => ?_)
  rw [L2.inner_def, L2.inner_def]
  have h1 := integral_inner_signature he (hp n) (hq n)
  refine Eq.trans (integral_congr_ae ?_) (h1.trans (integral_congr_ae ?_))
  · filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he (hp n)), coeFn_smoothJet he (hp n),
      signatureLp_smoothJet he (hq n)] with x h1 h2 h3
    rw [h3, h1, h2]
  · filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he (hq n)), coeFn_smoothJet he (hq n),
      signatureLp_smoothJet he (hp n)] with x h1 h2 h3
    rw [h3, h1, h2]

omit [T2Space M] [BoundarylessManifold I M] in
/-- The transpose of the part of order zero keeps square integrability. -/
theorem memLp_zeroOrderTranspose (he : IsLocalFrameOn I E ∞ e univ) {h : M → ℍ[ℝ]}
    (hh : MemLp h 2 (frameVolume e)) :
    MemLp (fun x => zeroOrderTranspose he x (h x)) 2 (frameVolume e) := by
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e)
    (contMDiff_zeroOrder he).2.continuous
  refine (memLp_congr_ae ?_).1 (Lp.memLp (T (hh.toLp h)))
  filter_upwards [hT (hh.toLp h), hh.coeFn_toLp] with x h1 h2
  rw [h1, h2]

omit [T2Space M] [BoundarylessManifold I M] in
/-- A square integrable field against a continuous one is integrable. -/
theorem integrable_inner_continuous (he : IsLocalFrameOn I E ∞ e univ) {v φ : M → ℍ[ℝ]}
    (hv : MemLp v 2 (frameVolume e)) (hφ : Continuous φ) :
    Integrable (fun x => ⟪v x, φ x⟫) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (hv.norm.integrable_mul ((hφ.norm).memLp_of_hasCompactSupport (p := 2)
    (HasCompactSupport.of_compactSpace _))).mono' (hv.1.inner hφ.aestronglyMeasurable)
    (ae_of_all _ fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) (v x) (φ x))

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A weak solution of the signature operator is one of the system of Dirac type. -/
theorem integral_dirac_of_weak (he : IsLocalFrameOn I E ∞ e univ) {h k : M → ℍ[ℝ]}
    (hweak : ∀ φ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      ∫ x, ⟪h x, signature he φ x⟫ ∂frameVolume e = ∫ x, ⟪k x, φ x⟫ ∂frameVolume e)
    (φ : M → ℍ[ℝ]) (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ∫ x, (⟪h x, ∑ i, unitMul i (frameDeriv e i φ x)⟫ +
        ⟪zeroOrderTranspose he x (h x), φ x⟫) ∂frameVolume e =
      ∫ x, ⟪k x, φ x⟫ ∂frameVolume e := by
  rw [← hweak φ hφ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [signature, signatureAt_apply, inner_add_right, inner_zeroOrderTranspose]

/-- **Smoothness of weak solutions.** -/
theorem exists_contMDiff_ae_eq_of_weak (he : IsLocalFrameOn I E ∞ e univ) {h k : M → ℍ[ℝ]}
    (hh : MemLp h 2 (frameVolume e)) (hk : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ k)
    (hweak : ∀ φ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      ∫ x, ⟪h x, signature he φ x⟫ ∂frameVolume e = ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) :
    ∃ q : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧ h =ᵐ[frameVolume e] q ∧
      ∀ x, signature he q x = k x := by
  obtain ⟨q, hq, hhq⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he inner_unitMul
    unitMul_comp (contMDiff_zeroOrder he).2 hh hk fun φ hφ _ => integral_dirac_of_weak he hweak φ hφ
  refine ⟨q, hq, hhq, ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hS := contMDiff_signature he hq
  set d : M → ℍ[ℝ] := fun x => signature he q x - k x
  have hd : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ d := hS.sub hk
  have h0 : ∫ x, ⟪d x, d x⟫ ∂frameVolume e = 0 := by
    have hsym : ∫ x, ⟪signature he q x, d x⟫ ∂frameVolume e = ∫ x, ⟪k x, d x⟫ ∂frameVolume e := by
      rw [← integral_inner_signature he hq hd, ← hweak d hd]
      exact integral_congr_ae (hhq.mono fun x hx => by simp only [hx])
    have hi : ∀ {a b : M → ℍ[ℝ]}, Continuous a → Continuous b →
        Integrable (fun x => ⟪a x, b x⟫) (frameVolume e) := fun ha hb =>
      (ha.inner hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [d, inner_sub_left]
    rw [integral_sub (hi hS.continuous hd.continuous) (hi hk.continuous hd.continuous)]
    exact sub_eq_zero.2 hsym
  have hae : (fun x => ⟪d x, d x⟫) =ᵐ[frameVolume e] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
      ((hd.continuous.inner hd.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).1 h0
  intro x
  have := congrFun ((hd.continuous.inner hd.continuous).ae_eq_iff_eq _ continuous_const |>.1 hae) x
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- **Regularity.**  A square integrable weak solution with square integrable right hand side is
of class `L²_1`, and a solution. -/
theorem exists_jet_of_weak (he : IsLocalFrameOn I E ∞ e univ) {h k : M → ℍ[ℝ]}
    (hh : MemLp h 2 (frameVolume e)) (hk : MemLp k 2 (frameVolume e))
    (hweak : ∀ φ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      ∫ x, ⟪h x, signature he φ x⟫ ∂frameVolume e = ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) :
    ∃ a : ↥(frameSobolevJets ℍ[ℝ] he), (∀ᵐ x ∂frameVolume e, (a.1 x).1 = h x) ∧
      ⇑(signatureLp he a) =ᵐ[frameVolume e] k := by
  have hk' := hk.sub (memLp_zeroOrderTranspose he hh)
  choose G hG hGw using fun i => FrameDiracType.exists_isWeakFrameDeriv_of_weakSolution he
    inner_unitMul unitMul_comp hh hk' (fun φ hφ => by
      have h1 := integral_dirac_of_weak he hweak φ hφ
      have hP : Continuous fun x => ∑ i, unitMul i (frameDeriv e i φ x) :=
        continuous_finsetSum _ fun i _ => (unitMul i).continuous.comp
          (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
            (hφ.of_le (by simp)) le_rfl)
      rw [integral_add (integrable_inner_continuous he hh hP)
        (integrable_inner_continuous he (memLp_zeroOrderTranspose he hh) hφ.continuous)] at h1
      simp only [Pi.sub_apply, inner_sub_left]
      rw [integral_sub (integrable_inner_continuous he hk hφ.continuous)
        (integrable_inner_continuous he (memLp_zeroOrderTranspose he hh) hφ.continuous), ← h1,
        add_sub_cancel_right]) i
  set F : M → ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) := fun x => (h x, fun i => G i x)
  have hF : MemLp F 2 (frameVolume e) := memLp_prod_iff.mpr ⟨hh, memLp_pi_iff.mpr hG⟩
  set a := sobolevJetOf he F hF hGw
  have ha : ∀ᵐ x ∂frameVolume e, (a.1 x).1 = h x := by
    filter_upwards [sobolevJetOf_ae he F hF hGw] with x hx
    rw [show a.1 x = F x from hx]
  refine ⟨a, ha, ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  set r := signatureLp he a - hk.toLp k
  have horth : ∀ (φ : M → ℍ[ℝ]) (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ),
      ⟪r, SeibergWitten.jetValue he ℍ[ℝ] (smoothJet he hφ)⟫ = 0 := by
    intro φ hφ
    rw [inner_sub_left, inner_signatureLp, sub_eq_zero, L2.inner_def, L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) ((hweak φ hφ).trans (integral_congr_ae ?_))
    · filter_upwards [SeibergWitten.coeFn_jetValue he a, ha, signatureLp_smoothJet he hφ]
        with x h1 h2 h3
      rw [h1, h2, h3]
    · filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he hφ), coeFn_smoothJet he hφ,
        hk.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]
  have hr0 : ∀ w : ℍ[ℝ], ∀ᵐ x ∂frameVolume e, ⟪r x, w⟫ = 0 := fun w => by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((MemLp.inner_const (Lp.memLp r) w).locallyIntegrable one_le_two) fun g hg _ => ?_
    have hgw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => g x • w := hg.smul contMDiff_const
    rw [← horth _ hgw, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he hgw),
      coeFn_smoothJet he hgw] with x h1 h2
    rw [h1, h2, real_inner_smul_right, smul_eq_mul]
  set bs := stdOrthonormalBasis ℝ ℍ[ℝ]
  filter_upwards [ae_all_iff.2 fun i => hr0 (bs i), Lp.coeFn_sub (signatureLp he a) (hk.toLp k),
    hk.coeFn_toLp] with x hx hs hkx
  have hz : r x = 0 := by
    rw [← bs.sum_repr' (r x)]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_comm, hx i, zero_smul]
  rw [← sub_eq_zero, ← hkx, ← hz, hs]
  rfl

/-- **The signature operator is self-adjoint with compact resolvent.** -/
theorem compactResolvent_signatureLp (he : IsLocalFrameOn I E ∞ e univ) :
    SpectralFlow.CompactResolvent (SeibergWitten.jetValue he ℍ[ℝ]) (signatureLp he) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e) he
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  refine SpectralFlow.CompactResolvent.of_maximal (SeibergWitten.isCompactOperator_jetValue he)
    (SeibergWitten.injective_jetValue he) (inner_signatureLp he) fun h k hweak => ?_
  obtain ⟨a, ha, hTa⟩ := exists_jet_of_weak he (Lp.memLp h) (Lp.memLp k) fun φ hφ => by
    have h1 := hweak (smoothJet he hφ)
    rw [L2.inner_def, L2.inner_def] at h1
    refine Eq.trans (integral_congr_ae ?_) (h1.trans (integral_congr_ae ?_))
    · filter_upwards [signatureLp_smoothJet he hφ] with x h1
      rw [h1]
    · filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he hφ),
        coeFn_smoothJet he hφ] with x h1 h2
      rw [h1, h2]
  refine ⟨a, Lp.ext ?_, Lp.ext hTa⟩
  filter_upwards [SeibergWitten.coeFn_jetValue he a, ha] with x h1 h2
  rw [h1, h2]

end Manifold.FrameHodge

end
