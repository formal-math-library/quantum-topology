/-
The parity of the turn defect is invariant along paths of frames and fields.
-/
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.FrameTransport.Family
import Canon.Lemmas.SeibergWitten.TurnDefect.Family
import Canon.Lemmas.SeibergWitten.TurnDefect.FieldIndependence
import Canon.Lemmas.SeibergWitten.TurnDefect.FrameKernel
import Canon.Lemmas.SpectralFlow.VaryingSymmetry

/-!
# Paths of frames and fields

Along a smooth path of frames and unit fields the halved operators at zero are pulled back to one
frame by the isometries which divide by the square root of the ratio of the volumes.  On forms and
functions they form a continuous family with multiples of the defect; on spinors they are replaced
by that of the first time, which is not seen by the flows.  Without defect the kernels keep their
dimension, and with the whole defect each operator commutes with a turn.  So the parity of the
first frame and field is that of the last.

## Main results

* `SeibergWitten.turnParity_eq_of_framePath`: one parity along a path.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding
  SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev J₃₂ : Type := V₈ × (Fin 3 → V₈)

/-- Maps of square integrable triples which commute at each point commute. -/
private theorem lp_map_comm {M : Type*} [MeasurableSpace M] {μ ν : Measure M} (hac : ν ≪ μ)
    {Φ : Lp TripleSpace 2 μ → Lp TripleSpace 2 ν} {A : Lp TripleSpace 2 μ → Lp TripleSpace 2 μ}
    {A' : Lp TripleSpace 2 ν → Lp TripleSpace 2 ν} {B C : M → V₈ → V₈}
    (hΦ : ∀ y, Φ y =ᵐ[ν] fun x => tripleEquiv (C x (tripleEquiv.symm (y x))))
    (hA : ∀ y, A y =ᵐ[μ] fun x => tripleEquiv (B x (tripleEquiv.symm (y x))))
    (hA' : ∀ y, A' y =ᵐ[ν] fun x => tripleEquiv (B x (tripleEquiv.symm (y x))))
    (h : ∀ x v, C x (B x v) = B x (C x v)) (y : Lp TripleSpace 2 μ) : Φ (A y) = A' (Φ y) := by
  refine Lp.ext ?_
  filter_upwards [hΦ (A y), hac.ae_le (hA y), hA' (Φ y), hΦ y] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, h]

/-- A glued operator commutes with a map which agrees off the range with one commuting with the
first operator, and commutes with the second. -/
private theorem glue_commute {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗] {j T₀ T₁ S : X →L[ℝ] 𝓗} (hj : Function.Injective j)
    (P : 𝓗 →L[ℝ] 𝓗) (PX : X →L[ℝ] X) (hjP : ∀ a, j (PX a) = P (j a)) (hPX : ∀ a, PX (PX a) = PX a)
    (R R₀ : 𝓗 ≃L[ℝ] 𝓗) (RX RX₀ : X → X) (hRj : ∀ a, j (RX a) = R (j a))
    (hRj₀ : ∀ a, j (RX₀ a) = R₀ (j a)) (hPR : ∀ y, P (R y) = R (P y))
    (hsame : ∀ y, P y = 0 → R y = R₀ y) (hoff : ∀ b, PX b = 0 → T₁ b = T₀ b)
    (hTP : ∀ a, T₁ (PX a) = P (T₁ a)) (hTt : ∀ a, T₁ (RX₀ a) = R₀ (T₁ a))
    (hSt : ∀ a, S (RX a) = R (S a)) (a : X) :
    (T₀ ∘L (ContinuousLinearMap.id ℝ X - PX) + S ∘L PX) (RX a) =
      R ((T₀ ∘L (ContinuousLinearMap.id ℝ X - PX) + S ∘L PX) a) := by
  have hPRX : PX (RX a) = RX (PX a) := hj (by rw [hjP, hRj, hRj, hjP, hPR])
  have hb : PX (a - PX a) = 0 := by simp [hPX]
  have hPb : P (j (a - PX a)) = 0 := by rw [← hjP, hb, map_zero]
  have h1 : j (RX₀ (a - PX a)) = R (j (a - PX a)) := (hRj₀ _).trans (hsame _ hPb).symm
  have hsub : RX a - RX (PX a) = RX₀ (a - PX a) := hj (by
    rw [h1]
    simp only [map_sub, hRj])
  have hPX₀ : PX (RX₀ (a - PX a)) = 0 := by
    rw [← hsub, map_sub, ← hPRX, hPX, sub_self]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_add R]
  rw [hPRX, hsub, hSt (PX a), ← hoff _ hPX₀, ← hoff _ hb, hTt (a - PX a),
    ← hsame (T₁ (a - PX a)) (by rw [← hTP, hb, map_zero])]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

/-- The factor which makes the change of volume an isometry. -/
private def volumeWeight (he : IsLocalFrameOn I E ∞ e univ)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (x : M) : ℝ :=
  (√(frameRatio he e' x))⁻¹

/-- Multiplication of triples by a number, linear in it. -/
private def scaleMap : ℝ →L[ℝ] V₈ →L[ℝ] V₈ := ContinuousLinearMap.lsmul ℝ ℝ

/-- The part of the pulled back operator which comes from a matrix and a part of order zero. -/
private def jetSymbol (A : Fin 3 → Fin 3 → ℝ) (w : ℝ) (dw : Fin 3 → ℝ) (K : V₈ →L[ℝ] V₈) :
    J₃₂ →L[ℝ] V₈ :=
  scaleMap w⁻¹ ∘L formProj ∘L
    (∑ i, (tripleClifford i).toContinuousLinearMap ∘L
        (scaleMap w ∘L ∑ k, scaleMap (A i k) ∘L
            (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.snd ℝ V₈ _) +
          scaleMap (dw i) ∘L ContinuousLinearMap.fst ℝ V₈ _) +
      K ∘L scaleMap w ∘L ContinuousLinearMap.fst ℝ V₈ _)

/-- It depends continuously on its arguments. -/
private theorem continuous_jetSymbol {Y : Type*} [TopologicalSpace Y]
    {A : Y → Fin 3 → Fin 3 → ℝ} {w : Y → ℝ} {dw : Y → Fin 3 → ℝ} {K : Y → V₈ →L[ℝ] V₈}
    (hA : ∀ i k, Continuous fun p => A p i k) (hw : Continuous w) (hw0 : ∀ p, w p ≠ 0)
    (hdw : ∀ i, Continuous fun p => dw p i) (hK : Continuous K) :
    Continuous fun p => jetSymbol (A p) (w p) (dw p) (K p) :=
  (scaleMap.continuous.comp (hw.inv₀ hw0)).clm_comp (continuous_const.clm_comp
    ((continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      (((scaleMap.continuous.comp hw).clm_comp (continuous_finsetSum _ fun k _ =>
          (scaleMap.continuous.comp (hA i k)).clm_comp continuous_const)).add
        ((scaleMap.continuous.comp (hdw i)).clm_comp continuous_const))).add
      (hK.clm_comp ((scaleMap.continuous.comp hw).clm_comp continuous_const))))

/-- The pulled back operator on forms and functions, as a map of jets of the first frame. -/
private def formSymbol (he' : IsLocalFrameOn I E ∞ e' univ) (A : Fin 3 → Fin 3 → ℝ) (w : ℝ)
    (dw : Fin 3 → ℝ) (q : M → Fin 3 → ℝ) (s : ℝ) (x : M) : J₃₂ →L[ℝ] V₈ :=
  jetSymbol A w dw (formBase he' x + scaleMap s ∘L turnDefect he' q x)

/-- The values of the operators of a smooth family of frames and fields depend continuously on
the time, the multiple and the point. -/
private theorem continuous_formSymbol_family (he : IsLocalFrameOn I E ∞ e univ)
    {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x} (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    (hw : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M => volumeWeight he (e' p.1) p.2)
    {Q : ℝ → M → Fin 3 → ℝ}
    (hQ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => Q p.1 p.2) :
    Continuous fun p : (ℝ × ℝ) × M => (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
      formSymbol (he' p.1.1) (frameMatrix he (e' p.1.1) p.2) (volumeWeight he (e' p.1.1) p.2)
        (fun i => frameDeriv (e' p.1.1) i (volumeWeight he (e' p.1.1)) p.2) (Q p.1.1)
        p.1.2 p.2 := by
  let π₁ : (ℝ × ℝ) × M → ℝ × M := fun p => (p.1.1, p.2)
  have hπ : Continuous π₁ := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hdw : ∀ i, Continuous fun p : (ℝ × ℝ) × M =>
      frameDeriv (e' p.1.1) i (volumeWeight he (e' p.1.1)) p.2 := fun i =>
    Continuous.comp
      (g := fun p : ℝ × M => frameDeriv (e' p.1) i (volumeWeight he (e' p.1)) p.2) (f := π₁)
      (contMDiff_frameDeriv_family' he hA i (F := fun t => volumeWeight he (e' t)) hw).continuous
      hπ
  have hB : Continuous fun p : (ℝ × ℝ) × M => formBase (he' p.1.1) p.2 :=
    Continuous.comp (g := fun p : ℝ × M => formBase (he' p.1) p.2) (f := π₁)
      (continuous_formBase_family he he' hA) hπ
  have hC : Continuous fun p : (ℝ × ℝ) × M => turnDefect (he' p.1.1) (Q p.1.1) p.2 :=
    Continuous.comp (g := fun p : ℝ × M => turnDefect (he' p.1) (Q p.1) p.2) (f := π₁)
      (continuous_turnDefect_family he he' hA hQ) hπ
  refine continuous_const.clm_comp (continuous_jetSymbol
    (fun i k => Continuous.comp (g := fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i k) (f := π₁)
      (hA i k).continuous hπ)
    (Continuous.comp (g := fun p : ℝ × M => volumeWeight he (e' p.1) p.2) (f := π₁)
      hw.continuous hπ) (fun p => ?_) hdw
    (hB.add ((scaleMap.continuous.comp (continuous_snd.comp continuous_fst)).clm_comp hC)))
  exact (inv_pos.2 (Real.sqrt_pos.2 (frameRatio_pos he (he' p.1.1) p.2))).ne'

omit [FiniteDimensional ℝ E] in
/-- The scaled operator at zero on jets without spinor. -/
private theorem scaledSymbol_zero_formProj (he : IsLocalFrameOn I E ∞ e univ) (x : M) (v : V₈)
    (dv : Fin 3 → V₈) :
    scaledSymbol he u x 0 (formProj v, fun i => formProj (dv i)) =
      formProj (∑ i, tripleClifford i (dv i) + formBase he x v) := by
  refine Prod.ext ?_ ?_
  · simp [scaledSymbol, linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, spinorSMul,
      clifford]
  · rw [scaledSymbol_zero_snd, formProj_apply]
    simp [tripleClifford_apply, formBase_apply, Prod.snd_sum]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The isometry between the triples of two frames, with its action on jets. -/
private theorem exists_scalarTransport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hw : ContMDiff I 𝓘(ℝ) ∞ (volumeWeight he e')) :
    ∃ (W : Lp TripleSpace 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (WX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')),
      (∀ a, tripleIncl he' (WX a) = W (tripleIncl he a)) ∧
      (∀ y : Lp TripleSpace 2 (frameVolume e), W y =ᵐ[frameVolume e'] fun x =>
        tripleEquiv (volumeWeight he e' x • tripleEquiv.symm (y x))) ∧
      (∀ z : Lp TripleSpace 2 (frameVolume e'), W.symm z =ᵐ[frameVolume e] fun x =>
        tripleEquiv ((volumeWeight he e' x)⁻¹ • tripleEquiv.symm (z x))) ∧
      ∀ a, ∀ᵐ x ∂frameVolume e', (WX a).1 x =
        (volumeWeight he e' x • (a.1 x).1, fun i =>
          volumeWeight he e' x • ∑ k, frameMatrix he e' x i k • (a.1 x).2 k +
            frameDeriv e' i (volumeWeight he e') x • (a.1 x).1) := by
  have hpos : ∀ x, 0 < volumeWeight he e' x := fun x =>
    inv_pos.2 (Real.sqrt_pos.2 (frameRatio_pos he he' x))
  obtain ⟨Φ, ΦX, hΦ, hΦX, hj⟩ := exists_tripleTransport he he'
    (B := fun x => ContinuousLinearMap.lsmul ℝ ℝ (volumeWeight he e' x))
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V₈ →L[ℝ] V₈).contMDiff.comp hw)
    fun x v v' h => smul_right_injective V₈ (hpos x).ne' h
  have hiso : ∀ y z, ⟪Φ y, Φ z⟫ = ⟪y, z⟫ := fun y z => by
    have h0 : ∀ y : Lp TripleSpace 2 (frameVolume e),
        ⇑((Φ : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e')) y) =ᵐ[frameVolume e'] fun x =>
          tripleConj (ContinuousLinearMap.lsmul ℝ ℝ (√(frameRatio he e' x))⁻¹) (y x) := fun y => by
      rw [ContinuousLinearEquiv.coe_coe]
      exact hΦ y
    simpa only [ContinuousLinearEquiv.coe_coe] using inner_tripleTransport_scalar he he' h0 y z
  refine ⟨Φ.toLinearEquiv.isometryOfInner hiso, ΦX, hj, hΦ, fun z => ?_, fun a => ?_⟩
  · obtain ⟨y, rfl⟩ := (Φ.toLinearEquiv.isometryOfInner hiso).surjective z
    rw [LinearIsometryEquiv.symm_apply_apply]
    filter_upwards [(frameVolume_absolutelyContinuous_of_frames he' he).ae_le (hΦ y)] with x hx
    rw [show (Φ.toLinearEquiv.isometryOfInner hiso y : M → TripleSpace) x = _ from hx]
    simp [tripleConj_apply, smul_smul, inv_mul_cancel₀ (hpos x).ne']
  · filter_upwards [hΦX a] with x hx
    rw [hx]
    have hd : ∀ i, frameDeriv e' i
        (fun y => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V₈ →L[ℝ] V₈) (volumeWeight he e' y)) x =
        ContinuousLinearMap.lsmul ℝ ℝ (frameDeriv e' i (volumeWeight he e') x) := fun i =>
      frameDeriv_clm_apply e' i _ (hw.mdifferentiableAt (by simp))
    refine Prod.ext rfl (funext fun i => ?_)
    simp [jetTransportAt, hd, Finset.smul_sum, smul_comm (volumeWeight he e' x)]

/-- The halved operators at zero with a multiple of the defect, pointwise. -/
private theorem coeFn_halved (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    (s : ℝ) (b : ↥(frameSobolevJets V₈ he)) :
    congruence (defectFamily hE he hu hq (0, s)) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap b
      =ᵐ[frameVolume e] fun x =>
        tripleEquiv (scaledSymbol he u x 0 (b.1 x) + s • turnDefect he q x (b.1 x).1) := by
  filter_upwards [hadj (defectFamily hE he hu hq (0, s) (ΦX b)),
    coeFn_defectFamily_zero hE he hu hq s (ΦX b), hΦX b] with x h1 h2 h3
  refine h1.trans ?_
  rw [h2, h3]
  have h22 : ∀ z : V₈, scaleFunction 2⁻¹ (scaleFunction 2 z) = z := fun z => by simp
  have h22' : ∀ z : V₈, scaleFunction 2 (scaleFunction 2⁻¹ z) = z := fun z => by simp
  simp only [halveFunction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ← map_smul tripleEquiv, ← map_add, h22']
  rw [map_add (scaleFunction 2⁻¹), map_smul (scaleFunction 2⁻¹), h22]
  rfl

/-- The properties of operators on the first frame which come from those of another frame. -/
private structure IsPullback (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (n : Fin 3 → ℝ) {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he))
    (S : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)) : Prop where
  continuous : Continuous S
  compactResolvent : ∀ s, SpectralFlow.CompactResolvent (tripleIncl he) (S s)
  flow : turnParity hE he' hu' hq = (SpectralFlow.segmentFlow (tripleIncl he) S 0 1).negOnePow
  reduced : ∀ s a, S s (PX a) = tripleProj (frameVolume e) formProj (S s a)
  constant : ∀ s a, S s (a - PX a) = S 0 (a - PX a)
  apply_formProj : ∀ s a, S s (PX a) =ᵐ[frameVolume e] fun x => tripleEquiv (formSymbol he'
    (frameMatrix he e' x) (volumeWeight he e' x)
    (fun i => frameDeriv e' i (volumeWeight he e') x) q s x (a.1 x))
  turn : ∀ (R : Lp TripleSpace 2 (frameVolume e) → Lp TripleSpace 2 (frameVolume e))
    (RX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
    (∀ y, R y =ᵐ[frameVolume e] fun x =>
      tripleEquiv (turnPair (n, q x) (tripleEquiv.symm (y x)))) →
    (∀ a, tripleIncl he (RX a) = R (tripleIncl he a)) → ∀ a, S 1 (RX a) = R (S 1 a)
  kernel : finrank ℝ ↥((LinearMap.ker (S 0 :
      ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))).map
      (tripleIncl he : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) ⊓
    LinearMap.ker (LinearMap.id - (tripleProj (frameVolume e) formProj :
      Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)))) =
    finrank ℝ (formKernel hE he' hu')

/-- The kernels on forms and functions correspond. -/
private theorem finrank_pullback_kernel (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (V : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e'))
    (VX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he'))
    (hV : ∀ a, tripleIncl he' (VX a) = V (tripleIncl he a))
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hjP : ∀ a, tripleIncl he (PX a) = tripleProj (frameVolume e) formProj (tripleIncl he a))
    {PX' : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hjP' : ∀ a, tripleIncl he' (PX' a) = tripleProj (frameVolume e') formProj (tripleIncl he' a))
    (hVP : ∀ a, VX (PX a) = PX' (VX a))
    {S : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hS : ∀ a, S a = 0 ↔ linearizationL hE he' hu' 0 (VX a) = 0) :
    finrank ℝ ↥((LinearMap.ker (S :
          ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))).map
          (tripleIncl he : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) ⊓
        LinearMap.ker (LinearMap.id - (tripleProj (frameVolume e) formProj :
          Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)))) =
      finrank ℝ (formKernel hE he' hu') := by
  have hfix : ∀ a, PX' (VX a) = VX a ↔ PX a = a := fun a => by rw [← hVP, VX.injective.eq_iff]
  refine (LinearEquiv.finrank_map_eq V.toLinearEquiv _).symm.trans (congrArg (fun K : Submodule ℝ
    (Lp TripleSpace 2 (frameVolume e')) => finrank ℝ K) (le_antisymm ?_ ?_))
  · rintro _ ⟨_, ⟨⟨a, ha, rfl⟩, hfa⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero, ← hjP] at ha hfa
    refine ⟨⟨VX a, (hS a).1 ha, hV a⟩, ?_⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero]
    show V (tripleIncl he a) = tripleProj (frameVolume e') formProj (V (tripleIncl he a))
    rw [← hV, ← hjP', (hfix a).2 (injective_tripleIncl he hfa.symm)]
  · rintro _ ⟨⟨c, hc, rfl⟩, hfc⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero, ← hjP'] at hc hfc
    obtain ⟨a, rfl⟩ := VX.surjective c
    refine ⟨tripleIncl he a, ⟨⟨a, (hS a).2 hc, rfl⟩, ?_⟩, (hV a).symm⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero, ← hjP]
    rw [(hfix a).1 (injective_tripleIncl he' hfc.symm)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The pulled back operator on a jet of forms and functions. -/
private theorem scaledSymbol_transport (he' : IsLocalFrameOn I E ∞ e' univ) (x : M)
    (A : Fin 3 → Fin 3 → ℝ) (w : ℝ) (dw : Fin 3 → ℝ) (q : M → Fin 3 → ℝ) (s : ℝ) (v : V₈)
    (dv : Fin 3 → V₈) :
    w⁻¹ • (scaledSymbol he' u' x 0 (w • formProj v,
        fun i => w • ∑ k, A i k • formProj (dv k) + dw i • formProj v) +
      s • turnDefect he' q x (w • formProj v)) = formSymbol he' A w dw q s x (v, dv) := by
  set z : V₈ := w • v
  set dz : Fin 3 → V₈ := fun i => w • ∑ k, A i k • dv k + dw i • v
  have hjet : ∀ i, w • ∑ k, A i k • formProj (dv k) + dw i • formProj v = formProj (dz i) :=
    fun i => by simp only [dz, map_add, map_smul, map_sum]
  simp only [hjet]
  rw [← map_smul formProj w v]
  rw [turnDefect_snd_congr he' (v := formProj z) (w := z) (by simp),
    scaledSymbol_zero_formProj he']
  have hd : turnDefect he' q x z = formProj (turnDefect he' q x z) := by
    ext <;> simp [turnDefect_fst]
  rw [hd, ← map_smul formProj s, ← map_add formProj, add_assoc]
  simp only [formSymbol, jetSymbol, scaleMap, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', sum_apply, z, dz, map_add, map_smul]
  module

/-- The halved operators are reduced by forms and functions, and constant off them. -/
private theorem halved_formProj (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hPX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (PX a).1 x = (formProj (a.1 x).1, fun i => formProj ((a.1 x).2 i))) :
    (∀ b, ΦX (PX b) = PX (ΦX b)) ∧
    ∀ s b, congruence (defectFamily hE he hu hq (0, s)) Φ.toContinuousLinearMap
          ΦX.toContinuousLinearMap (PX b) =
        tripleProj (frameVolume e) formProj (congruence (defectFamily hE he hu hq (0, s))
          Φ.toContinuousLinearMap ΦX.toContinuousLinearMap b) ∧
      congruence (defectFamily hE he hu hq (0, s)) Φ.toContinuousLinearMap
          ΦX.toContinuousLinearMap (b - PX b) =
        congruence (defectFamily hE he hu hq (0, 0)) Φ.toContinuousLinearMap
          ΦX.toContinuousLinearMap (b - PX b) := by
  have hcomm : ∀ b, ΦX (PX b) = PX (ΦX b) := fun b => Subtype.ext (Lp.ext (by
    filter_upwards [hΦX (PX b), hPX b, hPX (ΦX b), hΦX b] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp))
  have hval : ∀ s b, congruence (defectFamily hE he hu hq (0, s)) Φ.toContinuousLinearMap
      ΦX.toContinuousLinearMap b = ContinuousLinearMap.adjoint Φ.toContinuousLinearMap
        (defectFamily hE he hu hq (0, s) (ΦX b)) := fun _ _ => rfl
  refine ⟨hcomm, fun s b => ⟨?_, ?_⟩⟩
  · simp only [hval, hcomm, defectFamily_formProj hE he hu hu hq hPX]
    exact lp_map_comm Measure.AbsolutelyContinuous.rfl (C := fun _ => scaleFunction 2⁻¹)
      (B := fun _ => formProj) (fun y => hadj y) (fun y => coeFn_tripleProj _ _ y)
      (fun y => coeFn_tripleProj _ _ y) (fun x v => by simp) _
  · simp only [hval, map_sub ΦX, hcomm]
    exact congrArg _ (defectFamily_sub_formProj hE he hu hq hPX s _)

/-- The adjoint of an equivalence is injective. -/
private theorem injective_adjoint_equiv {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (Φ : X ≃L[ℝ] Y) :
    Function.Injective (ContinuousLinearMap.adjoint Φ.toContinuousLinearMap) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ext_inner_right ℝ fun w => ?_
  obtain ⟨y, rfl⟩ := Φ.surjective w
  rw [inner_zero_left, show ⟪z, Φ y⟫ = _ from
    (ContinuousLinearMap.adjoint_inner_left Φ.toContinuousLinearMap y z).symm, hz,
    inner_zero_left]

/-- The pulled back halved operators on forms and functions, pointwise. -/
private theorem coeFn_pullback_formProj (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    {W : Lp TripleSpace 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {WX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hWs : ∀ z : Lp TripleSpace 2 (frameVolume e'), W.symm z =ᵐ[frameVolume e] fun x =>
      tripleEquiv ((volumeWeight he e' x)⁻¹ • tripleEquiv.symm (z x)))
    (hWX : ∀ a, ∀ᵐ x ∂frameVolume e', (WX a).1 x =
      (volumeWeight he e' x • (a.1 x).1, fun i =>
        volumeWeight he e' x • ∑ k, frameMatrix he e' x i k • (a.1 x).2 k +
          frameDeriv e' i (volumeWeight he e') x • (a.1 x).1))
    {Φ : Lp TripleSpace 2 (frameVolume e') ≃L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {ΦX : ↥(frameSobolevJets V₈ he') ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e'),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e']
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e', (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hPX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (PX a).1 x = (formProj (a.1 x).1, fun i => formProj ((a.1 x).2 i)))
    (s : ℝ) (a : ↥(frameSobolevJets V₈ he)) :
    W.symm (congruence (defectFamily hE he' hu' hq (0, s)) Φ.toContinuousLinearMap
        ΦX.toContinuousLinearMap (WX (PX a))) =ᵐ[frameVolume e] fun x => tripleEquiv
      (formSymbol he' (frameMatrix he e' x) (volumeWeight he e' x)
        (fun i => frameDeriv e' i (volumeWeight he e') x) q s x (a.1 x)) := by
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  filter_upwards [hWs (congruence (defectFamily hE he' hu' hq (0, s)) Φ.toContinuousLinearMap
      ΦX.toContinuousLinearMap (WX (PX a))),
    hac'.ae_le (coeFn_halved hE he' hu' hq hadj hΦX s (WX (PX a))),
    hac'.ae_le (hWX (PX a)), hPX a] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg tripleEquiv (scaledSymbol_transport he' x _ _ _ q s _ _)

/-- The pulled back halved operator with the whole defect commutes with the turn. -/
private theorem pullback_turn (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {n : Fin 3 → ℝ} (hdir : direction he' u' = fun _ => n)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    {W : Lp TripleSpace 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {WX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hWj : ∀ a, tripleIncl he' (WX a) = W (tripleIncl he a))
    (hW : ∀ y : Lp TripleSpace 2 (frameVolume e), W y =ᵐ[frameVolume e'] fun x =>
      tripleEquiv (volumeWeight he e' x • tripleEquiv.symm (y x)))
    {Φ : Lp TripleSpace 2 (frameVolume e') ≃L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {ΦX : ↥(frameSobolevJets V₈ he') ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e'),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e']
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e', (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    (R : Lp TripleSpace 2 (frameVolume e) → Lp TripleSpace 2 (frameVolume e))
    (RX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he))
    (hR : ∀ y, R y =ᵐ[frameVolume e] fun x =>
      tripleEquiv (turnPair (n, q x) (tripleEquiv.symm (y x))))
    (hRj : ∀ a, tripleIncl he (RX a) = R (tripleIncl he a)) (a : ↥(frameSobolevJets V₈ he)) :
    W.symm (congruence (defectFamily hE he' hu' hq (0, 1)) Φ.toContinuousLinearMap
        ΦX.toContinuousLinearMap (WX (RX a))) =
      R (W.symm (congruence (defectFamily hE he' hu' hq (0, 1)) Φ.toContinuousLinearMap
        ΦX.toContinuousLinearMap (WX a))) := by
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  obtain ⟨R', RX', -, hRj', hR', hRX'⟩ := exists_turnTransport he' hu' hq hq1
  have hWR : ∀ y, W (R y) = R' (W y) := lp_map_comm hac
    (C := fun x v => volumeWeight he e' x • v) (B := fun x => turnPair (n, q x))
    (fun y => hW y) hR (fun y => by simpa [hdir] using hR' y)
    fun x v => (map_smul (turnPair (n, q x)) _ v).symm
  have hWX : WX (RX a) = RX' (WX a) :=
    injective_tripleIncl he' (by rw [hWj, hRj, hWR, ← hWj, hRj'])
  refine W.injective ?_
  simp only [hWR, LinearIsometryEquiv.apply_symm_apply, hWX]
  exact congruence_defectFamily_turn hE he' hu' hq hq1 hadj hΦX hR' hRX' (isTurned_zero he') _

omit [T2Space M] [CompactSpace M] in
/-- A congruence without flow followed by an isometry keeps continuity, compact resolvent and the
flow. -/
private theorem segmentFlow_pullback (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    {Φ : Lp TripleSpace 2 (frameVolume e') ≃L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {ΦX : ↥(frameSobolevJets V₈ he') ≃L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hΦj : ∀ b, tripleIncl he' (ΦX b) = Φ (tripleIncl he' b))
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e'))) Φ.toContinuousLinearMap) ∧
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he')) ΦX.toContinuousLinearMap))
    (W : Lp TripleSpace 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e'))
    (WX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he'))
    (hWj : ∀ a, tripleIncl he' (WX a) = W (tripleIncl he a))
    {T : ℝ → ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hT : Continuous T) (hcr : ∀ s, SpectralFlow.CompactResolvent (tripleIncl he') (T s)) :
    ∃ S : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      Continuous S ∧ (∀ s, SpectralFlow.CompactResolvent (tripleIncl he) (S s)) ∧
      SpectralFlow.segmentFlow (tripleIncl he) S 0 1 =
        SpectralFlow.segmentFlow (tripleIncl he') T 0 1 ∧
      ∀ s a, S s a = W.symm
        (congruence (T s) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap (WX a)) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := completeSpace_frameSobolevJets (V := V₈) he'
  obtain ⟨C, hC⟩ : ∃ C : ℝ → ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e'),
      C = fun s => congruence (T s) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap := ⟨_, rfl⟩
  have hCcont : ContinuousOn C univ := by
    rw [hC]
    exact hT.continuousOn.congruence continuousOn_const continuousOn_const
  have hCcr : ∀ s ∈ univ, SpectralFlow.CompactResolvent (tripleIncl he') (C s) := fun s _ => by
    rw [hC]
    exact compactResolvent_congruence (hcr s) Φ ΦX hΦj
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      S = fun s => congruence (C s) (W : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e'))
        (WX : _ →L[ℝ] ↥(frameSobolevJets V₈ he')) := ⟨_, rfl⟩
  have hScont : Continuous S := by
    rw [hS, ← continuousOn_univ]
    exact hCcont.congruence continuousOn_const continuousOn_const
  have hScr : ∀ s, SpectralFlow.CompactResolvent (tripleIncl he) (S s) := fun s => by
    rw [hS]
    exact compactResolvent_congruence (hCcr s trivial) W.toContinuousLinearEquiv WX hWj
  have hflow : SpectralFlow.segmentFlow (tripleIncl he) S 0 1 =
      SpectralFlow.segmentFlow (tripleIncl he') T 0 1 := by
    rw [hS, SpectralFlow.CompactResolvent.segmentFlow_congruence_isometry convex_univ hCcont hCcr W
      WX hWj trivial trivial, hC, segmentFlow_congruence_eq he' hΦj hseg hT hcr]
  refine ⟨S, hScont, hScr, hflow, fun s a => ?_⟩
  rw [← show C s = congruence (T s) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap from
    congrFun hC s, congrFun hS s]
  simp [congruence, LinearIsometryEquiv.adjoint_eq_symm]

/-- **The halved operators of a frame pulled back to another one.** -/
private theorem exists_pullback (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {n : Fin 3 → ℝ} (hdir : direction he' u' = fun _ => n)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (hw : ContMDiff I 𝓘(ℝ) ∞ (volumeWeight he e'))
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hjP : ∀ a, tripleIncl he (PX a) = tripleProj (frameVolume e) formProj (tripleIncl he a))
    (hPX : ∀ a, ∀ᵐ x ∂frameVolume e,
      (PX a).1 x = (formProj (a.1 x).1, fun i => formProj ((a.1 x).2 i))) :
    ∃ S, IsPullback hE he he' hu' n hq PX S := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := completeSpace_frameSobolevJets (V := V₈) he'
  obtain ⟨W, WX, hWj, hW, hWs, hWX⟩ := exists_scalarTransport he he' hw
  obtain ⟨Φ, ΦX, hadj, hΦX, hΦj, hseg⟩ := exists_halving (e := e') he'
  obtain ⟨PX', hjP', hPX'⟩ := exists_jetProj he' formProj
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have hac' := frameVolume_absolutelyContinuous_of_frames he' he
  obtain ⟨S, hScont, hScr, hflow, hSa⟩ := segmentFlow_pullback he he' hΦj hseg W WX hWj
    (T := fun s => defectFamily hE he' hu' hq (0, s))
    ((continuous_defectFamily hE he' hu' hq).comp (continuous_const.prodMk continuous_id))
    (fun s => compactResolvent_defectFamily hE he' hu' hq hq1 (0, s))
  have hcomm : ∀ y, W (tripleProj (frameVolume e) formProj y) =
      tripleProj (frameVolume e') formProj (W y) :=
    lp_map_comm hac (C := fun x v => volumeWeight he e' x • v) (B := fun _ => formProj)
      (fun y => hW y) (fun y => coeFn_tripleProj _ _ y) (fun y => coeFn_tripleProj _ _ y)
      fun x v => (map_smul formProj _ v).symm
  have hWPX : ∀ a, WX (PX a) = PX' (WX a) := fun a =>
    injective_tripleIncl he' (by rw [hWj, hjP, hcomm, ← hWj, hjP'])
  obtain ⟨hΦPX, hCP⟩ := halved_formProj hE he' hu' hq hadj hΦX hPX'
  refine ⟨S, ⟨hScont, hScr, ?_, fun s a => ?_, fun s a => ?_, fun s a => ?_,
    fun R RX hR hRj a => ?_, ?_⟩⟩
  · rw [hflow]
    refine congrArg Int.negOnePow (SpectralFlow.segmentFlow_congr _ fun t => ?_)
    simp [AffineMap.lineMap_apply_module]
  · refine W.injective ?_
    simp only [hcomm, hSa, LinearIsometryEquiv.apply_symm_apply, hWPX]
    exact (hCP s _).1
  · simp only [hSa, map_sub WX, hWPX]
    exact congrArg _ (hCP s _).2
  · simp only [hSa]
    exact coeFn_pullback_formProj hE he he' hu' hq hWs hWX hadj hΦX hPX s a
  · simp only [hSa]
    exact pullback_turn hE he he' hu' hdir hq hq1 hWj hW hadj hΦX R RX hR hRj a
  · refine finrank_pullback_kernel hE he he' hu' (W.toContinuousLinearEquiv.trans Φ) (WX.trans ΦX)
      (fun a => by
        simp only [ContinuousLinearEquiv.trans_apply, hΦj, hWj,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv]) hjP hjP'
      (fun a => by simp only [ContinuousLinearEquiv.trans_apply, hWPX, hΦPX]) fun a => ?_
    simp only [hSa, ContinuousLinearEquiv.trans_apply, congruence, ContinuousLinearMap.comp_apply,
      defectFamily_zero,
      map_eq_zero_iff _ W.symm.injective, map_eq_zero_iff _ (injective_adjoint_equiv Φ)]
    rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The factors of a smooth family of frames form a smooth family. -/
private theorem contMDiff_volumeWeight_family {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
    (hdet : ∀ t x, 0 < (frameMatrix he (e' t) x).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M => volumeWeight he (e' p.1) p.2 := fun p =>
  ((Real.contDiffAt_sqrt (frameRatio_pos he (he' p.1) p.2).ne').inv
    (Real.sqrt_ne_zero'.2 (frameRatio_pos he (he' p.1) p.2))).comp_contMDiffAt
      (f := fun p : ℝ × M => frameRatio he (e' p.1) p.2) (contMDiff_frameRatio_family he hdet hA p)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The first field of a frame is smooth without zeros. -/
private theorem frame_zero_field {f : Fin 3 → (x : M) → TangentSpace I x}
    (hf : IsLocalFrameOn I E ∞ f univ) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, f 0 x⟩ : TangentBundle I M)) ∧ ∀ x, f 0 x ≠ 0 :=
  ⟨contMDiff_totalSpace_of_isLocalFrameOn hf 0,
    fun x => (hf.linearIndependent (mem_univ x)).ne_zero 0⟩

omit [T2Space M] [CompactSpace M] in
/-- The flow of the glued operators at one time is the flow of the pulled back ones. -/
private theorem segmentFlow_glue_eq (he : IsLocalFrameOn I E ∞ e univ)
    (PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he))
    (hjP : ∀ a, tripleIncl he (PX a) = tripleProj (frameVolume e) formProj (tripleIncl he a))
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : SpectralFlow.CompactResolvent (tripleIncl he) T)
    (hTP : ∀ a, T (PX a) = tripleProj (frameVolume e) formProj (T a))
    {S : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hS : Continuous S) (hScr : ∀ s, SpectralFlow.CompactResolvent (tripleIncl he) (S s))
    (hSP : ∀ s a, S s (PX a) = tripleProj (frameVolume e) formProj (S s a))
    (hSk : ∀ s a, S s (a - PX a) = S 0 (a - PX a)) :
    SpectralFlow.segmentFlow (tripleIncl he)
        (fun s : ℝ => T ∘L (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he) - PX) + S s ∘L PX)
        0 1 =
      SpectralFlow.segmentFlow (tripleIncl he) S 0 1 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨P, hPdef⟩ : ∃ P, P = tripleProj (frameVolume e) formProj := ⟨_, rfl⟩
  rw [← hPdef] at hjP hTP hSP
  have hP : ∀ v, P (P v) = P v := by
    rw [hPdef]
    exact tripleProj_tripleProj _ fun w => by simp
  have hPs : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫ := by
    rw [hPdef]
    exact inner_tripleProj _ fun v w => by simp [inner_tripleEquiv 0, spinorInner]
  have hPX : ∀ a, PX (PX a) = PX a := fun a => hT.injective (by rw [hjP, hjP, hP])
  refine segmentFlow_eq_of_reducing P PX hP hPs hjP convex_univ
    (continuous_const.add (hS.clm_comp continuous_const)).continuousOn
    (fun s _ => compactResolvent_glue P PX hP hPs hjP hT (hScr s) hTP (hSP s))
    (fun s _ => hScr s) (fun s _ a => ?_) (fun s _ a => hSP s a)
    (fun s _ a => by simp [hPX]) trivial trivial (fun s _ a => by simp [hPX])
    (fun s _ a => hSk s a)
  simp [hPX, map_sub, hTP, hSP, hP]

/-- The glued operator with the whole defect commutes with a turn. -/
private theorem exists_turn_glue (he : IsLocalFrameOn I E ∞ e univ)
    (PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he))
    (hjP : ∀ a, tripleIncl he (PX a) = tripleProj (frameVolume e) formProj (tripleIncl he a))
    {S₀ : ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hS₀k : ∀ s a, S₀ s (a - PX a) = S₀ 0 (a - PX a))
    (hS₀P : ∀ s a, S₀ s (PX a) = tripleProj (frameVolume e) formProj (S₀ s a))
    {S : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {q₀ q : M → Fin 3 → ℝ} (hq₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₀)
    (hq₀1 : ∀ x, q₀ x ⬝ᵥ q₀ x = 1) (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (hS₀t : ∀ (R : Lp TripleSpace 2 (frameVolume e) → Lp TripleSpace 2 (frameVolume e))
      (RX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
      (∀ y, R y =ᵐ[frameVolume e] fun x =>
        tripleEquiv (turnPair (Pi.single 0 1, q₀ x) (tripleEquiv.symm (y x)))) →
      (∀ a, tripleIncl he (RX a) = R (tripleIncl he a)) → ∀ a, S₀ 1 (RX a) = R (S₀ 1 a))
    (hSt : ∀ (R : Lp TripleSpace 2 (frameVolume e) → Lp TripleSpace 2 (frameVolume e))
      (RX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
      (∀ y, R y =ᵐ[frameVolume e] fun x =>
        tripleEquiv (turnPair (Pi.single 0 1, q x) (tripleEquiv.symm (y x)))) →
      (∀ a, tripleIncl he (RX a) = R (tripleIncl he a)) → ∀ a, S (RX a) = R (S a)) :
    ∃ (J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (JX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)), (∀ v, J (J v) = -v) ∧
      (∀ a, tripleIncl he (JX a) = J (tripleIncl he a)) ∧
      ∀ a, (S₀ 0 ∘L (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he) - PX) + S ∘L PX) (JX a) =
        J ((S₀ 0 ∘L (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he) - PX) + S ∘L PX) a) := by
  have hinj := injective_tripleIncl (I := I) he
  have hPX : ∀ a, PX (PX a) = PX a := fun a => hinj (by
    rw [hjP, hjP, tripleProj_tripleProj _ fun w => by simp])
  obtain ⟨R, RX, hR2, hRj, hR, -⟩ := exists_turnTransport he (frame_zero_field he) hq hq1
  obtain ⟨R₀, RX₀, -, hRj₀, hR₀, -⟩ := exists_turnTransport he (frame_zero_field he) hq₀ hq₀1
  rw [direction_frame_eq he 0] at hR hR₀
  refine ⟨R.toLinearEquiv.toLinearMap, RX, hR2, hRj, glue_commute hinj _ PX hjP hPX R R₀ RX RX₀
    hRj hRj₀ (fun y => ?_) (fun y hy => ?_) (fun b hb => by simpa [hb] using hS₀k 1 b) (hS₀P 1)
    (hS₀t (fun y => R₀ y) RX₀ hR₀ hRj₀) (hSt (fun y => R y) RX hR hRj)⟩
  · exact (lp_map_comm Measure.AbsolutelyContinuous.rfl
      (C := fun x => turnPair (Pi.single 0 1, q x)) (B := fun _ => formProj) hR
      (fun y => coeFn_tripleProj _ _ y) (fun y => coeFn_tripleProj _ _ y)
      (fun x v => by simp [turnPair_apply, spinorSMul]) y).symm
  · refine Lp.ext ?_
    filter_upwards [hR y, hR₀ y, coeFn_tripleProj (frameVolume e) formProj y,
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3 h4
    rw [hy, h4] at h3
    have h0 := tripleEquiv.injective (h3.symm.trans (map_zero tripleEquiv).symm)
    simp only [formProj_apply, Prod.ext_iff, Prod.fst_zero, true_and] at h0
    rw [h1, h2]
    simp [turnPair_apply, h0.1, h0.2]

omit [BorelSpace M] [T2Space M] in
/-- Operators given by a field of maps of jets depend continuously on it. -/
private theorem continuous_of_tripleEquiv_apply {Y X : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure M} (ι : X →L[ℝ] Lp J₃₂ 2 μ)
    (D : Y → X →L[ℝ] Lp TripleSpace 2 μ) (k : Y × M → J₃₂ →L[ℝ] V₈)
    (hk : Continuous fun p => (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L k p)
    (hD : ∀ y a, D y a =ᵐ[μ] fun x => tripleEquiv (k (y, x) (ι a x))) : Continuous D :=
  continuous_of_coeFn_apply ι D hk fun y a => hD y a

/-- **Frames and fields joined by a smooth path have one parity**, whatever the fields of the
spinor bundles. -/
theorem turnParity_eq_of_framePath (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x} (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
    (hdet : ∀ t x, 0 < (frameMatrix he (e' t) x).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {Q : ℝ → M → Fin 3 → ℝ}
    (hQ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => Q p.1 p.2)
    (hQ1 : ∀ s x, Q s x ⬝ᵥ Q s x = 1) (h₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (Q 0))
    (h₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (Q 1)) :
    turnParity hE (he' 0) hu h₀ = turnParity hE (he' 1) hu' h₁ := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hw := contMDiff_volumeWeight_family he he' hdet hA
  have hslice : ∀ t : ℝ, ContMDiff I (𝓘(ℝ).prod I) ∞ fun x : M => (t, x) := fun t =>
    contMDiff_const.prodMk contMDiff_id
  have hQs : ∀ t, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (Q t) := fun t => hQ.comp (hslice t)
  obtain ⟨PX, hjP, hPXv⟩ := exists_jetProj he formProj
  have hP : ∀ v, tripleProj (frameVolume e) formProj (tripleProj (frameVolume e) formProj v) =
      tripleProj (frameVolume e) formProj v := tripleProj_tripleProj _ fun w => by simp
  have hPs : ∀ v w, ⟪tripleProj (frameVolume e) formProj v, w⟫ =
      ⟪v, tripleProj (frameVolume e) formProj w⟫ :=
    inner_tripleProj _ fun v w => by simp [inner_tripleEquiv 0, spinorInner]
  have hwt : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (volumeWeight he (e' t)) := fun t =>
    (ContMDiff.comp (g := fun p : ℝ × M => volumeWeight he (e' p.1) p.2)
      (f := fun x : M => (t, x)) hw (hslice t)).congr fun x => rfl
  choose S hS using fun t => exists_pullback hE he (he' t) (frame_zero_field (he' t))
    (direction_frame_eq (he' t) 0) (hQs t) (hQ1 t) (hwt t) hjP hPXv
  -- spinors are frozen at the first time
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      ∀ p, G p = S 0 0 ∘L (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he) - PX) +
        S p.1 p.2 ∘L PX :=
    ⟨_, fun _ => rfl⟩
  have hGcont : Continuous G := by
    rw [funext hG]
    exact continuous_const.add (continuous_of_tripleEquiv_apply
      (Submodule.subtypeL (frameSobolevJets V₈ he)) (fun p => S p.1 p.2 ∘L PX)
      (fun p : (ℝ × ℝ) × M => formSymbol (he' p.1.1) (frameMatrix he (e' p.1.1) p.2)
        (volumeWeight he (e' p.1.1) p.2)
        (fun i => frameDeriv (e' p.1.1) i (volumeWeight he (e' p.1.1)) p.2) (Q p.1.1) p.1.2 p.2)
      (continuous_formSymbol_family he he' hA hw hQ) fun p a => by
        filter_upwards [(hS p.1).apply_formProj p.2 a] with x hx
        simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hx)
  have hGcr : ∀ p, SpectralFlow.CompactResolvent (tripleIncl he) (G p) := fun p => by
    rw [hG]
    exact compactResolvent_glue _ PX hP hPs hjP ((hS 0).compactResolvent 0)
      ((hS p.1).compactResolvent p.2) ((hS 0).reduced 0) ((hS p.1).reduced p.2)
  have hleg : ∀ t, (SpectralFlow.segmentFlow (tripleIncl he) G (t, 0) (t, 1)).negOnePow =
      turnParity hE (he' t) (frame_zero_field (he' t)) (hQs t) := fun t => by
    rw [(hS t).flow, ← segmentFlow_glue_eq he PX hjP ((hS 0).compactResolvent 0)
      ((hS 0).reduced 0) (hS t).continuous (hS t).compactResolvent (hS t).reduced (hS t).constant]
    refine congrArg Int.negOnePow (SpectralFlow.segmentFlow_congr _ fun r => ?_)
    simp [hG, AffineMap.lineMap_apply_module, ← add_mul]
  have hzero : SpectralFlow.segmentFlow (tripleIncl he) G (0, 0) (1, 0) = 0 := by
    refine segmentFlow_eq_zero convex_univ hGcont.continuousOn (fun p _ => hGcr p) trivial trivial
      fun r _ => ?_
    simp only [hG, AffineMap.lineMap_apply_module, smul_eq_mul, mul_one, mul_zero,
      Prod.mk_add_mk, Prod.smul_mk, zero_add, add_zero]
    refine (eigenCount_glue _ PX hP hjP ((hS 0).compactResolvent 0) ((hS r).compactResolvent 0)
      ((hS 0).reduced 0) ((hS r).reduced 0)).trans ((congrArg (_ + ·) ?_).trans
        (eigenCount_glue _ PX hP hjP ((hS 0).compactResolvent 0) ((hS 0).compactResolvent 0)
          ((hS 0).reduced 0) ((hS 0).reduced 0)).symm)
    exact (hS r).kernel.trans ((finrank_formKernel_eq hE (he' r) (he' 0)
      (frame_zero_field (he' r)) (frame_zero_field (he' 0))).trans (hS 0).kernel.symm)
  have heven : Even (SpectralFlow.segmentFlow (tripleIncl he) G (0, 1) (1, 1)) := by
    refine SpectralFlow.GapResolvent.even_segmentFlow_of_forall_exists convex_univ
      hGcont.continuousOn one_pos (fun p _ => (hGcr p).gapResolvent 1) trivial trivial fun r _ => ?_
    have hline : AffineMap.lineMap ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ)) r = (r, (1 : ℝ)) := by
      simp [AffineMap.lineMap_apply_module]
    rw [hline, hG]
    exact exists_turn_glue he PX hjP (hS 0).constant (hS 0).reduced (hQs 0) (hQ1 0) (hQs r)
      (hQ1 r) (hS 0).turn (hS r).turn
  have hsum := (segmentFlow_add convex_univ hGcont.continuousOn (fun p _ => hGcr p)
      (x := ((0 : ℝ), (0 : ℝ))) trivial (y := ((0 : ℝ), (1 : ℝ))) trivial
      (z := ((1 : ℝ), (1 : ℝ))) trivial).trans
    (segmentFlow_add convex_univ hGcont.continuousOn (fun p _ => hGcr p)
      (x := ((0 : ℝ), (0 : ℝ))) trivial (y := ((1 : ℝ), (0 : ℝ))) trivial
      (z := ((1 : ℝ), (1 : ℝ))) trivial).symm
  rw [hzero, zero_add] at hsum
  rw [turnParity_eq_of_field hE (he' 0) hu (frame_zero_field (he' 0)) h₀ (hQ1 0),
    turnParity_eq_of_field hE (he' 1) hu' (frame_zero_field (he' 1)) h₁ (hQ1 1), ← hleg 0, ← hleg 1,
    ← hsum, Int.negOnePow_add, Int.negOnePow_even _ heven, mul_one]

end SeibergWitten

end
