/-
The kernel of the derivative of the family at a non-degenerate zero.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Family
import Canon.Lemmas.SeibergWitten.Invariance.GaugeJet
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks
import Canon.Lemmas.SeibergWitten.Invariance.Sign.FrameCongruence

/-!
# The kernel at a non-degenerate zero

At a zero `(t, x)` which is carried to a non-degenerate monopole the derivative of the equations
annihilates only the directions `G f = (f ψ n, 2 df)` of the gauge orbit.  Indeed, if `w` is
annihilated, the operator of triples takes some `(k, f)` to `w`, so the derivative takes `k` to the
weighted image of `w - G f`; by symmetry and orthogonality to the orbit it follows that `w = G f`.
On the slice this leaves the phase direction.

## Main results

* `SeibergWitten.PathData.exists_gauge_eq_of_valueDeriv_eq_zero`: the kernel of the derivative.
* `SeibergWitten.PathData.phase_ne_zero_of_isNondegenerate`: the phase moves the zero.
* `SeibergWitten.PathData.eq_zero_of_spaceDeriv_add_phase`: the kernel on the slice.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- **The operator on a transported triple**: the operator on its pair and the direction of the
orbit of its function. -/
theorem tripleToPair_linearizationSymbol_jetTransportAt (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    tripleToPair (linearizationSymbol he' u' x ψ a
        (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x J)) =
      tripleToPair (linearizationSymbol he' u' x ψ a (pairJetToTriple (transportJet he e' x
          (tripleToPair J.1, fun i => tripleToPair (J.2 i))))) +
        (J.1.2.2 • (ψ * imQ (direction he' u' x)),
          fun m => 2 * ∑ l, frameMatrix he e' x m l * (J.2 l).2.2) := by
  have hsum : jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x J =
      pairJetToTriple (transportJet he e' x (tripleToPair J.1, fun i => tripleToPair (J.2 i))) +
        ((0, 0, J.1.2.2), fun i => (0, 0, ∑ l, frameMatrix he e' x i l * (J.2 l).2.2)) := by
    rw [jetTransportAt_tripleFrame he he']
    simp [transportJet, Prod.ext_iff, funext_iff]
  rw [hsum]
  refine (congrArg tripleToPair ((linearizationAt he' u' x ψ a).map_add _ _)).trans ?_
  rw [map_add]
  exact congrArg₂ (· + ·) rfl
    (congrArg tripleToPair (linearizationSymbol_functionJet he' x ψ a _ _))

omit [FiniteDimensional ℝ E] in
/-- The pair part of a triple taken to a transported pair, in the variables of the first frame. -/
theorem tripleToPair_eq_sub_gauge (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdir : direction he' u' = direction he u) (x : M)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
    (w : ℍ[ℝ] × (Fin 3 → ℝ))
    (h : linearizationSymbol he' u' x ψ a
      (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x J) =
        tripleFrame (frameMatrix he e' x) (pairToTriple w)) :
    tripleToPair (linearizationSymbol he' u' x ψ a (pairJetToTriple (transportJet he e' x
        (tripleToPair J.1, fun i => tripleToPair (J.2 i))))) =
      ((w - (J.1.2.2 • (ψ * imQ (direction he u x)), (2 : ℝ) • fun l => (J.2 l).2.2)).1,
        (frameMatrix he e' x).mulVec
          (w - (J.1.2.2 • (ψ * imQ (direction he u x)), (2 : ℝ) • fun l => (J.2 l).2.2)).2) := by
  have h1 := congrArg tripleToPair h
  rw [tripleToPair_linearizationSymbol_jetTransportAt he he', ← eq_sub_iff_add_eq] at h1
  rw [h1, hdir]
  refine Prod.ext ?_ (funext fun m => ?_)
  · simp
  · simp [Matrix.mulVec, dotProduct, mul_sub, Fin.sum_univ_three]
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- At a non-degenerate configuration the operator on triples is a bijection. -/
theorem bijective_linearizationL_of_isNondegenerate (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c : Configuration he}
    (hc : IsNondegenerate he u η c) :
    Function.Bijective (linearizationL hE he hu (jetValueFour hE he _ c)) := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  set d := jetValueFour hE he (ℍ[ℝ] × (Fin 3 → ℝ)) c
  have hd : (d : M → ℍ[ℝ] × (Fin 3 → ℝ)) =ᵐ[frameVolume e]
      fun x => ((c.1 x).1.1, (c.1 x).1.2) := coeFn_jetValueFour hE he c
  have hinj : Function.Injective (linearizationL hE he hu d - (0 : ℝ) • tripleIncl he) := by
    rw [zero_smul, sub_zero]
    refine fun J K hJK => hc.2.2.1 ?_
    rw [← tripleGerm_linearizationL hE he hu d hd J, ← tripleGerm_linearizationL hE he hu d hd K]
    exact congrArg (tripleGerm (frameVolume e)) hJK
  have h := (compactResolvent_linearizationL hE he hu d).bijective_of_injective hinj
  rwa [zero_smul, sub_zero] at h

/-- The invertible field of two frames of positive determinant is injective on triples. -/
theorem injective_tripleFrame {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    Function.Injective (tripleFrame A) := fun a b hab => by
  simp only [tripleFrame_apply, Prod.ext_iff] at hab
  exact Prod.ext hab.1 (Prod.ext (Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA.ne')) hab.2.1) hab.2.2)

section Transport

variable (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
  (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
  (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
  (hdir : direction he' u' = direction he u)
  {c : Configuration he} {c' : Configuration he'}
  (hc' : ∀ᵐ x ∂frameVolume e', c'.1 x = transportJet he e' x (c.1 x))
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hnd : IsNondegenerate he' u' η c')
  {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
  (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
    ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))

include hdet hu' hdir hc' hnd hG in
/-- A function whose direction of the orbit vanishes is zero. -/
theorem eq_zero_of_gaugeJetDirection_eq_zero (hE : finrank ℝ E = 3)
    {f : ↥(frameSobolevJets ℝ he)} (hf : G f = 0) : f = 0 := by
  obtain ⟨Φ, X, -, hX, -⟩ := exists_tripleTransport he he' (contMDiff_tripleFrame he he')
    fun x => injective_tripleFrame (hdet x)
  obtain ⟨κ, hκ⟩ := exists_jetComp he ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
    (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ))
  have hac := frameVolume_absolutelyContinuous_of_frames he he'
  have h0 : linearizationL hE he' hu' (jetValueFour hE he' _ c') (X (κ f)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_linearizationL hE he' hu' (jetValueFour hE he' _ c') (X (κ f)),
      Lp.coeFn_zero TripleSpace 2 (frameVolume e'), coeFn_jetValueFour hE he' c', hc', hX (κ f),
      hac.ae_le (hκ f), hac.ae_le (hG f),
      hac.ae_le (Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e))]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [hf, h8, Pi.zero_apply, eq_comm, Prod.mk_eq_zero, smul_eq_zero_iff_right two_ne_zero] at h7
    have h9 : jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x ((κ f).1 x) =
        ((0, 0, (f.1 x).1), fun _ => (0, 0, 0)) := by
      rw [h6, jetTransportAt_tripleFrame he he']
      simp [h7.2, Prod.ext_iff, funext_iff]
    rw [h1, h2, h3, h5, h9, Pi.zero_apply, linearizationSymbol_functionJet he', h4, hdir]
    simp [transportJet, h7.1, Prod.ext_iff, funext_iff]
  have h1 := (bijective_linearizationL_of_isNondegenerate hE he' hu' hnd).1
    (h0.trans (map_zero _).symm)
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he f ?_
  have h2 : κ f = 0 := X.map_eq_zero_iff.1 h1
  filter_upwards [hκ f, Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ×
    (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) 2 (frameVolume e)] with x h3 h4
  rw [h2, show ((0 : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))).1 x = 0 from h4] at h3
  exact (congrArg (fun p => p.1.2.2) h3).symm

include hdet hu' hc' hnd in
/-- Every pair is reached by the operator on a transported triple. -/
theorem exists_linearizationSymbol_eq_tripleFrame (hE : finrank ℝ E = 3) (w : Configuration he) :
    ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he), ∀ᵐ x ∂frameVolume e,
      linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)) =
        tripleFrame (frameMatrix he e' x) (pairToTriple (w.1 x).1) := by
  obtain ⟨Φ, X, hΦ, hX, -⟩ := exists_tripleTransport he he' (contMDiff_tripleFrame he he')
    fun x => injective_tripleFrame (hdet x)
  obtain ⟨K, hK⟩ := (bijective_linearizationL_of_isNondegenerate hE he' hu' hnd).2
    (Φ (pairEmbedding (frameVolume e) (jetValue he _ w)))
  obtain ⟨J, rfl⟩ := X.surjective K
  refine ⟨J, ?_⟩
  have hac := (frameVolume_absolutelyContinuous_of_frames he' he).ae_le
  filter_upwards [hac (coeFn_linearizationL hE he' hu' (jetValueFour hE he' _ c') (X J)),
    hac (coeFn_jetValueFour hE he' c'), hac hc', hac (hX J),
    hac (hΦ (pairEmbedding (frameVolume e) (jetValue he _ w))),
    ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
      (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) w), coeFn_jetValue he w]
    with x h2 h3 h4 h5 h6 h7 h8
  rw [hK, h6, h3, h5, h4] at h2
  rw [show pairEmbedding (frameVolume e) (jetValue he _ w) x =
    tripleEquiv (pairToTriple (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) w x)) from h7,
    tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply, h8] at h2
  exact (tripleEquiv.injective h2).symm

include hdet hu' hdir hc' hnd hG in
/-- **The derivative reaches the weighted pairs up to the orbit**: some `(k, f)` is taken to the
weighted image of `w`. -/
theorem exists_transportDeriv_eq_sub_gauge (hE : finrank ℝ E = 3)
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ c, ⇑(L c) =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (c.1 x))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he e' (direction he u x) x (c.1 x).1 (h.1 x).1)
    (w : Configuration he) :
    ∃ (k : Configuration he) (f : ↥(frameSobolevJets ℝ he)), ∀ᵐ x ∂frameVolume e,
      (L k + Q c k + Q k c) x = weightedRow (frameMatrix he e' x) (frameRatio he e' x)
        (((jetValue he _ w - G f) x).1,
          (frameMatrix he e' x).mulVec ((jetValue he _ w - G f) x).2) := by
  obtain ⟨J, hJ⟩ := exists_linearizationSymbol_eq_tripleFrame he he' hdet hu' hc' hnd hE w
  obtain ⟨π, hπ⟩ := exists_jetComp he tripleToPair
  obtain ⟨R, hR⟩ := exists_jetComp he ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))
  refine ⟨π J, R J, ?_⟩
  filter_upwards [coeFn_transportDeriv he he' hdet hdir hL hQ c (π J), hJ, coeFn_jetValue he w,
    Lp.coeFn_sub (jetValue he _ w) (G (R J)), hG (R J), hπ J, hR J]
    with x h1 h2 h8 h9 h10 h11 h12
  have h13 := tripleToPair_eq_sub_gauge he he' hdir x _ _ _ _ h2
  rw [← h11] at h13
  refine h1.trans (congrArg _ (h13.trans ?_))
  rw [h9, Pi.sub_apply, h10, h12, h8]
  rfl

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
include hdet in
/-- A pair which is orthogonal to its weighted image vanishes. -/
theorem eq_zero_of_inner_weightedRow {D Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hD : ∀ᵐ x ∂frameVolume e, D x = weightedRow (frameMatrix he e' x) (frameRatio he e' x)
      ((Y x).1, (frameMatrix he e' x).mulVec (Y x).2))
    (h0 : ⟪pairEmbedding (frameVolume e) D, pairEmbedding (frameVolume e) Y⟫ = 0)
    (hρ : ∀ x, 0 < frameRatio he e' x) : Y = 0 := by
  rw [inner_pairEmbedding] at h0
  set q := fun x => tripleEquiv (pairToTriple ((Y x).1, (frameMatrix he e' x).mulVec (Y x).2))
  have hint : (fun x => ⟪tripleEquiv (pairToTriple (D x)), tripleEquiv (pairToTriple (Y x))⟫)
      =ᵐ[frameVolume e] fun x => frameRatio he e' x * ⟪q x, q x⟫ := by
    filter_upwards [hD] with x hx
    rw [hx, inner_tripleEquiv_pairToTriple, configurationPairing_weightedRow,
      ← inner_tripleEquiv_pairToTriple]
    rfl
  have hi : Integrable (fun x => frameRatio he e' x * ⟪q x, q x⟫) (frameVolume e) := by
    refine ((L2.integrable_inner (𝕜 := ℝ) (pairEmbedding (frameVolume e) D)
      (pairEmbedding (frameVolume e) Y)).congr ?_).congr hint
    filter_upwards [ContinuousLinearMap.coeFn_compLp
        ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) D,
      ContinuousLinearMap.coeFn_compLp
        ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y]
      with x h1 h2
    exact congrArg₂ (fun a b : TripleSpace => ⟪a, b⟫) h1 h2
  rw [integral_congr_ae hint, integral_eq_zero_iff_of_nonneg (fun x =>
    mul_nonneg (hρ x).le real_inner_self_nonneg) hi] at h0
  refine Lp.ext ?_
  filter_upwards [h0, Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2
  rw [h2]
  have h3 : q x = 0 := inner_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hρ x).ne')
  rw [map_eq_zero_iff _ tripleEquiv.injective, pairToTriple_apply, Prod.mk_eq_zero,
    Prod.mk_eq_zero] at h3
  exact Prod.ext h3.1 (Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hdet x).ne'))
      (h3.2.1.trans (Matrix.mulVec_zero _).symm))

end Transport

namespace PathData

variable {he : IsLocalFrameOn I E ∞ e univ} (P : PathData he u) {z : ℝ × coclosedSlice he}
  {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
  (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
    ((f.1 x).1 • ((z.2.1.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))

include hG in
/-- At a zero the derivatives in all directions are orthogonal to the orbit of the zero. -/
theorem inner_deriv_gaugeJetDirection (hzero : P.value z = 0) (h : Configuration he)
    (f : ↥(frameSobolevJets ℝ he)) :
    ⟪pairEmbedding (frameVolume e) (P.lin z.1 h + P.quad z.1 z.2.1 h + P.quad z.1 h z.2.1),
      pairEmbedding (frameVolume e) (G f)⟫ = 0 := by
  set D := P.lin z.1 h + P.quad z.1 z.2.1 h + P.quad z.1 h z.2.1
  obtain ⟨w, hw, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he f
  refine tendsto_nhds_unique ((((innerSL ℝ (pairEmbedding (frameVolume e) D)).comp
    ((pairEmbedding (frameVolume e)).comp G)).continuous.tendsto f).comp hlim)
    (tendsto_const_nhds.congr fun n => ?_)
  obtain ⟨Gw, hGc, hGw⟩ := exists_gaugeDirectionLp he P.base_regular (hw n)
  have hG0 : G (FrameHodge.smoothJet he (hw n)) = Gw z.2.1 := by
    refine Lp.ext ?_
    filter_upwards [hG (FrameHodge.smoothJet he (hw n)), hGw z.2.1,
      FrameHodge.coeFn_smoothJet he (hw n)] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [gaugeDirectionField]
  show (0 : ℝ) = ⟪pairEmbedding (frameVolume e) D,
    pairEmbedding (frameVolume e) (G (FrameHodge.smoothJet he (hw n)))⟫
  rw [hG0]
  refine (inner_deriv_eq_zero_of_forall_inner (pairEmbedding (frameVolume e)) (P.const z.1)
    (P.lin z.1) (P.quad z.1) hGc (fun a => ?_) hzero h).symm
  have h0 := inner_monopoleValue_gaugeDirection he (P.isFrame z.1) (P.det_pos z.1)
    P.base_regular (P.field_regular z.1) (P.direction_eq z.1) (P.const_eq z.1) (P.lin_eq z.1)
    (P.quad_eq z.1) (hw n) a (hGw a)
  rw [P.closed z.1 (w n) (hw n), mul_zero] at h0
  exact h0

variable {c' : Configuration (P.isFrame z.1)}
  (hc' : ∀ᵐ x ∂frameVolume (P.frame z.1),
    c'.1 x = transportJet he (P.frame z.1) x (z.2.1.1 x))
  (hnd : IsNondegenerate (P.isFrame z.1) (P.field z.1) (P.pert z.1) c')

include hG hc' hnd in
/-- **The kernel of the derivative** consists of directions of the orbit. -/
theorem exists_gauge_eq_of_valueDeriv_eq_zero (hE : finrank ℝ E = 3) (hzero : P.value z = 0)
    {w : Configuration he}
    (hw : P.lin z.1 w + P.quad z.1 z.2.1 w + P.quad z.1 w z.2.1 = 0) :
    ∃ f, jetValue he _ w = G f := by
  obtain ⟨k, f, hk⟩ := exists_transportDeriv_eq_sub_gauge he (P.isFrame z.1) (P.det_pos z.1)
    (P.field_regular z.1) (P.direction_eq z.1) hc' hnd hG hE (P.lin_eq z.1) (P.quad_eq z.1) w
  refine ⟨f, sub_eq_zero.1 (eq_zero_of_inner_weightedRow he (P.det_pos z.1) hk ?_
    (frameRatio_pos he (P.isFrame z.1)))⟩
  rw [map_sub, inner_sub_right, P.inner_deriv_gaugeJetDirection hG hzero k f, sub_zero,
    inner_transportDeriv_symm hE he (P.isFrame z.1) (P.det_pos z.1) (P.field_regular z.1)
      (P.direction_eq z.1) (P.lin_eq z.1) (P.quad_eq z.1) z.2.1 k w, hw, map_zero,
    inner_zero_right]

end PathData

section Slice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} (P : PathData he u)
  {J : sliceTarget he →L[ℝ] sliceTarget he}
  (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
    fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
  {z : ℝ × coclosedSlice he} {c' : Configuration (P.isFrame z.1)}
  (hc' : ∀ᵐ x ∂frameVolume (P.frame z.1),
    c'.1 x = transportJet he (P.frame z.1) x (z.2.1.1 x))
  (hnd : IsNondegenerate (P.isFrame z.1) (P.field z.1) (P.pert z.1) c')

include hJ in
/-- The phase direction is minus the direction of the orbit of the constant function. -/
theorem phase_eq_neg_gauge
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((z.2.1.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2)) :
    (J (sliceIncl he z.2) : Lp TripleSpace 2 (frameVolume e)) =
      -pairEmbedding (frameVolume e)
        (G (FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const)) := by
  set one := FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const
  refine Lp.ext ?_
  filter_upwards [hJ (sliceIncl he z.2), coeFn_sliceValue he z.2,
    Lp.coeFn_neg (pairEmbedding (frameVolume e) (G one)), ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) (G one),
    hG one, FrameHodge.coeFn_smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const]
    with x h1 h2 h3 h4 h5 h6
  rw [h1, coe_sliceIncl, h2, phaseAt_tripleEquiv, h3, Pi.neg_apply,
    show pairEmbedding (frameVolume e) (G one) x = tripleEquiv (pairToTriple (G one x)) from h4,
    h5, h6, ← map_neg]
  simp [spinorSMul_I, frameDeriv_fun_const, pairToTriple_apply, Prod.ext_iff, funext_iff]

/-- A pair orthogonal to the slice and to the orbit of a point of the slice vanishes. -/
theorem eq_zero_of_orthogonal_slice_gauge (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((z.2.1.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    {Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hs : ∀ f, ⟪pairEmbedding (frameVolume e) Y, sliceValue he f⟫ = 0)
    (horth : ∀ f, ⟪pairEmbedding (frameVolume e) Y, pairEmbedding (frameVolume e) (G f)⟫ = 0) :
    Y = 0 := by
  refine eq_zero_of_orthogonal_slice_exact hE he hu hs fun v hv => ?_
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => v x • direction he u x :=
    hv.smul (contMDiff_direction he u hu.1 hu.2)
  obtain ⟨T, hT⟩ := exists_jetPhase he hn
  have hsplit : (2 : ℝ) • pairEmbedding (frameVolume e)
      (exactPair he (FrameHodge.smoothJet he hv)) =
      pairEmbedding (frameVolume e) (G (FrameHodge.smoothJet he hv)) + sliceValue he (T z.2.1) := by
    refine (map_smul _ _ _).symm.trans ((congrArg _ ?_).trans (map_add _ _ _))
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul (2 : ℝ) (exactPair he (FrameHodge.smoothJet he hv)),
      coeFn_exactPair he (FrameHodge.smoothJet he hv),
      Lp.coeFn_add (G (FrameHodge.smoothJet he hv))
        (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) (T z.2.1).1),
      hG (FrameHodge.smoothJet he hv), coeFn_jetValue he (T z.2.1).1, hT z.2.1,
      FrameHodge.coeFn_smoothJet he hv] with x a1 a2 a3 a4 a5 a6 a7
    rw [a1, Pi.smul_apply, a2, a7]
    refine Eq.trans ?_ a3.symm
    rw [Pi.add_apply, a4, a5, a6, a7]
    simp [spinorSMul_I, ← imQCLM_apply]
  have h5 : (2 : ℝ) * ⟪pairEmbedding (frameVolume e) Y,
      pairEmbedding (frameVolume e) (exactPair he (FrameHodge.smoothJet he hv))⟫ = 0 := by
    rw [← real_inner_smul_right, hsplit, inner_add_right, horth, hs, add_zero]
  exact (mul_eq_zero.1 h5).resolve_left two_ne_zero

/-- An orbit direction in the slice is a multiple of that of the constant function. -/
theorem exists_eq_smul_of_mem_slice [ConnectedSpace M]
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((z.2.1.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    {w : coclosedSlice he} {f : ↥(frameSobolevJets ℝ he)}
    (hf : jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) w.1 = G f) :
    ∃ κ : ℝ, jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) w.1 =
      κ • G (FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const) := by
  set one := FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const
  have hexact : ⟪pairEmbedding (frameVolume e) (G f),
      pairEmbedding (frameVolume e) (exactPair he f)⟫ = 0 := by
    rw [← hf]
    exact inner_sliceTarget_exact he (sliceIncl he w) f
  rw [inner_pairEmbedding] at hexact
  have hint : (fun x => ⟪tripleEquiv (pairToTriple (G f x)),
      tripleEquiv (pairToTriple (exactPair he f x))⟫) =ᵐ[frameVolume e]
      fun x => 2 * ∑ i, (f.1 x).2 i * (f.1 x).2 i := by
    filter_upwards [hG f, coeFn_exactPair he f] with x a1 a2
    rw [a1, a2, inner_tripleEquiv_pairToTriple]
    simp [configurationPairing, dotProduct, Finset.mul_sum, mul_assoc]
  have hi : Integrable (fun x => 2 * ∑ i, (f.1 x).2 i * (f.1 x).2 i) (frameVolume e) := by
    refine ((L2.integrable_inner (𝕜 := ℝ) (pairEmbedding (frameVolume e) (G f))
      (pairEmbedding (frameVolume e) (exactPair he f))).congr ?_).congr hint
    filter_upwards [ContinuousLinearMap.coeFn_compLp
        ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) (G f),
      ContinuousLinearMap.coeFn_compLp
        ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
        (exactPair he f)] with x a1 a2
    exact congrArg₂ (fun a b : TripleSpace => ⟪a, b⟫) a1 a2
  rw [integral_congr_ae hint, integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) hi]
    at hexact
  have hd : ∀ᵐ x ∂frameVolume e, (f.1 x).2 = 0 := hexact.mono fun x hx => funext fun i => by
    simp only [Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hx
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 hx i (Finset.mem_univ i))
  obtain ⟨κ, hκ⟩ := ae_eq_const_of_frameSobolevJets he f hd
  refine ⟨κ, ?_⟩
  rw [hf]
  refine Lp.ext ?_
  filter_upwards [hG f, Lp.coeFn_smul κ (G one), hG one, hd, hκ,
    FrameHodge.coeFn_smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const]
    with x a1 a2 a3 a4 a5 a6
  rw [a1, a2, Pi.smul_apply, a3, a4, a5, a6]
  simp [frameDeriv_fun_const, Prod.ext_iff, funext_iff]

variable [ConnectedSpace M]

include hJ hc' hnd in
/-- **The phase moves a non-degenerate zero.** -/
theorem PathData.phase_ne_zero_of_isNondegenerate (hE : finrank ℝ E = 3) :
    J (sliceIncl he z.2) ≠ 0 := by
  intro h0
  obtain ⟨G, hG⟩ := exists_gaugeJetDirection hE he P.base_regular z.2.1
  have h1 := phase_eq_neg_gauge hJ hG
  rw [h0, Submodule.coe_zero, eq_comm, neg_eq_zero] at h1
  set one := FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const
  have h2 : G one = 0 := by
    refine Lp.ext ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp
        ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) (G one),
      Lp.coeFn_zero TripleSpace 2 (frameVolume e),
      Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)] with x a1 a2 a3
    have a4 : tripleEquiv (pairToTriple (G one x)) = 0 :=
      a1.symm.trans ((congrArg (fun F : Lp TripleSpace 2 (frameVolume e) => F x) h1).trans a2)
    rw [map_eq_zero_iff _ tripleEquiv.injective, pairToTriple_apply, Prod.mk_eq_zero,
      Prod.mk_eq_zero] at a4
    rw [a3]
    exact Prod.ext a4.1 a4.2.1
  have h3 := eq_zero_of_gaugeJetDirection_eq_zero he (P.isFrame z.1) (P.det_pos z.1)
    (P.field_regular z.1) (P.direction_eq z.1) hc' hnd hG hE h2
  have h4 : ∀ᵐ x ∂frameVolume e, False := by
    filter_upwards [FrameHodge.coeFn_smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const,
      Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)] with x a1 a2
    rw [show FrameHodge.smoothJet he (F := fun _ : M => (1 : ℝ)) contMDiff_const = 0 from h3,
      show ((0 : ↥(frameSobolevJets ℝ he))).1 x = 0 from a2] at a1
    exact one_ne_zero (congrArg Prod.fst a1).symm
  have := isOpenPosMeasure_frameVolume he
  have h5 : frameVolume e univ = 0 := by simpa using ae_iff.1 h4
  exact (isOpen_univ.measure_pos (frameVolume e) univ_nonempty).ne' h5

include hJ hc' hnd in
/-- **The kernel on the slice** at a non-degenerate zero is spanned by the phase direction. -/
theorem PathData.eq_zero_of_spaceDeriv_add_phase (hE : finrank ℝ E = 3) (hz : P.family z = 0)
    {w : coclosedSlice he} {r : ℝ}
    (h1 : spaceDeriv P.family z w + r • J (sliceIncl he z.2) = 0)
    (h2 : ⟪J (sliceIncl he z.2), sliceIncl he w⟫ = 0) : w = 0 ∧ r = 0 := by
  have hzero := (P.family_eq_zero_iff hE).1 hz
  obtain ⟨G, hG⟩ := exists_gaugeJetDirection hE he P.base_regular z.2.1
  have hph := phase_eq_neg_gauge hJ hG
  rw [P.spaceDeriv_family] at h1
  have hY : P.valueDeriv z w =
      P.lin z.1 w.1 + P.quad z.1 z.2.1 w.1 + P.quad z.1 w.1 z.2.1 := by
    simp [valueDeriv]
  have horth : ∀ f, ⟪pairEmbedding (frameVolume e) (P.valueDeriv z w),
      pairEmbedding (frameVolume e) (G f)⟫ = 0 :=
    fun f => hY ▸ P.inner_deriv_gaugeJetDirection hG hzero w.1 f
  -- the multiple of the phase
  obtain rfl : r = 0 := by
    have h3 : ⟪(sliceProj he (P.valueDeriv z w) : Lp TripleSpace 2 (frameVolume e)),
        (J (sliceIncl he z.2) : Lp TripleSpace 2 (frameVolume e))⟫ = 0 := by
      rw [← Submodule.coe_inner, inner_sliceProj, hph, inner_neg_right, horth, neg_zero]
    have h4 := congrArg (fun y : sliceTarget he => ⟪(y : Lp TripleSpace 2 (frameVolume e)),
      (J (sliceIncl he z.2) : Lp TripleSpace 2 (frameVolume e))⟫) h1
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, inner_zero_left] at h4
    rw [inner_add_left, h3, zero_add, real_inner_smul_left] at h4
    exact (mul_eq_zero.1 h4).resolve_right fun h => P.phase_ne_zero_of_isNondegenerate hJ hc' hnd
      hE (Subtype.ext (inner_self_eq_zero.1 h))
  rw [zero_smul, add_zero] at h1
  refine ⟨?_, rfl⟩
  -- the value vanishes
  have hs : ∀ f, ⟪pairEmbedding (frameVolume e) (P.valueDeriv z w), sliceValue he f⟫ = 0 := fun f => by
    rw [← coe_sliceIncl, ← inner_sliceProj, h1, inner_zero_left]
  have hY0 : P.valueDeriv z w = 0 := eq_zero_of_orthogonal_slice_gauge hE P.base_regular hG hs horth
  obtain ⟨f, hf⟩ := P.exists_gauge_eq_of_valueDeriv_eq_zero hG hc' hnd hE hzero
    (w := w.1) (hY.symm.trans hY0)
  -- the function is constant
  obtain ⟨κ, hw⟩ := exists_eq_smul_of_mem_slice hG (hf := hf)
  have hnorm : ⟪sliceIncl he w, sliceIncl he w⟫ = 0 := by
    have h6 : ⟪pairEmbedding (frameVolume e) (G (FrameHodge.smoothJet he
        (F := fun _ : M => (1 : ℝ)) contMDiff_const)), sliceValue he w⟫ = 0 := by
      have h7 := h2
      rw [Submodule.coe_inner, hph, coe_sliceIncl, inner_neg_left, neg_eq_zero] at h7
      exact h7
    show ⟪pairEmbedding (frameVolume e) (jetValue he _ w.1), sliceValue he w⟫ = 0
    rw [hw, map_smul, real_inner_smul_left, h6, mul_zero]
  exact injective_sliceIncl he ((inner_self_eq_zero.1 hnorm).trans (map_zero _).symm)

end Slice

end SeibergWitten
