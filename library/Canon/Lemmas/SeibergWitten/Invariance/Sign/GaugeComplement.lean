/-
The triples complementary to the slice and the constants.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks

/-!
# Functions and differentials next to the slice

With the inclusion and the projection of the splitting into the slice and the constants, the
functions split into constants and functions of mean zero, the differentials are killed and the
spinors are kept.

## Main results

* `SeibergWitten.functionPart`: the function of a triple.
* `SeibergWitten.functionTriple_slice_comm`: taking the function commutes with the projection.
* `SeibergWitten.mem_sliceTarget_of_form_eq_zero`: spinors lie in the closure of the slice.
* `SeibergWitten.exists_exact_of_projection_eq_zero`: the kernel of both projections.
* `SeibergWitten.eq_zero_of_projection_functionTriple_eq_zero`: constants are seen.
* `SeibergWitten.exists_constant_functionTriple`: the constant of the line.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The function of a triple. -/
def functionPart : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))

@[simp]
theorem functionPart_apply (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : functionPart p = p.2.2 := rfl

/-- The values of an embedded pair. -/
theorem coeFn_pairEmbedding {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 μ) :
    ⇑(pairEmbedding μ Y) =ᵐ[μ] fun x => tripleEquiv (pairToTriple (Y x)) :=
  ContinuousLinearMap.coeFn_compLp
    ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y

/-- A product in the Hilbert sum with a line. -/
theorem inner_toLp_real {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] (a : T) (c : ℝ)
    (w : WithLp 2 (T × ℝ)) : ⟪WithLp.toLp 2 (a, c), w⟫ = ⟪a, w.fst⟫ + c * w.snd := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {ι : WithLp 2 (sliceTarget he × ℝ) →ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {ιX : coclosedSlice he × ℝ →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  {π : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] coclosedSlice he × ℝ}
  {F : ↥(frameSobolevJets ℝ he) →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  {q : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] ↥(frameSobolevJets ℝ he)}

omit [T2Space M] [CompactSpace M] in
/-- The function of the triple of a function is the function. -/
theorem functionPart_functionTriple_jet
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
      (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i)))
    (w : ↥(frameSobolevJets ℝ he)) : q (F w) = w := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hq (F w), hF w] with x h1 h2
  rw [h1, h2]
  simp

omit [T2Space M] [CompactSpace M] in
/-- The triple of a function is orthogonal to the slice. -/
theorem inner_functionTriple_sliceTarget
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (w : ↥(frameSobolevJets ℝ he)) (y : sliceTarget he) :
    ⟪tripleIncl he (F w), (y : Lp TripleSpace 2 (frameVolume e))⟫ = 0 := by
  rw [inner_tripleIncl_sliceTarget he (a := F w) (b := 0) ?_ y, map_zero, map_zero, inner_zero_left]
  filter_upwards [hF w, Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2
    (frameVolume e)] with x h1 h2
  rw [show (0 : Configuration he).1 x = 0 from h2, h1]
  simp [tripleToPair]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The components of the projection as pairings. -/
theorem inner_projection
    (hπ : ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
      WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2))
    (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (w : WithLp 2 (sliceTarget he × ℝ)) :
    ⟪tripleIncl he a, ι w⟫ = ⟪sliceIncl he (π a).1, w.fst⟫ + (π a).2 * w.snd := by
  rw [← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.adjoint_inner_left, hπ,
    inner_toLp_real]

omit [T2Space M] [CompactSpace M] in
/-- The slice in the sum. -/
theorem coe_splitting_slice
    (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
      tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
    (y : sliceTarget he) : ι (WithLp.toLp 2 (y, 0)) = (y : Lp TripleSpace 2 (frameVolume e)) := by
  refine Lp.ext ((hι _).trans (Eventually.of_forall fun x => ?_))
  simp

omit [T2Space M] [CompactSpace M] in
/-- The function of a point of the slice and the constants is the constant. -/
theorem functionTriple_functionPart_inclusion
    (hιX : ∀ σ, ∀ᵐ x ∂frameVolume e, (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) +
      (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * σ.2), 0))
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
      (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i)))
    (σ : coclosedSlice he × ℝ) : F (q (ιX σ)) = ιX (0, σ.2) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hF (q (ιX σ)), hq (ιX σ), hιX σ, hιX (0, σ.2),
    Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e)]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, show ((0 : coclosedSlice he) : Configuration he).1 x = 0 from h5]
  simp [pairJetToTriple_apply, Pi.zero_def]

/-- The projection of a function has no slice component, and the constant component of its
triple. -/
theorem projection_functionTriple_functionPart
    (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
      tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
    (hπ : ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
      WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2))
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
      (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i)))
    (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) : π (F (q a)) = (0, (π a).2) := by
  have h1 : (π (F (q a))).1 = 0 := by
    refine injective_sliceIncl he (ext_inner_right ℝ fun y => ?_)
    have := inner_projection hπ (F (q a)) (WithLp.toLp 2 (y, 0))
    rw [coe_splitting_slice hι, inner_functionTriple_sliceTarget hF] at this
    simpa using this.symm
  refine Prod.ext h1 ?_
  have h2 := inner_projection hπ (F (q a)) (WithLp.toLp 2 (0, 1))
  have h3 := inner_projection hπ a (WithLp.toLp 2 (0, 1))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, zero_add, mul_one] at h2 h3
  rw [← h2, ← h3, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hι (WithLp.toLp 2 (0, 1)), coeFn_tripleIncl he a, coeFn_tripleIncl he (F (q a)),
    hF (q a), hq a, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x e1 e2 e3 e4 e5 e6
  refine (congrArg₂ (fun p p' : TripleSpace => ⟪p, p'⟫) e3 e1).trans
    (Eq.trans ?_ (congrArg₂ (fun p p' : TripleSpace => ⟪p, p'⟫) e2 e1).symm)
  rw [e4]
  simp only [e5]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Submodule.coe_zero, e6, Pi.zero_apply, zero_add,
    inner_tripleEquiv 0]
  simp [spinorInner]

/-- **Taking the function commutes with the projection to the slice and the constants.** -/
theorem functionTriple_slice_comm
    (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
      tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
    (hιX : ∀ σ, ∀ᵐ x ∂frameVolume e, (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) +
      (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * σ.2), 0))
    (hπ : ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
      WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2))
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
      (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i)))
    (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    F (q (ιX (π a))) = ιX (π (F (q a))) := by
  rw [functionTriple_functionPart_inclusion hιX hF hq,
    projection_functionTriple_functionPart hι hπ hF hq]

omit [T2Space M] [CompactSpace M] in
/-- The pairings of pairs inside the triples. -/
theorem inner_tripleIncl_pairEmbedding
    {a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)} {b : Configuration he}
    (hb : ∀ᵐ x ∂frameVolume e, (b.1 x).1 = tripleToPair (a.1 x).1)
    (Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)) :
    ⟪tripleIncl he a, pairEmbedding (frameVolume e) Y⟫ =
      ⟪pairEmbedding (frameVolume e) (jetValue he _ b), pairEmbedding (frameVolume e) Y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tripleIncl he a, coeFn_pairEmbedding (frameVolume e) Y,
    coeFn_pairEmbedding (frameVolume e) (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) b),
    coeFn_jetValue he b, hb] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, inner_tripleEquiv 0, inner_tripleEquiv 0]
  simp [spinorInner, tripleToPair]

/-- **Differentials are killed.** -/
theorem adjoint_exactPair
    (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
      tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
    (v : ↥(frameSobolevJets ℝ he)) :
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap
      (pairEmbedding (frameVolume e) (exactPair he v)) = 0 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    inner_zero_left]
  refine Eq.trans ?_ ((real_inner_comm _ _).trans (inner_sliceTarget_exact he w.fst v))
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hι w, coeFn_pairEmbedding (frameVolume e) (exactPair he v)] with x h1 h2
  rw [h1, inner_add_right, h2, add_eq_left, inner_tripleEquiv 0]
  simp [spinorInner]

/-- **Spinors lie in the closure of the slice.** -/
theorem mem_sliceTarget_of_form_eq_zero {Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hY : ∀ᵐ x ∂frameVolume e, (Y x).2 = 0) :
    pairEmbedding (frameVolume e) Y ∈ sliceTarget he := by
  set p := (sliceTarget he).orthogonalProjectionOnto (pairEmbedding (frameVolume e) Y) with hp
  have hd : pairEmbedding (frameVolume e) Y - (p : Lp TripleSpace 2 (frameVolume e)) = 0 := by
    refine eq_zero_of_forall_inner_tripleIncl he fun a => ?_
    obtain ⟨Q, hQ⟩ := exists_jetComp he tripleToPair
    obtain ⟨s, v, hsv⟩ := exists_slice_add_exact he (Q a)
    have hb := (hQ a).mono fun x hx => congrArg Prod.fst hx
    have hex : ⟪pairEmbedding (frameVolume e) Y, pairEmbedding (frameVolume e) (exactPair he v)⟫
        = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [coeFn_pairEmbedding (frameVolume e) Y,
        coeFn_pairEmbedding (frameVolume e) (exactPair he v), coeFn_exactPair he v, hY]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, inner_tripleEquiv 0]
      simp [spinorInner, h4]
    rw [inner_sub_left, real_inner_comm (tripleIncl he a), inner_tripleIncl_pairEmbedding hb,
      real_inner_comm (pairEmbedding (frameVolume e) Y), real_inner_comm (tripleIncl he a),
      inner_tripleIncl_sliceTarget he hb, real_inner_comm (p : Lp TripleSpace 2 (frameVolume e)),
      hsv, map_add, inner_add_right, inner_add_right, hex, inner_sliceTarget_exact]
    simp only [add_zero]
    exact sub_eq_zero.2 ((sliceTarget he).inner_orthogonalProjectionOnto_eq_of_mem_right
      (sliceIncl he s) (pairEmbedding (frameVolume e) Y)).symm
  rw [sub_eq_zero] at hd
  rw [hd]
  exact p.2

/-- **Spinors are kept.** -/
theorem splitting_adjoint_of_form_eq_zero
    (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
      tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
    {Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)} (hY : ∀ᵐ x ∂frameVolume e, (Y x).2 = 0) :
    ι (ContinuousLinearMap.adjoint ι.toContinuousLinearMap (pairEmbedding (frameVolume e) Y)) =
      pairEmbedding (frameVolume e) Y := by
  have h := coe_splitting_slice hι ⟨_, mem_sliceTarget_of_form_eq_zero hY⟩
  have h' : ContinuousLinearMap.adjoint ι.toContinuousLinearMap (pairEmbedding (frameVolume e) Y)
      = WithLp.toLp 2 (⟨_, mem_sliceTarget_of_form_eq_zero hY⟩, 0) := by
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
    refine (congrArg (fun z => ⟪z, ι w⟫) h.symm).trans ?_
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
      ι.norm_map, ι.norm_map, ι.norm_map,
      ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  rw [h', h]

/-- **The kernel of both projections**: a differential. -/
theorem exists_exact_of_projection_eq_zero
    (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
      tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
    (hπ : ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
      WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2))
    (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
      (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i)))
    {b : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)} (hb : π b = 0) (hqb : q b = 0) :
    ∃ v : ↥(frameSobolevJets ℝ he),
      tripleIncl he b = pairEmbedding (frameVolume e) ((2 : ℝ) • exactPair he v) := by
  obtain ⟨v, hv⟩ := exists_exact_of_slice_eq_zero he b fun f => by
    have := inner_projection hπ b (WithLp.toLp 2 (sliceIncl he f, 0))
    rw [coe_splitting_slice hι, hb, coe_sliceIncl] at this
    simpa using this
  refine ⟨(1 / 2 : ℝ) • v, ?_⟩
  rw [map_smul, map_smul, map_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  refine Lp.ext ?_
  filter_upwards [coeFn_tripleIncl he b, coeFn_pairEmbedding (frameVolume e) (exactPair he v),
    coeFn_exactPair he v, hv, hq b, Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)]
    with x h1 h2 h3 h4 h5 h6
  have h7 : functionPart (b.1 x).1 = 0 := by
    rw [hqb] at h5
    exact (congrArg Prod.fst h5).symm.trans (congrArg Prod.fst h6)
  rw [h1, h2, h3]
  exact congrArg tripleEquiv (Prod.ext h4.1 (Prod.ext h4.2 h7))

/-- **A function without differential which the projection kills vanishes.** -/
theorem eq_zero_of_projection_functionTriple_eq_zero [ConnectedSpace M]
    (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
      tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
    (hπ : ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
      WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2))
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    {w : ↥(frameSobolevJets ℝ he)} (hw : exactPair he w = 0) (hπw : π (F w) = 0) : w = 0 := by
  have hd : ∀ᵐ x ∂frameVolume e, (w.1 x).2 = 0 := by
    filter_upwards [coeFn_exactPair he w,
      Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2
    rw [hw, h2] at h1
    exact (congrArg Prod.snd h1).symm
  obtain ⟨c, hc⟩ := ae_eq_const_of_frameSobolevJets he w hd
  have := inner_projection hπ (F w) (WithLp.toLp 2 (0, 1))
  rw [hπw, L2.inner_def, integral_congr_ae (g := fun _ =>
    -(Real.sqrt ((frameVolume e).real univ))⁻¹ * c) ?_] at this
  · have hvol := frameVolume_real_univ_pos he
    simp [hvol.ne', (Real.sqrt_pos.2 hvol).ne'] at this
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hc, hd, Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2 h3
    rw [show (0 : ↥(frameSobolevJets ℝ he)).1 x = 0 from h3]
    exact Prod.ext (h1.trans this) h2
  · filter_upwards [coeFn_tripleIncl he (F w), hF w, hι (WithLp.toLp 2 (0, 1)), hc,
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Submodule.coe_zero, h5, Pi.zero_apply, zero_add,
      inner_tripleEquiv 0]
    simp [spinorInner, h4, mul_comm]

omit [T2Space M] [CompactSpace M] in
/-- **The constant of the line.** -/
theorem exists_constant_functionTriple
    (hιX : ∀ σ, ∀ᵐ x ∂frameVolume e, (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) +
      (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * σ.2), 0))
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
      (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i))) :
    ∃ w : ↥(frameSobolevJets ℝ he), exactPair he w = 0 ∧ F w = ιX (0, 1) ∧
      ∀ᵐ x ∂frameVolume e, (w.1 x).1 = -(Real.sqrt ((frameVolume e).real univ))⁻¹ := by
  have hval : ∀ᵐ x ∂frameVolume e, (q (ιX (0, 1))).1 x =
      (-(Real.sqrt ((frameVolume e).real univ))⁻¹, 0) := by
    filter_upwards [hq (ιX (0, 1)), hιX (0, 1),
      Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e)]
      with x h1 h2 h3
    rw [h1, h2, show ((0 : coclosedSlice he) : Configuration he).1 x = 0 from h3]
    simp [Pi.zero_def]
  refine ⟨q (ιX (0, 1)), Lp.ext ?_, functionTriple_functionPart_inclusion hιX hF hq _,
    hval.mono fun x hx => congrArg Prod.fst hx⟩
  filter_upwards [coeFn_exactPair he (q (ιX (0, 1))), hval,
    Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

end SeibergWitten
