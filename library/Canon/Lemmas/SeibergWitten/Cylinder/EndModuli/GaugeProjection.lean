/-
The projection on the gauge directions on a manifold with an end.
-/
import Canon.Lemmas.SeibergWitten.Compactness.Poincare
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.GaugeKernel
import Canon.Lemmas.SeibergWitten.Cylinder.EndRegularity
import Canon.Lemmas.SeibergWitten.Invariance.Sign.GaugeComplement

/-!
# The projection on the gauge directions

The linearised operator with gauge fixing sends a function `k` to its gauge direction
`(k ψ n, 2 dk, 0)`.  At a smooth configuration `c` it sends gauge directions to functions up to
the defect `(k r n, 0, 0)`, where `r` is the residual of the Dirac equation, which vanishes at a
monopole.  So by symmetry gauge directions pair with its values as with the gauge directions of
the functions of the triples and the defect.  Where that map on functions is bounded below a
functional is represented by a gauge direction, and the gauge direction of a square integrable
right hand side is a weak solution of the linearised operator, hence of class `L²_1`.  In this way
the gauge Laplacian is solved with its second derivatives and without a separate elliptic theory
for functions.

## Main definitions

* `Manifold.jetCompL`: jets composed with a linear map, as a bounded map.
* `SeibergWitten.Cylinder.gaugeImage`: the gauge direction of a function of class `L²_1`.
* `SeibergWitten.Cylinder.gaugeDefect`: the defect of a configuration.

## Main results

* `SeibergWitten.Cylinder.inner_gaugeImage_boundedLinearization_add`: the symmetry with the defect.
* `SeibergWitten.Cylinder.exists_gaugeSolution_add`: the gauge Laplacian at any configuration.
* `SeibergWitten.Cylinder.inner_gaugeImage_boundedLinearization`: the symmetry.
* `SeibergWitten.Cylinder.exists_norm_le_gaugeImage`: the lower bound.
* `SeibergWitten.Cylinder.exists_gaugeSolution`: the gauge Laplacian is solved.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The bounded map of jets induced by a linear map of the values. -/
def jetCompL (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] W) :
    ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets W he) :=
  ((L.prodMap (ContinuousLinearMap.pi fun i : ι => L ∘L ContinuousLinearMap.proj i)).compLpL 2
      (frameVolume e) ∘L (frameSobolevJets V he).subtypeL).codRestrict (frameSobolevJets W he)
    fun J => (frameSobolevJetsMap he L J).2

/-- Its values. -/
theorem coeFn_jetCompL (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] W)
    (J : ↥(frameSobolevJets V he)) :
    (jetCompL he L J).1 =ᵐ[frameVolume e]
      fun x => (L (J.1 x).1, fun i => L ((J.1 x).2 i)) :=
  frameSobolevJetsMap_ae he L J

/-- Composition with a left inverse gives back the jet. -/
theorem jetCompL_jetCompL (he : IsLocalFrameOn I E ∞ e univ) {L : V →L[ℝ] W} {L' : W →L[ℝ] V}
    (h : ∀ v, L' (L v) = v) (J : ↥(frameSobolevJets V he)) :
    jetCompL he L' (jetCompL he L J) = J := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_jetCompL he L' (jetCompL he L J), coeFn_jetCompL he L J] with x h1 h2
  rw [h1, h2]
  simp [h]

end Manifold

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The gauge direction of a function of class `L²_1`: the operator on the function alone. -/
def gaugeImage (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (c : M → C₇)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e)) :
    ↥(frameSobolevJets ℝ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  boundedLinearization he u c hc ∘L jetCompL he functionTriple

/-- Its value. -/
theorem coeFn_gaugeImage (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (k : ↥(frameSobolevJets ℝ he)) :
    gaugeImage he u c hc k =ᵐ[frameVolume e] fun x => tripleEquiv
      ((k.1 x).1 • ((c x).1 * imQ (direction he u x)), (2 : ℝ) • (k.1 x).2, 0) := by
  filter_upwards [coeFn_boundedLinearization hc (jetCompL he functionTriple k),
    coeFn_jetCompL he functionTriple k] with x h1 h2
  rw [← linearizationSymbol_function_jet he x (c x) (k.1 x).1 (k.1 x).2]
  refine h1.trans ?_
  rw [h2]
  rfl

/-- The defect of a configuration: to the function `k` of a triple the spinor `k r n`, where `r`
is the residual of the Dirac equation. -/
def gaugeDefect (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (c : M → C₇)
    (x : M) : TripleSpace →L[ℝ] TripleSpace :=
  (functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).smulRight (tripleEquiv
    (((seibergWittenAt he u 0 x (c x, fun i => frameDeriv e i c x)).1 * imQ (direction he u x),
      0, 0) : V₈))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- A monopole has no defect. -/
theorem gaugeDefect_eq_zero
    (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0) :
    gaugeDefect he u c = 0 := funext fun x => by
  have h : (seibergWittenAt he u 0 x (c x, fun i => frameDeriv e i c x)).1 = 0 :=
    congrArg Prod.fst (heq x)
  refine ContinuousLinearMap.ext fun v => ?_
  simp [gaugeDefect, h]

/-- The defect on functions of class `L²_1`. -/
def gaugeDefectImage (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : M → C₇) (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e)) :
    ↥(frameSobolevJets ℝ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  fieldMulL (frameVolume e) (gaugeDefect he u c) hZ ∘L tripleIncl he ∘L jetCompL he functionTriple

/-- Its value. -/
theorem coeFn_gaugeDefectImage (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (k : ↥(frameSobolevJets ℝ he)) :
    gaugeDefectImage he u c hZ k =ᵐ[frameVolume e] fun x => (k.1 x).1 • tripleEquiv
      (((seibergWittenAt he u 0 x (c x, fun i => frameDeriv e i c x)).1 * imQ (direction he u x),
        0, 0) : V₈) := by
  filter_upwards [coeFn_fieldMulL hZ (tripleIncl he (jetCompL he functionTriple k)),
    coeFn_tripleIncl he (jetCompL he functionTriple k),
    coeFn_jetCompL he functionTriple k] with x h1 h2 h3
  refine h1.trans ?_
  rw [h2, h3]
  simp [gaugeDefect]

omit [BoundarylessManifold I M] in
/-- The defect of a monopole is bounded. -/
theorem memLp_gaugeDefect_of_monopole
    (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0) :
    MemLp (gaugeDefect he u c) ∞ (frameVolume e) :=
  (memLp_top_const (0 : TripleSpace →L[ℝ] TripleSpace)).ae_eq
    (ae_of_all _ fun x => (congrFun (gaugeDefect_eq_zero heq) x).symm)

/-- A monopole has no defect on functions. -/
theorem gaugeDefectImage_eq_zero
    (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e)) (k : ↥(frameSobolevJets ℝ he)) :
    gaugeDefectImage he u c hZ k = 0 := Lp.ext (by
  filter_upwards [coeFn_fieldMulL hZ (tripleIncl he (jetCompL he functionTriple k)),
    Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
  refine h1.trans ?_
  rw [h2, gaugeDefect_eq_zero heq]
  rfl)

variable [T2Space M] [SigmaCompactSpace M]

/-- A closed property of the jets of smooth functions with compact support holds for all jets of
functions. -/
theorem induction_on_smooth_function (h : IsCylindricalEnd he u τ)
    {P : ↥(frameSobolevJets ℝ he) → Prop} (hP : IsClosed {J | P J})
    (hs : ∀ (J : ↥(frameSobolevJets ℝ he)) (w : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ w →
      HasCompactSupport w →
      (∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)) → P J)
    (J : ↥(frameSobolevJets ℝ he)) : P J := by
  have hQ := induction_on_smooth (P := fun K => P (jetCompL he functionPart K)) h
    (hP.preimage (jetCompL he functionPart).continuous) (fun K w hw hwc hK => ?_)
    (jetCompL he functionTriple J)
  · rwa [jetCompL_jetCompL he (fun v => by simp) J] at hQ
  · refine hs _ (fun x => functionPart (w x)) (functionPart.contMDiff.comp hw)
      (hwc.comp_left (map_zero functionPart)) ?_
    filter_upwards [coeFn_jetCompL he functionPart K, hK] with x h1 h2
    rw [h1, h2]
    exact Prod.ext rfl (funext fun i =>
      (frameDeriv_clm_apply e i functionPart (hw.mdifferentiableAt (by simp))).symm)

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

-- the jets of the pair and of the function are compared
set_option maxHeartbeats 400000 in
include hu in
/-- The gauge direction of a smooth function with compact support is the value of a jet which the
operator sends to a function and the defect. -/
private theorem exists_jet_gaugeImage (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    {k : ↥(frameSobolevJets ℝ he)} {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hwc : HasCompactSupport w)
    (hk : ∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) :
    ∃ G : ↥(frameSobolevJets V₈ he), tripleIncl he G = gaugeImage he u c hc k ∧
      ∀ q : ↥(frameSobolevJets V₈ he),
        ⟪boundedLinearization he u c hc G, tripleIncl he q⟫ =
          ⟪boundedLinearization he u c hc G,
            tripleIncl he (jetCompL he functionTriple (jetCompL he functionPart q))⟫ +
          ⟪gaugeDefectImage he u c hZ k,
            tripleIncl he q⟫ := by
  set D : M → C₇ := gaugeDirectionField he u c w
  have hD : ContMDiff I 𝓘(ℝ, C₇) ∞ D := contMDiff_gaugeDirectionField he hu hcs hw
  have hDc : HasCompactSupport D := hwc.mono' fun x hx => by
    by_contra hn
    refine hx ?_
    simp only [D, gaugeDirectionField, image_eq_zero_of_notMem_tsupport hn, zero_smul,
      frameDeriv_eq_zero_of_notMem_tsupport e _ hn]
    exact Prod.ext rfl (funext fun _ => mul_zero _)
  obtain ⟨G, hG⟩ := exists_jet_of_hasCompactSupport he (F := fun x => pairToTriple (D x))
    (pairToTriple.contMDiff.comp hD) (hDc.comp_left (map_zero pairToTriple))
  refine ⟨G, Lp.ext ?_, fun q => ?_⟩
  · filter_upwards [coeFn_tripleIncl he G, hG, coeFn_gaugeImage hc k, hk] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    rfl
  · rw [L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaugeDefectImage hZ k, hk,
      coeFn_boundedLinearization hc G, hG, coeFn_tripleIncl he q,
      coeFn_tripleIncl he (jetCompL he functionTriple (jetCompL he functionPart q)),
      coeFn_jetCompL he functionTriple (jetCompL he functionPart q),
      coeFn_jetCompL he functionPart q] with x g1 g2 h1 h2 h3 h4 h5 h6
    have hz := tripleToPair_linearizationSymbol_gaugeDirectionField_eq he hu hcs x hw (η := 0)
    have hjet : ((pairToTriple (D x), fun i => frameDeriv e i (fun y => pairToTriple (D y)) x) :
        V₈ × (Fin 3 → V₈)) = pairJetToTriple (D x, fun i => frameDeriv e i D x) :=
      Prod.ext rfl (funext fun i =>
        frameDeriv_clm_apply e i pairToTriple (hD.mdifferentiableAt (by simp)))
    rw [g1, g2, h1, h2, hjet, h3, h4, h5, h6]
    set T := linearizationSymbol he u x (c x).1 (c x).2
      (pairJetToTriple (D x, fun i => frameDeriv e i D x))
    have h1' : T.1 = w x • ((seibergWittenAt he u 0 x (c x, fun i => frameDeriv e i c x)).1 *
        imQ (direction he u x)) := congrArg Prod.fst hz
    have h2' : T.2.1 = 0 := congrArg Prod.snd hz
    rw [← map_smul tripleEquiv]
    simp [inner_tripleEquiv 0, h1', h2', spinorInner]
    ring

include hu in
/-- **Gauge directions pair with the values of the operator as with gauge directions and the
defect.** -/
theorem inner_gaugeImage_boundedLinearization_add (hend : IsCylindricalEnd he u τ)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (k : ↥(frameSobolevJets ℝ he)) (q : ↥(frameSobolevJets V₈ he)) :
    ⟪gaugeImage he u c hc k, boundedLinearization he u c hc q⟫ =
      ⟪gaugeImage he u c hc k, gaugeImage he u c hc (jetCompL he functionPart q)⟫ +
        ⟪gaugeDefectImage he u c hZ k,
          tripleIncl he q⟫ := by
  set T := boundedLinearization he u c hc
  refine induction_on_smooth_function hend (P := fun k => ⟪gaugeImage he u c hc k, T q⟫ =
      ⟪gaugeImage he u c hc k, gaugeImage he u c hc (jetCompL he functionPart q)⟫ +
        ⟪gaugeDefectImage he u c hZ k,
          tripleIncl he q⟫)
    (isClosed_eq ((gaugeImage he u c hc).continuous.inner continuous_const)
      (((gaugeImage he u c hc).continuous.inner continuous_const).add
        ((gaugeDefectImage he u c hZ).continuous.inner continuous_const)))
    (fun k w hw hwc hk => ?_) k
  obtain ⟨G, hG, hGq⟩ := exists_jet_gaugeImage hu hc hcs hZ hw hwc hk
  rw [← hG, gaugeImage, ContinuousLinearMap.comp_apply,
    ← inner_boundedLinearization hend hu hc, ← inner_boundedLinearization hend hu hc]
  exact hGq q

include hu in
/-- **Gauge directions pair with the values of the operator as with gauge directions.** -/
theorem inner_gaugeImage_boundedLinearization (hend : IsCylindricalEnd he u τ)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (k : ↥(frameSobolevJets ℝ he)) (q : ↥(frameSobolevJets V₈ he)) :
    ⟪gaugeImage he u c hc k, boundedLinearization he u c hc q⟫ =
      ⟪gaugeImage he u c hc k, gaugeImage he u c hc (jetCompL he functionPart q)⟫ := by
  have hZ := memLp_gaugeDefect_of_monopole heq
  rw [inner_gaugeImage_boundedLinearization_add hu hc hend hcs hZ,
    gaugeDefectImage_eq_zero heq hZ, inner_zero_left, add_zero]

/-- **The gauge direction bounds the function** if it only vanishes at zero. -/
theorem exists_norm_le_gaugeImage (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hinj : ∀ k, gaugeImage he u c hc k = 0 → k = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖ := by
  have := completeSpace_frameSobolevJets (V := ℝ) he
  obtain ⟨θ, hθ, C₀, hθc, hC₀⟩ := exists_norm_le_boundedLinearization hend hs hc hlim
  set F := jetCompL he functionTriple
  set Φ := jetCompL (V := V₈) he functionPart
  have hK : IsCompactOperator ((tripleIncl he ∘L jetSmul he hθ) ∘L F) :=
    (isCompactOperator_tripleIncl_jetSmul hθ hθc).comp_clm F
  have hest : ∀ k, ‖k‖ ≤ ‖Φ‖ * |C₀| * (‖gaugeImage he u c hc k‖ +
      ‖((tripleIncl he ∘L jetSmul he hθ) ∘L F) k‖) := fun k =>
    calc ‖k‖ = ‖Φ (F k)‖ := by rw [jetCompL_jetCompL he (fun v => by simp) k]
      _ ≤ ‖Φ‖ * ‖F k‖ := Φ.le_opNorm _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hC₀ (F k)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) (by positivity)
  obtain ⟨C, hC, hle⟩ := exists_norm_le_of_forall_eq_zero (D := ⊤) (T := gaugeImage he u c hc)
    (π := (0 : ↥(frameSobolevJets ℝ he) →L[ℝ] ℝ)) isClosed_univ hK (by positivity)
    (fun k _ => hest k) fun k _ h _ => hinj k h
  exact ⟨C, hC, fun k => (hle k trivial).trans_eq (by simp)⟩

/-- A functional bounded by an operator which is bounded below is represented in its range. -/
theorem exists_inner_eq_of_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (P : X →L[ℝ] Y) {C : ℝ} (hC : ∀ x, ‖x‖ ≤ C * ‖P x‖) (f : X →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x, |f x| ≤ K * ‖P x‖) :
    ∃ x, (∀ z, ⟪P x, P z⟫ = f z) ∧ ‖P x‖ ≤ K := by
  have hanti : ∀ x, ‖x‖ ≤ C.toNNReal * ‖P x‖ := fun x => (hC x).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  have hA := AddMonoidHomClass.antilipschitz_of_bound P hanti
  have hclo : IsClosed (range P) := hA.isClosed_range P.uniformContinuous
  set e := P.equivRange hA.injective hclo
  have : CompleteSpace P.range := hclo.completeSpace_coe
  set g : P.range →L[ℝ] ℝ := f ∘L (e.symm : P.range →L[ℝ] X)
  have he' : ∀ z, (e z : Y) = P z := fun z => by
    simp only [e, ContinuousLinearMap.coe_equivRange]
    rfl
  set y := (InnerProductSpace.toDual ℝ P.range).symm g
  obtain ⟨x, hx⟩ : ∃ x, P x = (y : Y) := ⟨e.symm y, by rw [← he', e.apply_symm_apply]⟩
  have hrep : ∀ z, ⟪P x, P z⟫ = f z := fun z => by
    rw [hx, ← he', ← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply]
    simp [g]
  refine ⟨x, hrep, ?_⟩
  rcases (norm_nonneg (P x)).eq_or_lt with h0 | h0
  · exact h0 ▸ hK
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq, ← real_inner_self_eq_norm_sq, hrep]
    exact (le_abs_self _).trans (hf x)

include hu in
/-- **The gauge Laplacian is solved at any configuration**: a square integrable function is the
function of the value of the operator at a jet whose value is a gauge direction, bounded by the
function; the rest of the value is the defect. -/
theorem exists_gaugeSolution_add (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    (w : Lp ℝ 2 (frameVolume e)) :
    ∃ (k : ↥(frameSobolevJets ℝ he)) (J : ↥(frameSobolevJets V₈ he)),
      tripleIncl he J = gaugeImage he u c hc k ∧
      boundedLinearization he u c hc J =
        ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple).compLpL 2 (frameVolume e) w +
          gaugeDefectImage he u c hZ k ∧
      ‖gaugeImage he u c hc k‖ ≤
        ‖tripleIncl he ∘L jetCompL he functionTriple‖ * C * ‖((tripleEquiv : V₈ →L[ℝ] TripleSpace)
          ∘L functionTriple).compLpL 2 (frameVolume e) w‖ := by
  have := completeSpace_frameSobolevJets (V := ℝ) he
  set P := gaugeImage he u c hc
  set W := ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple).compLpL 2 (frameVolume e) w
  set F := tripleIncl he ∘L jetCompL he functionTriple
  obtain ⟨k, hk, hkn⟩ := exists_inner_eq_of_bound P hCb
    ((innerSL ℝ W) ∘L F) (K := ‖F‖ * C * ‖W‖) (by positivity) fun z => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      refine (abs_real_inner_le_norm W (F z)).trans ?_
      calc ‖W‖ * ‖F z‖ ≤ ‖W‖ * (‖F‖ * (C * ‖P z‖)) := by
            gcongr
            exact (F.le_opNorm z).trans (mul_le_mul_of_nonneg_left (hCb z) (norm_nonneg F))
        _ = _ := by ring
  have hweak : ∀ q, ⟪P k, boundedLinearization he u c hc q⟫ =
      ⟪W + gaugeDefectImage he u c hZ k,
        tripleIncl he q⟫ := fun q => by
    rw [inner_gaugeImage_boundedLinearization_add hu hc hend hcs hZ, hk, inner_add_left]
    congr 1
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, F]
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple).coeFn_compLpL w,
      coeFn_tripleIncl he q,
      coeFn_tripleIncl he (jetCompL he functionTriple (jetCompL he functionPart q)),
      coeFn_jetCompL he functionTriple (jetCompL he functionPart q),
      coeFn_jetCompL he functionPart q] with x h1 h2 h3 h4 h5
    rw [h2, h3, h4, h5, h1]
    simp [inner_tripleEquiv 0, spinorInner]
  obtain ⟨J, hJ, hJT⟩ := exists_jet_of_weakSolution hend hs hu hc hlim (P k) _ hweak
  exact ⟨k, J, hJ, hJT, hkn⟩

include hu in
/-- **The gauge Laplacian is solved**: a square integrable function is the function of the value
of the operator at a jet whose value is a gauge direction, bounded by the function. -/
theorem exists_gaugeSolution (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    (w : Lp ℝ 2 (frameVolume e)) :
    ∃ (k : ↥(frameSobolevJets ℝ he)) (J : ↥(frameSobolevJets V₈ he)),
      tripleIncl he J = gaugeImage he u c hc k ∧
      boundedLinearization he u c hc J =
        ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple).compLpL 2 (frameVolume e) w ∧
      ‖gaugeImage he u c hc k‖ ≤
        ‖tripleIncl he ∘L jetCompL he functionTriple‖ * C * ‖((tripleEquiv : V₈ →L[ℝ] TripleSpace)
          ∘L functionTriple).compLpL 2 (frameVolume e) w‖ := by
  have hZ := memLp_gaugeDefect_of_monopole heq
  obtain ⟨k, J, hJ, hJT, hk⟩ := exists_gaugeSolution_add hu hc hend hs hlim hcs hZ hC hCb w
  refine ⟨k, J, hJ, ?_, hk⟩
  rw [hJT, gaugeDefectImage_eq_zero heq hZ, add_zero]

end SeibergWitten.Cylinder
