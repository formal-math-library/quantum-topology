/-
The screened gauge phase of a one-form on a manifold with an end.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.WeakPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection
import Canon.Lemmas.SeibergWitten.Cylinder.EndSmoothness

/-!
# The screened gauge phase

For a smooth pair `p` of class `L²_1` and a smooth configuration `c` whose gauge directions bound
their functions, the function `k` whose gauge direction `P k = (k ψ n, 2 dk, 0)` is opposite to
the projection of `p` on the gauge directions is smooth, its gauge direction is of class `L²_1`,
and the function component of the operator vanishes on `p + P k`.  The gauge direction is bounded
by `p` in `L²`.  At a configuration which is no monopole the pair `(P k, k)` solves weakly a
system with smooth coefficients, from which `k` is smooth.

## Main results

* `SeibergWitten.Cylinder.jet_ae_eq_of_value`: the jet of a smooth representative.
* `SeibergWitten.Cylinder.exists_pairPhase`: the phase of a pair at any configuration.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}

/-- A jet with a smooth value carries its derivatives. -/
theorem jet_ae_eq_of_value {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (J : ↥(frameSobolevJets V he)) {F : M → V} (hF : ContMDiff I 𝓘(ℝ, V) ∞ F)
    (h : (fun x => (J.1 x).1) =ᵐ[frameVolume e] F) :
    ∀ᵐ x ∂frameVolume e, J.1 x = (F x, fun i => frameDeriv e i F x) := by
  have hd : ∀ i, (fun x => (J.1 x).2 i) =ᵐ[frameVolume e] fun x => frameDeriv e i F x := fun i =>
    ((J.2 i).congr h (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_frameDeriv he i (hF.of_le (by simp)))
  filter_upwards [h, ae_all_iff.2 hd] with x h1 h2
  exact Prod.ext h1 (funext h2)

omit [T2Space M] [SigmaCompactSpace M] in
/-- Against the triples of functions only the function of a triple counts. -/
private theorem inner_functionTriple_eq_neg {a b : Lp TripleSpace 2 (frameVolume e)}
    (h : ∀ᵐ x ∂frameVolume e,
      functionPart (tripleEquiv.symm (a x)) + functionPart (tripleEquiv.symm (b x)) = 0)
    (z : ↥(frameSobolevJets ℝ he)) :
    ⟪a, tripleIncl he (jetCompL he functionTriple z)⟫ =
      -⟪b, tripleIncl he (jetCompL he functionTriple z)⟫ := by
  rw [← inner_neg_left, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, Lp.coeFn_neg b, coeFn_tripleIncl he (jetCompL he functionTriple z),
    coeFn_jetCompL he functionTriple z] with x a1 a2 a3 a4
  rw [a2, a3, a4, Pi.neg_apply]
  obtain ⟨v, hv⟩ := tripleEquiv.surjective (b x)
  obtain ⟨v', hv'⟩ := tripleEquiv.surjective (a x)
  rw [← hv, ← hv', ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at a1
  rw [← hv, ← hv', ← map_neg tripleEquiv]
  rw [functionPart_apply, functionPart_apply] at a1
  simp [inner_tripleEquiv 0, spinorInner, eq_neg_of_add_eq_zero_left a1]

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

include hu in
/-- A function whose gauge direction is smooth almost everywhere is smooth almost everywhere,
and so is its gauge direction as a jet. -/
private theorem exists_smooth_rep {k : ↥(frameSobolevJets ℝ he)}
    {J : ↥(frameSobolevJets V₈ he)} (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hJ : tripleIncl he J = gaugeImage he u c hc k) {h₀ : M → TripleSpace}
    (hh₀ : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ h₀)
    (hh : gaugeImage he u c hc k =ᵐ[frameVolume e] h₀) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      ∀ᵐ x ∂frameVolume e, J.1 x = (pairToTriple (gaugeDirectionField he u c w x),
        fun i => frameDeriv e i (fun y => pairToTriple (gaugeDirectionField he u c w y)) x) := by
  set L : Fin 3 → TripleSpace →L[ℝ] ℝ := fun i => (1 / 2 : ℝ) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) ∘L
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ) ∘L
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) ∘L
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)) with hL
  have hd : ∀ i, (fun x => (k.1 x).2 i) =ᵐ[frameVolume e] fun x => L i (h₀ x) := fun i => by
    filter_upwards [hh, coeFn_gaugeImage hc k] with x h1 h2
    rw [← h1, h2]
    simp [hL]
  obtain ⟨w, hw, hwk, -⟩ := exists_contMDiff_ae_eq_of_isWeakFrameDeriv
    (f := fun x => (k.1 x).1) (he := he)
    ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp k.1))
    (g := fun i x => L i (h₀ x)) (fun i => (L i).contMDiff.comp hh₀)
    fun i => (k.2 i).congr (ae_eq_refl _) (hd i)
  have hk := jet_ae_eq_of_value k hw hwk
  have hG : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (gaugeDirectionField he u c w y) :=
    pairToTriple.contMDiff.comp (contMDiff_gaugeDirectionField he hu hcs hw)
  refine ⟨w, hw, hk, jet_ae_eq_of_value J hG ?_⟩
  filter_upwards [coeFn_tripleIncl he J, coeFn_gaugeImage hc k, hk] with x h1 h2 h3
  rw [hJ, h2] at h1
  rw [← tripleEquiv.injective h1, h3]
  rfl

/-- The part of a triple which is a pair. -/
private def pairProj : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairToTriple ∘L tripleToPair ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

/-- The defect and the pair, on a pair with a function. -/
private theorem defect_add_pairProj (r φ : ℍ[ℝ]) (a : Fin 3 → ℝ) (t : ℝ) :
    ((functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).smulRight
        (tripleEquiv ((r, 0, 0) : V₈)) + pairProj)
      (tripleEquiv ((φ, a, 0) : V₈) + tripleEquiv ((0, 0, t) : V₈)) =
      t • tripleEquiv ((r, 0, 0) : V₈) + tripleEquiv ((φ, a, 0) : V₈) := by
  rw [← map_add tripleEquiv]
  simp [pairProj]

/-- The pair of a pair with a function. -/
private theorem pairProj_add (φ : ℍ[ℝ]) (a : Fin 3 → ℝ) (t : ℝ) :
    pairProj (tripleEquiv ((φ, a, 0) : V₈) + tripleEquiv ((0, 0, t) : V₈)) =
      tripleEquiv ((φ, a, 0) : V₈) := by
  rw [← map_add tripleEquiv]
  simp [pairProj]

include hu in
/-- The pair of a gauge direction and its function solves weakly a system with smooth coefficients,
so the gauge direction is smooth. -/
private theorem exists_smooth_gaugeImage (hend : IsCylindricalEnd he u τ)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (hZs : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ (gaugeDefect he u c))
    {k : ↥(frameSobolevJets ℝ he)} {J : ↥(frameSobolevJets V₈ he)}
    (hJ : tripleIncl he J = gaugeImage he u c hc k) {W : Lp TripleSpace 2 (frameVolume e)}
    (hTJ : boundedLinearization he u c hc J = W + gaugeDefectImage he u c hZ k)
    {W₀ : M → TripleSpace} (hW₀ : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ W₀)
    (hW : W =ᵐ[frameVolume e] W₀) :
    ∃ h₀ : M → TripleSpace, ContMDiff I 𝓘(ℝ, TripleSpace) ∞ h₀ ∧
      gaugeImage he u c hc k =ᵐ[frameVolume e] h₀ := by
  set K := tripleIncl he (jetCompL he functionTriple k) with hK
  set P := gaugeImage he u c hc k with hP
  have hZ' : MemLp (fun x => gaugeDefect he u c x + pairProj) ∞ (frameVolume e) :=
    hZ.add (memLp_top_const pairProj)
  have hKx : ∀ᵐ x ∂frameVolume e, K x = tripleEquiv ((0, 0, (k.1 x).1) : V₈) := by
    filter_upwards [coeFn_tripleIncl he (jetCompL he functionTriple k),
      coeFn_jetCompL he functionTriple k] with x h1 h2
    rw [hK, h1, h2]
    rfl
  have hsplit : fieldMulL (frameVolume e) _ hZ' (P + K) = gaugeDefectImage he u c hZ k + P :=
    Lp.ext (by
    filter_upwards [coeFn_fieldMulL hZ' (P + K), Lp.coeFn_add P K,
      Lp.coeFn_add (gaugeDefectImage he u c hZ k) P, coeFn_gaugeImage hc k, hKx,
      coeFn_gaugeDefectImage hZ k] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, hP, h4, h5, h6]
    exact defect_add_pairProj _ _ _ _)
  have hweak : ∀ b, ⟪P + K, boundedLinearization he u c hc b⟫ =
      ⟪W, tripleIncl he b⟫ + ⟪fieldMulL (frameVolume e) _ hZ' (P + K), tripleIncl he b⟫ :=
    fun b => by
    have h1 : ⟪P, boundedLinearization he u c hc b⟫ =
        ⟪boundedLinearization he u c hc J, tripleIncl he b⟫ := by
      rw [← hJ]
      exact (inner_boundedLinearization hend hu hc J b).symm
    have h2 : ⟪K, boundedLinearization he u c hc b⟫ = ⟪P, tripleIncl he b⟫ :=
      (inner_boundedLinearization hend hu hc _ b).symm
    rw [inner_add_left, h1, h2, hTJ, hsplit, inner_add_left, inner_add_left, add_assoc]
  obtain ⟨h₀, hh₀, hh⟩ := exists_contMDiff_ae_eq_of_weakSolution_field hu hcs hc
    (hZs.add contMDiff_const) hZ' hweak hW₀ hW
  refine ⟨fun x => pairProj (h₀ x), pairProj.contMDiff.comp hh₀, ?_⟩
  filter_upwards [hh, Lp.coeFn_add P K, coeFn_gaugeImage hc k, hKx] with x h1 h2 h3 h4
  rw [← h1, h2, Pi.add_apply, h4, hP, h3]
  exact (pairProj_add _ _ _).symm

include hu in
/-- Smooth weak solutions of the screened equation. -/
private theorem exists_screenPhase_jet (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (hZs : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ (gaugeDefect he u c))
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    {p : M → C₇} (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) (Dp : ↥(frameSobolevJets V₈ he))
    (hDp : ∀ᵐ x ∂frameVolume e, Dp.1 x =
      (pairToTriple (p x), fun i => frameDeriv e i (fun y => pairToTriple (p y)) x)) :
    ∃ (w : M → ℝ) (k : ↥(frameSobolevJets ℝ he)) (J : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      (∀ᵐ x ∂frameVolume e, J.1 x = (pairToTriple (gaugeDirectionField he u c w x),
        fun i => frameDeriv e i (fun y => pairToTriple (gaugeDirectionField he u c w y)) x)) ∧
      tripleIncl he J = gaugeImage he u c hc k ∧
      boundedLinearization he u c hc J =ᵐ[frameVolume e] fun x => tripleEquiv (functionTriple
        (-functionPart (tripleEquiv.symm (boundedLinearization he u c hc Dp x)))) +
          gaugeDefectImage he u c hZ k x := by
  set T := boundedLinearization he u c hc
  set P := gaugeImage he u c hc
  set L : TripleSpace →L[ℝ] ℝ := -(functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈))
    with hLdef
  set F : ℝ →L[ℝ] TripleSpace := (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L functionTriple with hFdef
  set w₀ : Lp ℝ 2 (frameVolume e) := L.compLpL 2 (frameVolume e) (T Dp) with hw₀
  obtain ⟨k, J, hJ, hTJ, -⟩ := exists_gaugeSolution_add hu hc hend hs hlim hcs hZ hC hCb w₀
  have hFw : T J =ᵐ[frameVolume e] fun x => F (L (T Dp x)) + gaugeDefectImage he u c hZ k x := by
    rw [hTJ]
    filter_upwards [Lp.coeFn_add (F.compLpL 2 (frameVolume e) w₀) (gaugeDefectImage he u c hZ k),
      F.coeFn_compLpL w₀, L.coeFn_compLpL (T Dp)] with x h0 h1 h2
    rw [h0, Pi.add_apply, h1, hw₀, h2]
  have hsm : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ fun x => F (L (tripleEquiv
      (linearizedValue he u c (fun y => pairToTriple (p y)) x))) :=
    F.contMDiff.comp (L.contMDiff.comp ((tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp
      (contMDiff_linearizedValue he hu hcs (pairToTriple.contMDiff.comp hp))))
  obtain ⟨h₀, hh₀, hh⟩ := exists_smooth_gaugeImage hu hc hend hcs hZ hZs hJ hTJ hsm (by
    filter_upwards [F.coeFn_compLpL w₀, L.coeFn_compLpL (T Dp), coeFn_boundedLinearization hc Dp,
      hDp] with x g1 g2 h2 h3
    rw [g1, hw₀, g2, h2, h3]
    rfl)
  obtain ⟨w, hw, hkw, hJw⟩ := exists_smooth_rep hu hc hcs hJ hh₀ hh
  have hFw' : T J =ᵐ[frameVolume e] fun x => tripleEquiv (functionTriple
      (-functionPart (tripleEquiv.symm (T Dp x)))) + gaugeDefectImage he u c hZ k x := by
    filter_upwards [hFw] with x hx
    rw [hx]
    simp [hLdef, hFdef]
  exact ⟨w, k, J, hw, hkw, hJw, hJ, hFw'⟩

include hu in
/-- **The phase of a pair at any configuration.** -/
theorem exists_pairPhase (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (hZs : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ (gaugeDefect he u c))
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    {p : M → C₇} (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) (Dp : ↥(frameSobolevJets V₈ he))
    (hDp : ∀ᵐ x ∂frameVolume e, Dp.1 x =
      (pairToTriple (p x), fun i => frameDeriv e i (fun y => pairToTriple (p y)) x)) :
    ∃ (w : M → ℝ) (k : ↥(frameSobolevJets ℝ he)) (J : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      (∀ᵐ x ∂frameVolume e, J.1 x = (pairToTriple (gaugeDirectionField he u c w x),
        fun i => frameDeriv e i (fun y => pairToTriple (gaugeDirectionField he u c w y)) x)) ∧
      tripleIncl he J = gaugeImage he u c hc k ∧
      (∀ z, ⟪gaugeImage he u c hc k, gaugeImage he u c hc z⟫ =
        -⟪tripleIncl he Dp, gaugeImage he u c hc z⟫) ∧
      ‖gaugeImage he u c hc k‖ ≤ ‖tripleIncl he Dp‖ ∧
      ∀ᵐ x ∂frameVolume e, functionPart (tripleEquiv.symm (boundedLinearization he u c hc J x)) +
        functionPart (tripleEquiv.symm (boundedLinearization he u c hc Dp x)) = 0 := by
  obtain ⟨w, k, J, hw, hkw, hJw, hJ, hFw⟩ :=
    exists_screenPhase_jet hu hc hend hs hlim hcs hZ hZs hC hCb hp Dp hDp
  set T := boundedLinearization he u c hc
  set P := gaugeImage he u c hc
  have hfn : ∀ᵐ x ∂frameVolume e, functionPart (tripleEquiv.symm (T J x)) +
      functionPart (tripleEquiv.symm (T Dp x)) = 0 := by
    filter_upwards [hFw, coeFn_gaugeDefectImage hZ k] with x hx hx'
    rw [hx, hx', map_add, map_add, map_smul, map_smul]
    simp only [ContinuousLinearEquiv.symm_apply_apply, functionPart_apply, functionTriple_apply]
    simp
  have horth : ∀ z, ⟪P k, P z⟫ = -⟪tripleIncl he Dp, P z⟫ := fun z => by
    have h1 : ⟪P k, P z⟫ = ⟪T J, tripleIncl he (jetCompL he functionTriple z)⟫ := by
      rw [← hJ]
      exact (inner_boundedLinearization hend hu hc J _).symm
    rw [h1, inner_functionTriple_eq_neg hfn z, inner_boundedLinearization hend hu hc]
    rfl
  refine ⟨w, k, J, hw, hkw, hJw, hJ, horth, ?_, hfn⟩
  rcases (norm_nonneg (P k)).eq_or_lt with h0 | h0
  · exact le_of_eq_of_le h0.symm (norm_nonneg (tripleIncl he Dp))
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq, ← real_inner_self_eq_norm_sq, horth]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

end SeibergWitten.Cylinder

end
