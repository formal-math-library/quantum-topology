/-
Regular zeros in the slice have injective linearisation.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.GaugeOrthogonal
import Canon.Lemmas.SeibergWitten.Generic.Orbits
import Canon.Lemmas.SeibergWitten.Invariance.GaugeJet
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks
import Canon.SeibergWitten.Count

/-!
# Regular zeros have injective linearisation

For a closed perturbation the derivative of the Seiberg-Witten map at a monopole is orthogonal to
the directions of its gauge orbit.  So an element of the kernel of the linearised operator of an
irreducible monopole has function zero; it is then orthogonal to the range of the derivative of
the equations in the slice, and vanishes where that derivative is onto.

## Main results

* `SeibergWitten.inner_monopoleDeriv_gaugeJetDirection`: the orthogonality.
* `SeibergWitten.injective_linearization_of_surjective`: injectivity.
* `SeibergWitten.injective_linearization_of_regular_zero`: the same at regular zeros of the
  equations in the slice.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- For a closed perturbation the equations are orthogonal to every orbit direction of a smooth
function. -/
theorem inner_monopoleValue_gaugeDirectionField
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ closedTwoForms he k) {Y D : Configuration he → Lp C₇ 2 (frameVolume e)}
    (hYc : Continuous Y) (hY : ∀ c, ⇑(Y c) =ᵐ[frameVolume e]
      fun x => seibergWittenAt he u η x (c.1 x))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hDc : Continuous D)
    (hD : ∀ c, ⇑(D c) =ᵐ[frameVolume e] gaugeDirectionField he u (fun x => (c.1 x).1) w)
    (c : Configuration he) :
    ⟪pairEmbedding (frameVolume e) (Y c), pairEmbedding (frameVolume e) (D c)⟫ = 0 := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨f, hf, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he c
  refine tendsto_nhds_unique (((continuous_inner_pairEmbedding hYc hDc).tendsto c).comp hlim)
    (tendsto_const_nhds.congr fun m => ?_)
  simp only [Function.comp_apply]
  rw [inner_pairEmbedding]
  refine Eq.symm ((integral_congr_ae ?_).trans
    ((integral_configurationPairing_seibergWittenAt_gaugeDirectionField he (η := η)
      (contMDiff_direction he u hu.1 hu.2)
      (fun x => by simpa [Fin.sum_univ_three] using sum_sq_direction he u (hu.2 x))
      (fun i x => sum_direction_mul_mfderiv he u hu.2
        ((contMDiff_direction he u hu.1 hu.2).mdifferentiableAt (by simp)) (e i x))
      (fun i => ((hη.1 (i + 1) (i + 2)).memLp.integrable one_le_two))
      ((hf m).of_le (by simp)) hw).trans (by
        rw [(hη.2 w hw (HasCompactSupport.of_compactSpace _)).2, mul_zero])))
  filter_upwards [hY (FrameHodge.smoothJet he (hf m)), hD (FrameHodge.smoothJet he (hf m)),
    FrameHodge.coeFn_smoothJet he (hf m)] with x h1 h2 h3
  rw [h1, h2, h3, inner_tripleEquiv_pairToTriple]
  simp only [gaugeDirectionField, h3]

/-- **The derivative at a monopole is orthogonal to its orbit.** -/
theorem inner_monopoleDeriv_gaugeJetDirection (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ closedTwoForms he k) {c : Configuration he} (hc : IsMonopole he u η c)
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp C₇ 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    {Y : Lp C₇ 2 (frameVolume e)} {h : Configuration he}
    (hY : ⇑Y =ᵐ[frameVolume e] fun x => tripleToPair
      (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2 (pairJetToTriple (h.1 x))))
    (f : ↥(frameSobolevJets ℝ he)) :
    ⟪pairEmbedding (frameVolume e) Y, pairEmbedding (frameVolume e) (G f)⟫ = 0 := by
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu.1 hu.2
  obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu.1 hu.2
  obtain ⟨F₀, hF₀⟩ := exists_monopoleConstLp he hu.1 hu.2 η
    (memLp_pi_iff.2 fun i => (hη.1 _ _).memLp)
  obtain rfl : Y = L h + Q c h + Q h c := Lp.ext (hY.trans (coeFn_monopoleDeriv hL hQ c h).symm)
  obtain ⟨w, hw, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he f
  refine tendsto_nhds_unique ((((innerSL ℝ (pairEmbedding (frameVolume e)
      (L h + Q c h + Q h c))).comp ((pairEmbedding (frameVolume e)).comp G)).continuous.tendsto
    f).comp hlim) (tendsto_const_nhds.congr fun m => ?_)
  obtain ⟨D, hDc, hD⟩ := exists_gaugeDirectionLp he hu (hw m)
  have hG0 : G (FrameHodge.smoothJet he (hw m)) = D c := by
    refine Lp.ext ?_
    filter_upwards [hG (FrameHodge.smoothJet he (hw m)), hD c,
      FrameHodge.coeFn_smoothJet he (hw m)] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [gaugeDirectionField]
  show (0 : ℝ) = ⟪pairEmbedding (frameVolume e) _, pairEmbedding (frameVolume e) (G _)⟫
  rw [hG0]
  exact (inner_deriv_eq_zero_of_forall_inner (pairEmbedding (frameVolume e)) F₀ L Q hDc
    (fun a => inner_monopoleValue_gaugeDirectionField hu hη
      (hasFDerivAt_quadraticPolynomial F₀ L Q c).2.continuous
      (fun a => (coeFn_monopoleValue hF₀ hL hQ a).1) (hw m) hDc hD a)
    ((coeFn_monopoleValue hF₀ hL hQ c).2.1 hc) h).symm

/-- An element of the kernel of the linearised operator splits into a pair and the orbit
direction of its function, whose derivatives cancel. -/
theorem pairDeriv_add_gaugeJetDirection_eq_zero (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : Configuration he} {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp C₇ 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    {D : Configuration he → Configuration he →L[ℝ] Lp C₇ 2 (frameVolume e)}
    (hD : ∀ c h, ⇑(D c h) =ᵐ[frameVolume e] fun x => tripleToPair
      (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2 (pairJetToTriple (h.1 x))))
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
    (hq : ∀ J, ∀ᵐ x ∂frameVolume e,
      (q J).1 x = ((J.1 x).1.2.2, fun i => ((J.1 x).2 i).2.2))
    {h : ↥(frameSobolevJets V₈ he)}
    (h0 : linearizationL hE he hu (jetValueFour hE he C₇ c) h = 0) :
    D c (p h) + G (q h) = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (D c (p h)) (G (q h)), hD c (p h), hG (q h), hp h, hq h,
    coeFn_linearizationL hE he hu (jetValueFour hE he C₇ c) h, coeFn_jetValueFour hE he c,
    Lp.coeFn_zero C₇ 2 (frameVolume e), Lp.coeFn_zero TripleSpace 2 (frameVolume e)]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h0, h9, h7] at h6
  have h10 : linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2 (h.1 x) = 0 :=
    tripleEquiv.map_eq_zero_iff.1 h6.symm
  have hJ : h.1 x = pairJetToTriple (pairOfJet (h.1 x)) + functionJet (h.1 x) := by
    refine Prod.ext (by simp [pairOfJet, functionJet]) (funext fun i => ?_)
    simp [pairOfJet, functionJet]
  rw [hJ, linearizationSymbol_add] at h10
  rw [h1, Pi.add_apply, h2, h3, h4, h5, h8]
  refine Eq.trans ?_ (congrArg tripleToPair h10 |>.trans (map_zero _))
  rw [map_add]
  refine congrArg₂ (· + ·) rfl ?_
  show _ = tripleToPair (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2
    ((0, 0, (h.1 x).1.2.2), fun i => (0, 0, ((h.1 x).2 i).2.2)))
  rw [linearizationSymbol_functionJet]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- An orbit direction which is zero in the Hilbert space comes from a function which is zero
where the spinor is nonzero and has no differential. -/
theorem ae_of_pairEmbedding_gaugeJetDirection_eq_zero {c : Configuration he}
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp C₇ 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    {f : ↥(frameSobolevJets ℝ he)} (h0 : pairEmbedding (frameVolume e) (G f) = 0) :
    ∀ᵐ x ∂frameVolume e, (f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)) = 0 ∧
      (f.1 x).2 = 0 := by
  filter_upwards [hG f, Lp.coeFn_zero TripleSpace 2 (frameVolume e),
    ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : V₈ →L[ℝ] TripleSpace).comp pairToTriple) (G f)] with x h1 h2 h3
  have h4 : tripleEquiv (pairToTriple (G f x)) = 0 := h3.symm.trans
    ((congrArg (fun F : Lp TripleSpace 2 (frameVolume e) => F x) h0).trans h2)
  rw [h1, tripleEquiv.map_eq_zero_iff] at h4
  simpa [Prod.ext_iff] using h4

/-- A function without differential which is zero where a spinor is nonzero vanishes, unless the
spinor vanishes. -/
theorem eq_zero_of_smul_spinor_eq_zero [ConnectedSpace M]
    (hu : ∀ x, u x ≠ 0) {c : Configuration he}
    (hψ : ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) {f : ↥(frameSobolevJets ℝ he)}
    (hpt : ∀ᵐ x ∂frameVolume e, (f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)) = 0 ∧
      (f.1 x).2 = 0) :
    ∀ᵐ x ∂frameVolume e, (f.1 x).1 = 0 := by
  have hf : ∀ᵐ x ∂frameVolume e, (f.1 x).2 = 0 := hpt.mono fun x hx => hx.2
  obtain ⟨κ, hκ⟩ := ae_eq_const_of_frameSobolevJets he f hf
  have hκ0 : κ = 0 := by
    by_contra hne
    refine hψ ?_
    filter_upwards [hpt, hκ] with x h1 h2
    have h3 : (c.1 x).1.1 * imQ (direction he u x) = 0 :=
      (smul_eq_zero.1 (h2 ▸ h1.1)).resolve_left hne
    refine (mul_eq_zero.1 h3).resolve_right fun h4 => ?_
    have h5 := imQ_mul_imQ_of_unit (n := direction he u x)
      (by simpa [Fin.sum_univ_three] using sum_sq_direction he u (hu x))
    rw [h4, zero_mul] at h5
    simp at h5
  filter_upwards [hκ] with x h1
  exact h1.trans hκ0

/-- The function of an element of the kernel at an irreducible monopole vanishes. -/
theorem function_ae_eq_zero_of_linearization_eq_zero [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ closedTwoForms he k) {c : Configuration he} (hc : IsMonopole he u η c)
    (hψ : ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) {h : ↥(frameSobolevJets V₈ he)}
    (h0 : linearizationL hE he hu (jetValueFour hE he C₇ c) h = 0) :
    ∀ᵐ x ∂frameVolume e, (h.1 x).1.2.2 = 0 := by
  obtain ⟨G, hG⟩ := exists_gaugeJetDirection hE he hu c
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  obtain ⟨q, hq⟩ := exists_jetComp he ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))
  obtain ⟨Q, D, -, hD, -⟩ := exists_monopoleMap hE he hu.1 hu.2
  have hsum : D c (p h) + G (q h) = 0 := pairDeriv_add_gaugeJetDirection_eq_zero hE hu hG hD
    (fun J => (hp J).mono fun x hx => hx) (fun J => (hq J).mono fun x hx => hx) h0
  have hG0 : pairEmbedding (frameVolume e) (G (q h)) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    have h1 := inner_monopoleDeriv_gaugeJetDirection hE hu hη hc hG (hD c (p h)) (q h)
    rwa [eq_neg_of_add_eq_zero_left hsum, map_neg, inner_neg_left, neg_eq_zero] at h1
  filter_upwards [eq_zero_of_smul_spinor_eq_zero hu.2 hψ
    (ae_of_pairEmbedding_gaugeJetDirection_eq_zero hG hG0), hq h] with x h1 h2
  rw [h2] at h1
  exact h1

/-- **Regular zeros have injective linearisation.**  Where the derivative of the equations in the
slice is onto at an irreducible monopole, the linearised operator has no kernel. -/
theorem injective_linearization_of_surjective [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ closedTwoForms he k) {c : Configuration he} (hc : IsMonopole he u η c)
    (hψ : ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0)
    {D : ↥(frameSobolevJets V₈ he) →L[ℝ] sliceRange he}
    (hD : ∀ v, ⇑(D v : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceSymbol he u x (c.1 x).1 (v.1 x)))
    (hsurj : Function.Surjective D) :
    Function.Injective (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) := by
  set d := jetValueFour hE he C₇ c
  have hd : (d : M → C₇) =ᵐ[frameVolume e] fun x => ((c.1 x).1.1, (c.1 x).1.2) :=
    coeFn_jetValueFour hE he c
  refine (injective_iff_map_eq_zero _).2 fun h hh => injective_tripleIncl he ?_
  rw [map_zero]
  rw [← tripleGerm_linearizationL hE he hu d hd h] at hh
  have hT : linearizationL hE he hu d h = 0 := by
    refine Lp.ext ?_
    have h1 : (fun x => tripleEquiv.symm (linearizationL hE he hu d h x)) =ᵐ[frameVolume e]
        fun _ => (0 : V₈) := Germ.coe_eq.1 hh
    filter_upwards [h1, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
    rw [h2]
    exact tripleEquiv.symm.map_eq_zero_iff.1 h1
  have hf := function_ae_eq_zero_of_linearization_eq_zero hE hu hη hc hψ hT
  have hmem : tripleIncl he h ∈ sliceRange he :=
    mem_sliceRange_of_pairProj (v := fun x => (h.1 x).1) (by
      filter_upwards [coeFn_tripleIncl he h, hf] with x h1 h2
      rw [h1, pairProj_apply]
      exact congrArg tripleEquiv (Prod.ext rfl (Prod.ext rfl h2)))
  obtain ⟨v, hv⟩ := hsurj ⟨_, hmem⟩
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
  have hsplit : ⟪tripleIncl he h, (D v : Lp TripleSpace 2 (frameVolume e))⟫ =
      ⟪tripleIncl he h, linearizationL hE he hu d v⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_tripleIncl he h, hD v, coeFn_linearizationL hE he hu d v,
      coeFn_jetValueFour hE he c, hf] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, show (d : M → C₇) x = (c.1 x).1 from h4, inner_tripleEquiv (direction he u x),
      inner_tripleEquiv (direction he u x), h5, sliceSymbol]
    simp
  rw [hv, Subtype.coe_mk] at hsplit
  rw [hsplit, ← inner_linearizationL hE he hu d, hT, inner_zero_left]

/-- The derivative of the equations in the slice where the function vanishes. -/
theorem coeFn_fderiv_sliceMap [Nonempty M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e))
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h : ↥(frameSobolevJets V₈ he)) :
    ⇑(fderiv ℝ F J h : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceSymbol he u x (tripleToPair (J.1 x).1) (h.1 x)) := by
  obtain ⟨F₀, -, hF₀, -, hd⟩ := exists_sliceMap hE he hu hη
  obtain rfl : F = F₀ := funext fun J => Subtype.ext (Lp.ext ((hFe J).trans (hF₀ J).symm))
  exact hd J hJ h

/-- A regular zero of the equations in the slice with non-vanishing spinor has injective
linearisation. -/
theorem injective_linearization_of_regular_zero [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ closedTwoForms he k) {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) (h0 : F J = 0)
    (hψ : ¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0) (hsurj : Function.Surjective (fderiv ℝ F J)) :
    Function.Injective (linearization he u (fun x => (J.1 x).1.1) (fun x => (J.1 x).1.2.1)) := by
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  replace hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x) :=
    fun J => (hp J).mono fun x hx => hx
  have hlin : linearization he u (fun x => ((p J).1 x).1.1) (fun x => ((p J).1 x).1.2) =
      linearization he u (fun x => (J.1 x).1.1) (fun x => (J.1 x).1.2.1) := by
    refine LinearMap.ext fun w => Germ.coe_eq.2 ((hp J).mono fun x hx => ?_)
    show linearizationAt he u x _ _ _ = linearizationAt he u x _ _ _
    simp only [hx, pairOfJet, tripleToPair_apply]
  rw [← hlin]
  refine injective_linearization_of_surjective hE hu hη
    (isMonopole_and_coclosed_of_sliceEquation hp hJ ((sliceEquation_eq_zero_of_value hFe).1 h0)).1
    (fun hc => hψ ?_) (D := fderiv ℝ F J) (fun v => ?_) hsurj
  · filter_upwards [hc, hp J] with x h1 h2
    rw [h2] at h1
    exact h1
  · filter_upwards [coeFn_fderiv_sliceMap hE hu (memLp_pi_iff.2 fun i => (hη.1 _ _).memLp) hFe hJ v,
      hp J] with x h1 h2
    rw [h1, h2]
    rfl

end SeibergWitten

end
