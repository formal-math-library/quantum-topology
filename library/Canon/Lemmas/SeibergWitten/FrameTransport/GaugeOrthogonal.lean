/-
The transported equations and the directions of the gauge orbits.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.ChernFormClosed.Basic
import Canon.Lemmas.SeibergWitten.FrameTransport.Symmetric
import Canon.Lemmas.SeibergWitten.GaugeOrthogonality
import Canon.Lemmas.SeibergWitten.MonopoleMap.Map

/-!
# The transported equations are orthogonal to the gauge orbits

The value of the weighted equations of a second frame at a configuration `(ψ, a)` has the product
`-2 ∫ dw ∧ η` with the direction `(w ψ n, 2 dw)` of the orbit, in the Euclidean `L²` product of
the reference frame.  For smooth configurations this is the identity of the second frame; both
sides depend continuously on the configuration.  So the value is orthogonal to the orbit when the
perturbation is closed in the weak sense.

## Main results

* `SeibergWitten.inner_monopoleValue_gaugeDirection`: the product.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The Euclidean product of embedded pairs is their pairing. -/
theorem inner_tripleEquiv_pairToTriple (p q : ℍ[ℝ] × (Fin 3 → ℝ)) :
    ⟪tripleEquiv (pairToTriple p), tripleEquiv (pairToTriple q)⟫ = configurationPairing p q := by
  simp [inner_tripleEquiv_eq_add, configurationPairing, Quaternion.inner_def]

/-- The weight moves the matrix to the other factor of the pairing. -/
theorem configurationPairing_weightedRow (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (s q : ℍ[ℝ] × (Fin 3 → ℝ)) :
    configurationPairing (weightedRow A ρ s) q =
      ρ * configurationPairing s (q.1, fun m => ∑ l, A m l * q.2 l) := by
  simp [weightedRow, configurationPairing, dotProduct, Fin.sum_univ_three]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {u u' : (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The gauge direction in the variables of another frame. -/
theorem gaugeDirectionField_transport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdir : direction he' u' = direction he u)
    {f f' : M → ℍ[ℝ] × (Fin 3 → ℝ)} {x : M} (hf : (f' x).1 = (f x).1) (w : M → ℝ) :
    ((gaugeDirectionField he u f w x).1,
        fun m => ∑ l, frameMatrix he e' x m l * (gaugeDirectionField he u f w x).2 l) =
      gaugeDirectionField he' u' f' w x := by
  refine Prod.ext ?_ (funext fun m => ?_)
  · simp [gaugeDirectionField, hdir, hf]
  · simp [gaugeDirectionField, frameDeriv_eq_sum_frameMatrix_smul he e' m w x, Finset.mul_sum,
      mul_left_comm]

omit [T2Space M] in
/-- The product with a gauge direction is the pairing of the second frame. -/
theorem inner_pairEmbedding_gaugeDirection (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdir : direction he' u' = direction he u)
    {f f' : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ∀ᵐ x ∂frameVolume e', (f' x).1 = (f x).1) (w : M → ℝ)
    {S : M → ℍ[ℝ] × (Fin 3 → ℝ)} {Y G : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hY : ⇑Y =ᵐ[frameVolume e] fun x =>
      weightedRow (frameMatrix he e' x) (frameRatio he e' x) (S x))
    (hG : ⇑G =ᵐ[frameVolume e] gaugeDirectionField he u f w) :
    ⟪pairEmbedding (frameVolume e) Y, pairEmbedding (frameVolume e) G⟫ =
      ∫ x, configurationPairing (S x) (gaugeDirectionField he' u' f' w x) ∂frameVolume e' := by
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  refine (inner_pairEmbedding Y G).trans ?_
  rw [integral_frameVolume_eq_integral_frameRatio_smul he he']
  refine integral_congr_ae ?_
  filter_upwards [hY, hG, hac hf] with x h1 h2 h3
  rw [h1, h2, inner_tripleEquiv_pairToTriple, configurationPairing_weightedRow,
    gaugeDirectionField_transport he he' hdir h3 w, smul_eq_mul]

omit [BoundarylessManifold I M] [T2Space M] in
/-- The gauge directions depend continuously on the configuration. -/
theorem exists_gaugeDirectionLp [BoundarylessManifold I M] [T2Space M]
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ∃ G : Configuration he → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e), Continuous G ∧
      ∀ c, ⇑(G c) =ᵐ[frameVolume e] gaugeDirectionField he u (fun x => (c.1 x).1) w := by
  have := isFiniteMeasure_frameVolume he
  have hN : Continuous fun x => imQ (direction he u x) :=
    continuous_imQ.comp (contMDiff_direction he u hu.1 hu.2).continuous
  set A : M → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) := fun x =>
    (ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      ((w x • (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (direction he u x))).comp
        (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e) (A := A) (by
    have := hw.continuous
    fun_prop)
  have hdw : Continuous fun x => ((0, (2 : ℝ) • fun k => frameDeriv e k w x) :
      ℍ[ℝ] × (Fin 3 → ℝ)) :=
    continuous_const.prodMk ((continuous_pi fun k => continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous (hw.of_le (by simp))
        le_rfl).const_smul (2 : ℝ))
  set d := (hdw.memLp_of_hasCompactSupport (μ := frameVolume e) (p := 2)
    (HasCompactSupport.of_compactSpace _)).toLp
  refine ⟨fun c => T (jetValue he _ c) + d, (T.continuous.comp (jetValue he _).continuous).add
    continuous_const, fun c => ?_⟩
  filter_upwards [Lp.coeFn_add (T (jetValue he _ c)) d, hT (jetValue he _ c),
    coeFn_jetValue he c, MemLp.coeFn_toLp (hdw.memLp_of_hasCompactSupport (μ := frameVolume e)
      (p := 2) (HasCompactSupport.of_compactSpace _))] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4]
  refine Prod.ext ?_ ?_ <;> simp [A, gaugeDirectionField]

/-- For a configuration with smooth transport the unperturbed value is orthogonal to the orbit. -/
theorem inner_monopoleValue_gaugeDirection_of_smooth (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u)
    {Y G : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)} {c : Configuration he}
    (hY : ⇑Y =ᵐ[frameVolume e] fun x => seibergWittenAt he u (fun _ => 0) x 0
      + transportLinear he he' u' x (c.1 x)
      + transportQuadratic he e' (direction he u x) x (c.1 x).1 (c.1 x).1)
    {f : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f)
    (hc : ∀ᵐ x ∂frameVolume e',
      transportJet he e' x (c.1 x) = (f x, fun i => frameDeriv e' i f x))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hG : ⇑G =ᵐ[frameVolume e] gaugeDirectionField he u (fun x => (c.1 x).1) w) :
    ⟪pairEmbedding (frameVolume e) Y, pairEmbedding (frameVolume e) G⟫ = 0 := by
  have hval : ⇑Y =ᵐ[frameVolume e] fun x =>
      weightedRow (frameMatrix he e' x) (frameRatio he e' x)
        (seibergWittenAt he' u' (fun _ => 0) x (f x, fun i => frameDeriv e' i f x)) := by
    filter_upwards [hY, (frameVolume_absolutelyContinuous_of_frames he' he) hc] with x h1 h6
    rw [h1, ← h6]
    exact (transported_seibergWittenAt he he' hdir (fun _ => 0) x (hdet x) (c.1 x)).symm
  rw [inner_pairEmbedding_gaugeDirection he he' hdir (f' := f)
    (by filter_upwards [hc] with x hx; exact (congrArg (fun J => J.1.1) hx).symm) w hval hG,
    integral_configurationPairing_seibergWittenAt_gaugeDirectionField he'
      (contMDiff_direction he' u' hu'.1 hu'.2) (fun x => ?_)
      (fun i x => sum_direction_mul_mfderiv he' u' hu'.2
        ((contMDiff_direction he' u' hu'.1 hu'.2).mdifferentiableAt (by simp)) (e' i x))
      (fun k => integrable_zero _ _ _) (hf.of_le (by simp)) hw]
  · simp
  · simpa [Fin.sum_univ_three] using sum_direction_sq he' u' (hu'.2 x)

/-- Every configuration is a limit of configurations with smooth transport. -/
theorem exists_seq_transport_smooth (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (a : Configuration he) :
    ∃ (b : ℕ → Configuration he) (f : ℕ → M → ℍ[ℝ] × (Fin 3 → ℝ)),
      (∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (f n)) ∧ Tendsto b atTop (𝓝 a) ∧
      ∀ n, ∀ᵐ x ∂frameVolume e',
        transportJet he e' x ((b n).1 x) = (f n x, fun i => frameDeriv e' i (f n) x) := by
  obtain ⟨T, hT⟩ := exists_configurationTransport he he'
  obtain ⟨f, hf, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he' (T a)
  refine ⟨fun n => T.symm (FrameHodge.smoothJet he' (hf n)), f, hf, ?_, fun n => ?_⟩
  · have h := (T.symm.continuous.tendsto (T a)).comp hlim
    rwa [T.symm_apply_apply] at h
  · filter_upwards [hT (T.symm (FrameHodge.smoothJet he' (hf n))),
      FrameHodge.coeFn_smoothJet he' (hf n)] with x h1 h2
    rw [← h1, T.apply_symm_apply, h2]

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M]
  [BorelSpace M] in
/-- The product of a polynomial value and a continuous field of pairs is continuous. -/
theorem continuous_inner_pairEmbedding {μ : Measure M} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Y D : X → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 μ} (hY : Continuous Y)
    (hD : Continuous D) :
    Continuous fun a => ⟪pairEmbedding μ (Y a), pairEmbedding μ (D a)⟫ :=
  ((pairEmbedding μ).continuous.comp hY).inner ((pairEmbedding μ).continuous.comp hD)

/-- **The value of the transported equations against the direction of an orbit.** -/
theorem inner_monopoleValue_gaugeDirection (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F₀ : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hF₀ : ⇑F₀ =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0)
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ c, ⇑(L c) =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (c.1 x))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he e' (direction he u x) x (c.1 x).1 (h.1 x).1)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (c : Configuration he)
    {G : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ⇑G =ᵐ[frameVolume e] gaugeDirectionField he u (fun x => (c.1 x).1) w) :
    ⟪pairEmbedding (frameVolume e) (F₀ + L c + Q c c), pairEmbedding (frameVolume e) G⟫ =
      -2 * ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e := by
  obtain ⟨Z, hZ⟩ := exists_monopoleConstLp he hu.1 hu.2 (fun _ => 0) MemLp.zero'
  obtain ⟨D, hD, hDe⟩ := exists_gaugeDirectionLp he hu hw
  obtain rfl : G = D c := Lp.ext (hG.trans (hDe c).symm)
  have hY : Continuous fun a => Z + L a + Q a a :=
    (hasFDerivAt_quadraticPolynomial Z L Q c).2.continuous
  have hzero : ∀ a, ⟪pairEmbedding (frameVolume e) (Z + L a + Q a a),
      pairEmbedding (frameVolume e) (D a)⟫ = 0 := by
    intro a
    obtain ⟨b, f, hf, hb, hbn⟩ := exists_seq_transport_smooth he he' a
    refine tendsto_nhds_unique (((continuous_inner_pairEmbedding hY hD).tendsto a).comp hb)
      (tendsto_const_nhds.congr fun n => ?_)
    have hval : ⇑(Z + L (b n) + Q (b n) (b n)) =ᵐ[frameVolume e] fun x =>
        seibergWittenAt he u (fun _ => 0) x 0 + transportLinear he he' u' x ((b n).1 x)
          + transportQuadratic he e' (direction he u x) x ((b n).1 x).1 ((b n).1 x).1 := by
      filter_upwards [Lp.coeFn_add (Z + L (b n)) (Q (b n) (b n)), Lp.coeFn_add Z (L (b n)), hZ,
        hL (b n), hQ (b n) (b n)] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, Pi.add_apply]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h3 h4) h5
    exact (inner_monopoleValue_gaugeDirection_of_smooth he he' hdet hu' hdir hval (hf n) (hbn n) hw
      (hDe (b n))).symm
  have hsplit : F₀ + L c + Q c c = (F₀ - Z) + (Z + L c + Q c c) := by abel
  rw [hsplit, map_add, inner_add_left, hzero c, add_zero, inner_pairEmbedding]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F₀ Z, hF₀, hZ, hDe c] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, inner_tripleEquiv_pairToTriple, seibergWittenAt_zero,
    seibergWittenAt_zero]
  simp [configurationPairing, gaugeDirectionField, dotProduct, Fin.sum_univ_three]
  ring

end SeibergWitten
