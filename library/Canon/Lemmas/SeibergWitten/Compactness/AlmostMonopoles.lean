/-
Compactness of configurations with precompact value of the equations, modulo gauge.
-/
import Canon.Lemmas.SeibergWitten.Compactness.AlmostBound
import Canon.Lemmas.SeibergWitten.Compactness.Cover
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct

/-!
# Almost monopoles subconverge

On a closed three-manifold with a frame the value of the Seiberg-Witten map has gauge invariant
norm.  So configurations with bounded value are gauge equivalent to configurations bounded in
`L²_1`; if the values at these subconverge in `L²`, so do the configurations in `L²_1`, the
quadratic part being compact and the linear part bounded below modulo a compact operator on
co-closed configurations.  In particular almost monopoles converge to monopoles after gauge.

## Main results

* `SeibergWitten.exists_gaugeEquivalent_norm_le`: the bound modulo gauge.
* `SeibergWitten.exists_subseq_tendsto_of_coclosed`: convergence in the slice.
* `SeibergWitten.exists_subseq_tendsto_gaugeEquivalent`: convergence modulo gauge.
* `SeibergWitten.exists_subseq_tendsto_monopole`: almost monopoles converge to a monopole.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.SobolevEmbedding Manifold.FrameHodge

noncomputable section

namespace SeibergWitten

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The linear part of the equations transported to the same frame is the operator on pairs. -/
theorem tripleToPair_linearizationSymbol_eq_transportLinear (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple J)) =
      transportLinear he he u x J := by
  set Λ := fun K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) =>
    tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple K))
  have hr : frameRatio he e x = 1 := by simp [frameRatio, frameMatrix_self]
  have key : ∀ K, seibergWittenAt he u 0 x K =
      seibergWittenAt he u 0 x 0 + transportLinear he he u x K
        + transportQuadratic he e (direction he u x) x K.1 K.1 := fun K => by
    rw [← transported_seibergWittenAt he he rfl 0 x (by simp [frameMatrix_self]) K,
      transportJet_self, hr]
    simp [frameMatrix_self, Matrix.one_apply]
  have h1 := (seibergWittenAt_zero_add he u 0 x J).trans (key J)
  have h2 := (seibergWittenAt_zero_add he u 0 x (-J)).trans (key (-J))
  have hneg : Λ (-J) = -Λ J := by
    simp only [Λ]
    rw [map_neg, ← neg_one_smul ℝ (pairJetToTriple J), linearizationSymbol_smul, neg_one_smul,
      map_neg]
  have h3 : seibergWittenAt he u 0 x 0 + (-Λ J)
      + (1 / 2 : ℝ) • tripleToPair (linearizationCross (direction he u x) J.1 (pairToTriple J.1)) =
      seibergWittenAt he u 0 x 0 + -transportLinear he he u x J
        + transportQuadratic he e (direction he u x) x J.1 J.1 := by
    rw [← hneg]
    simpa only [Λ, Prod.fst_neg, map_neg, LinearMap.neg_apply, neg_apply, neg_neg] using h2
  have h4 : (2 : ℝ) • Λ J = (2 : ℝ) • transportLinear he he u x J := by
    have h5 := congrArg₂ (fun a b => a - b) h1 h3
    simp only [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, sub_neg_eq_add] at h5
    rw [two_smul, two_smul]
    exact h5
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h4

end Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {F : Configuration he → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}

/-- The norm of the value of the equations is invariant under the gauge group. -/
theorem GaugeEquivalent.norm_value_eq (hE : finrank ℝ E = 3)
    (hF : ∀ c, ⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x))
    {c c' : Configuration he} (h : GaugeEquivalent he u c c') : ‖F c'‖ = ‖F c‖ := by
  obtain ⟨γ, hγ, hu, him⟩ := h
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [hF c, hF c', him.ae_seibergWittenAt hE hu η hγ, hγ.2] with x h1 h2 h3 h4
  have hz : ‖conj (γ x)‖ = 1 := by rw [Complex.norm_conj, h4]
  rw [h1, h2, h3, Prod.norm_def, Prod.norm_def,
    norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu.2 x)) hz]

/-- **The bound modulo gauge.**  A configuration with bounded value is gauge equivalent to a
co-closed one which is bounded in `L²_1`. -/
theorem exists_gaugeEquivalent_norm_le (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hF : ∀ c, ⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x)) (B : ℝ) :
    ∃ C : ℝ, ∀ c : Configuration he, ‖F c‖ ≤ B → ∃ c' : Configuration he,
      GaugeEquivalent he u c c' ∧ (∀ᵐ x ∂frameVolume e,
        ∑ i, (((c'.1 x).2 i).2 i + frameDivergence he i x * (c'.1 x).1.2 i) = 0) ∧ ‖c'‖ ≤ C := by
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨π, hπ⟩ := exists_harmonicCoordinates hh
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  replace hP : ∀ f : Configuration he, ∀ᵐ x ∂frameVolume e,
      (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2) := fun f => (hP f).mono fun x hx => hx
  obtain ⟨R, hR⟩ := exists_gaugeEquivalent_coclosed_coordinates_le hP hE hu hh horth hexp hπ
  obtain ⟨C, hC⟩ := exists_bound_of_coclosed_value hE hu hη
    (fun _ hd hc h0 => eq_zero_of_harmonicCoordinates_eq_zero hexp hπ hd hc h0) hP R B
  refine ⟨C, fun c hc => ?_⟩
  obtain ⟨c', hg, hco, hle⟩ := hR c
  exact ⟨c', hg, hco, hC c' (F c') (hF c') ((hg.norm_value_eq hE hF).le.trans hc) hco hle⟩

/-- **Convergence in the slice.**  Bounded co-closed configurations with convergent values
subconverge in `L²_1`, and the value of the limit is the limit of the values. -/
theorem exists_subseq_tendsto_of_coclosed (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hF : ∀ c, ⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x))
    {c : ℕ → Configuration he} {C : ℝ} (hC : ∀ n, ‖c n‖ ≤ C)
    (hco : ∀ n, ∀ᵐ x ∂frameVolume e,
      ∑ i, ((((c n).1 x).2 i).2 i + frameDivergence he i x * ((c n).1 x).1.2 i) = 0)
    {G : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hlim : Tendsto (fun n => F (c n)) atTop (𝓝 G)) :
    ∃ (φ : ℕ → ℕ) (c₀ : Configuration he),
      StrictMono φ ∧ Tendsto (c ∘ φ) atTop (𝓝 c₀) ∧ F c₀ = G := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ)) he
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu.1 hu.2
  obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu.1 hu.2
  obtain ⟨F₀, hF₀⟩ := exists_monopoleConstLp he hu.1 hu.2 η (memLp_pi_iff.2 hη)
  have hFeq : ∀ d, F d = F₀ + L d + Q d d := fun d =>
    Lp.ext ((hF d).trans (coeFn_monopoleValue hF₀ hL hQ d).1.symm)
  obtain ⟨φ₁, q, hφ₁, hq⟩ := exists_subseq_tendsto_bilin hE he
    (continuous_monopoleQuadratic_direction he hu.1 hu.2) (T := Q) hQ hC hC
  obtain ⟨K, hK, hKb⟩ :=
    (isCompactOperator_jetValue (V := ℍ[ℝ] × (Fin 3 → ℝ)) he).image_closedBall_subset_compact C
  obtain ⟨k₀, -, φ₂, hφ₂, hk⟩ := hK.tendsto_subseq
    (x := fun n => jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) (c (φ₁ n))) fun n =>
      hKb ⟨c (φ₁ n), mem_closedBall_zero_iff.2 (hC _), rfl⟩
  obtain ⟨CE, hCE0, hCE⟩ :=
    exists_norm_le_transportLinear he he (contMDiff_direction he u hu.1 hu.2)
  set d : ℕ → Configuration he := fun n => c (φ₁ (φ₂ n))
  have hLd : CauchySeq fun n => L (d n) := by
    have h : Tendsto (fun n => F (d n) - F₀ - Q (d n) (d n)) atTop (𝓝 (G - F₀ - q)) :=
      ((hlim.comp (hφ₁.comp hφ₂).tendsto_atTop).sub_const F₀).sub (hq.comp hφ₂.tendsto_atTop)
    refine (h.congr fun n => ?_).cauchySeq
    rw [hFeq]
    abel
  have hdist : ∀ m n, dist (d m) (d n) ≤ CE * (dist (L (d m)) (L (d n))
      + dist (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) (d m))
        (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) (d n))) := fun m n => by
    simp only [dist_eq_norm, ← map_sub]
    refine hCE (d m - d n) _ ((hL (d m - d n)).trans (ae_of_all _ fun x =>
      tripleToPair_linearizationSymbol_eq_transportLinear he u x _)) ?_
    filter_upwards [hco (φ₁ (φ₂ m)), hco (φ₁ (φ₂ n)),
      Lp.coeFn_sub (d m).1 (d n).1] with x hm hn hx
    rw [Submodule.coe_sub, hx]
    simp only [d, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, Fin.sum_univ_three] at hm hn ⊢
    linarith
  have hcau : CauchySeq d := by
    have h2 := hk.cauchySeq
    rw [Metric.cauchySeq_iff] at hLd h2 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hLd (ε / (2 * CE + 1)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := h2 (ε / (2 * CE + 1)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn => (hdist m n).trans_lt ?_⟩
    have e1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have e2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    refine (mul_le_mul_of_nonneg_left (add_le_add e1.le e2.le) hCE0).trans_lt ?_
    rw [← two_mul, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨φ₁ ∘ φ₂, c₀, hφ₁.comp hφ₂, hc₀,
    tendsto_nhds_unique (?_ : Tendsto (fun n => F (d n)) atTop (𝓝 (F c₀)))
      (hlim.comp (hφ₁.comp hφ₂).tendsto_atTop)⟩
  simp only [hFeq]
  exact (((continuous_const.add L.continuous).add
    (Q.continuous.clm_apply continuous_id)).tendsto c₀).comp hc₀

/-- **Convergence modulo gauge.**  If configurations have bounded values, and the values at
every bounded sequence of gauge equivalent configurations subconverge in `L²`, then after gauge
transformations a subsequence converges in `L²_1`. -/
theorem exists_subseq_tendsto_gaugeEquivalent (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hF : ∀ c, ⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x))
    {c : ℕ → Configuration he} {B : ℝ} (hB : ∀ n, ‖F (c n)‖ ≤ B)
    (hpre : ∀ (d : ℕ → Configuration he) (R : ℝ),
      (∀ n, GaugeEquivalent he u (c n) (d n)) → (∀ n, ‖d n‖ ≤ R) →
      ∃ (ψ : ℕ → ℕ) (G : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
        StrictMono ψ ∧ Tendsto (fun n => F (d (ψ n))) atTop (𝓝 G)) :
    ∃ (φ : ℕ → ℕ) (d : ℕ → Configuration he) (c₀ : Configuration he),
      StrictMono φ ∧ (∀ n, GaugeEquivalent he u (c (φ n)) (d n)) ∧ Tendsto d atTop (𝓝 c₀) ∧
        Tendsto (fun n => F (d n)) atTop (𝓝 (F c₀)) := by
  obtain ⟨C, hC⟩ := exists_gaugeEquivalent_norm_le hE hu hη hF B
  choose d hd hco hdC using fun n => hC (c n) (hB n)
  obtain ⟨ψ, G, hψ, hG⟩ := hpre d C hd hdC
  obtain ⟨φ, c₀, hφ, hc₀, hFc₀⟩ :=
    exists_subseq_tendsto_of_coclosed hE hu hη hF (fun n => hdC (ψ n)) (fun n => hco (ψ n)) hG
  exact ⟨ψ ∘ φ, fun n => d (ψ (φ n)), c₀, hψ.comp hφ, fun n => hd _, hc₀,
    hFc₀ ▸ hG.comp hφ.tendsto_atTop⟩

/-- **Almost monopoles converge.**  If the values tend to zero, a subsequence converges after
gauge transformations to a monopole. -/
theorem exists_subseq_tendsto_monopole (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hF : ∀ c, ⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x))
    {c : ℕ → Configuration he} (h0 : Tendsto (fun n => F (c n)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (d : ℕ → Configuration he) (c₀ : Configuration he),
      StrictMono φ ∧ (∀ n, GaugeEquivalent he u (c (φ n)) (d n)) ∧ Tendsto d atTop (𝓝 c₀) ∧
        IsMonopole he u η c₀ := by
  obtain ⟨B, hB⟩ := h0.norm.bddAbove_range
  have hnorm : ∀ d : ℕ → Configuration he, (∀ n, GaugeEquivalent he u (c n) (d n)) →
      Tendsto (fun n => F (d n)) atTop (𝓝 0) := fun d hd =>
    tendsto_zero_iff_norm_tendsto_zero.2
      ((tendsto_zero_iff_norm_tendsto_zero.1 h0).congr fun n => ((hd n).norm_value_eq hE hF).symm)
  obtain ⟨φ, d, c₀, hφ, hd, hc₀, hFd⟩ := exists_subseq_tendsto_gaugeEquivalent hE hu hη hF
    (c := c) (fun n => hB ⟨n, rfl⟩) fun d _ hd _ => ⟨id, 0, strictMono_id, hnorm d hd⟩
  refine ⟨φ, d, c₀, hφ, hd, hc₀, ?_⟩
  have hz : F c₀ = 0 := tendsto_nhds_unique hFd (tendsto_zero_iff_norm_tendsto_zero.2
    ((tendsto_zero_iff_norm_tendsto_zero.1 (h0.comp hφ.tendsto_atTop)).congr fun n =>
      ((hd n).norm_value_eq hE hF).symm))
  exact (hF c₀).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 hz)

end SeibergWitten

end
