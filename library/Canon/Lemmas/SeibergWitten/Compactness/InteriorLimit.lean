/-
Configurations which solve the equations on a region subconverge inside it.
-/
import Canon.Lemmas.SeibergWitten.Compactness.AlmostMonopoles
import Canon.Lemmas.SeibergWitten.Generic.Piece

/-!
# Convergence inside a region of solutions

On a closed three-manifold with a frame let co-closed configurations be bounded in `L²_1` and
solve the equations where a cut-off `ξ` is not zero.  The operator of the trivial configuration
carries `ξ` times a configuration to `ξ` times the quadratic part and the derivative of `ξ` times
the configuration, both compact in the configuration, so the cut-off configurations subconverge
in `L²_1`.  Nothing is asked of the values of the equations where `ξ` vanishes, and after the
gauge of Coulomb a bound on the values gives the bound on the configurations.

## Main results

* `SeibergWitten.exists_subseq_tendsto_cutoff`: convergence inside the region.
* `SeibergWitten.exists_subseq_tendsto_cutoff_gaugeEquivalent`: convergence modulo gauge.
-/

open scoped Manifold ContDiff Topology
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.SobolevEmbedding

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

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The operator of the trivial configuration on a cut-off co-closed jet. -/
theorem linearizationSymbol_cutoff (x : M) (a : ℝ) (b : Fin 3 → ℝ) (K : C₇ × (Fin 3 → C₇))
    (hdiv : ∑ i, ((K.2 i).2 i + frameDivergence he i x * K.1.2 i) = 0) :
    linearizationSymbol he u x 0 0
        (pairJetToTriple (a • K.1, fun i => a • K.2 i + b i • K.1)) =
      a • pairToTriple (tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple K))) +
        linearizationSymbol he u x 0 0 (pairJetToTriple (0, fun i => b i • K.1)) := by
  have hJ : ((a • K.1, fun i => a • K.2 i + b i • K.1) : C₇ × (Fin 3 → C₇)) =
      a • K + (0, fun i => b i • K.1) := Prod.ext (by simp) (funext fun i => by simp)
  rw [hJ, map_add, map_smul, linearizationSymbol_add, linearizationSymbol_smul]
  congr 2
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have : linearizationFunction he u x 0 (pairJetToTriple K).1.1 (pairJetToTriple K).1.2.1
      (fun i => ((pairJetToTriple K).2 i).2.1) = 0 := by
    simp [linearizationFunction, spinorInner, spinorSMul, hdiv]
  exact this

omit [BoundarylessManifold I M] [T2Space M] in
/-- Multiplication of pairs by a cut-off, read in Euclidean triples. -/
private theorem exists_scaleLp {ξ : M → ℝ} (hξ : Continuous ξ) :
    ∃ T : Lp C₇ 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      ∀ f, ⇑(T f) =ᵐ[frameVolume e] fun x => ξ x • tripleEquiv (pairToTriple (f x)) := by
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e) (A := fun x =>
    LinearMap.toContinuousLinearMap
      { toFun := fun q : C₇ => ξ x • tripleEquiv (pairToTriple q)
        map_add' := fun q q' => by rw [map_add, map_add, smul_add]
        map_smul' := fun r q => by rw [map_smul, map_smul, smul_comm, RingHom.id_apply] })
    (continuous_toContinuousLinearMap fun q => by
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      exact hξ.smul continuous_const)
  exact ⟨T, fun f => hT f⟩

omit [T2Space M] in
/-- The symbol on the derivative of a cut-off times a pair, read in Euclidean triples. -/
private theorem exists_derivativeLp (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) :
    ∃ T : Lp C₇ 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      ∀ f, ⇑(T f) =ᵐ[frameVolume e] fun x => tripleEquiv (linearizationSymbol he u x 0 0
        (pairJetToTriple (0, fun i => frameDeriv e i ξ x • f x))) := by
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e) (A := fun x =>
    LinearMap.toContinuousLinearMap
      { toFun := fun q : C₇ => tripleEquiv (linearizationSymbol he u x 0 0
          (pairJetToTriple (0, fun i => frameDeriv e i ξ x • q)))
        map_add' := fun q q' => by
          rw [← map_add, ← linearizationSymbol_add, ← map_add]
          exact congrArg _ (congrArg _ (congrArg _ (Prod.ext (add_zero 0).symm
            (funext fun i => smul_add _ _ _))))
        map_smul' := fun r q => by
          rw [RingHom.id_apply, ← map_smul, ← linearizationSymbol_smul, ← map_smul]
          exact congrArg _ (congrArg _ (congrArg _ (Prod.ext (smul_zero r).symm
            (funext fun i => smul_comm _ _ _)))) })
    (continuous_toContinuousLinearMap fun q => by
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      have hd : ∀ i, Continuous (frameDeriv e i ξ) := fun i =>
        continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hξ (by simp)
      let S : M → (V₈ × (Fin 3 → V₈)) →L[ℝ] V₈ := fun x => LinearMap.toContinuousLinearMap
        { toFun := linearizationSymbol he u x 0 0
          map_add' := linearizationSymbol_add he u x 0 0
          map_smul' := linearizationSymbol_smul he u x 0 0 }
      have hS : Continuous S := continuous_toContinuousLinearMap fun J =>
        continuous_linearizationSymbol_zero he hu.1 hu.2 J
      exact tripleEquiv.continuous.comp (hS.clm_apply
        (pairJetToTriple.continuous_of_finiteDimensional.comp
          (continuous_const.prodMk (continuous_pi fun i => (hd i).smul continuous_const)))))
  exact ⟨T, fun f => hT f⟩

omit [T2Space M] [CompactSpace M] in
/-- Where a configuration solves the equations its linear part is minus the other two parts. -/
private theorem ae_linear_eq_neg {L : Configuration he →L[ℝ] Lp C₇ 2 (frameVolume e)}
    {F₀ q y : Lp C₇ 2 (frameVolume e)} {c : Configuration he} {ξ : M → ℝ}
    (hy : y = F₀ + L c + q) {f : M → C₇} (hf : ⇑y =ᵐ[frameVolume e] f)
    (hzero : ∀ᵐ x ∂frameVolume e, ξ x ≠ 0 → f x = 0) :
    ∀ᵐ x ∂frameVolume e, ξ x ≠ 0 → L c x = -(F₀ + q : Lp C₇ 2 (frameVolume e)) x := by
  subst hy
  filter_upwards [hf, hzero, Lp.coeFn_add (F₀ + L c) q, Lp.coeFn_add F₀ (L c),
    Lp.coeFn_add F₀ q] with x h1 h2 h3 h4 h5 hx
  have key : F₀ x + L c x + q x = 0 := by
    rw [← h2 hx, ← h1, h3, Pi.add_apply, h4, Pi.add_apply]
  rw [h5, Pi.add_apply, eq_neg_iff_add_eq_zero, ← key]
  abel

/-- Scaling pairs read in Euclidean triples is odd. -/
private theorem add_scale_congr_neg (P : TripleSpace) (t : ℝ) {z z' : C₇} (h : z = -z') :
    P + t • tripleEquiv (pairToTriple z) = P + -(t • tripleEquiv (pairToTriple z')) := by
  subst h
  exact congrArg (P + ·)
    (map_neg ((t • (tripleEquiv : V₈ →ₗ[ℝ] TripleSpace)).comp pairToTriple.toLinearMap) z')

/-- The operator of the trivial configuration on a cut-off co-closed solution. -/
private theorem linearizationL_cutoff (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {F₀ : Lp C₇ 2 (frameVolume e)}
    (hF₀ : ⇑F₀ =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0)
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ] Lp C₇ 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => monopoleQuadratic (direction he u x) (c.1 x).1 (h.1 x).1)
    {ξ : M → ℝ} {C : Configuration he →L[ℝ] Configuration he}
    (hC : ∀ c, ((C c).1 : M → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e] fun x =>
      (ξ x • (c.1 x).1, fun i => ξ x • (c.1 x).2 i + frameDeriv e i ξ x • (c.1 x).1))
    {ι : Configuration he →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hι : ∀ c, ∀ᵐ x ∂frameVolume e,
      (ι c).1 x = (pairToTriple (c.1 x).1, fun i => pairToTriple ((c.1 x).2 i)))
    {M₁ M₂ : Lp C₇ 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hM₁ : ∀ f, ⇑(M₁ f) =ᵐ[frameVolume e] fun x => ξ x • tripleEquiv (pairToTriple (f x)))
    (hM₂ : ∀ f, ⇑(M₂ f) =ᵐ[frameVolume e] fun x => tripleEquiv (linearizationSymbol he u x 0 0
      (pairJetToTriple (0, fun i => frameDeriv e i ξ x • f x))))
    (c : Configuration he)
    (hco : ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) = 0)
    (hzero : ∀ᵐ x ∂frameVolume e, ξ x ≠ 0 → seibergWittenAt he u η x (c.1 x) = 0) :
    linearizationL hE he hu 0 (ι (C c)) = M₂ (jetValue he C₇ c) - M₁ (F₀ + Q c c) := by
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu.1 hu.2
  refine Lp.ext ?_
  have hlin := ae_linear_eq_neg (c := c) (ξ := ξ) rfl
    (coeFn_monopoleValue (η := η) hF₀ hL hQ c).1 hzero
  filter_upwards [coeFn_linearizationL hE he hu 0 (ι (C c)), hι (C c), hC c,
    Lp.coeFn_zero C₇ 4 (frameVolume e), hco, hlin, hM₁ (F₀ + Q c c),
    hM₂ (jetValue he C₇ c), coeFn_jetValue he c,
    Lp.coeFn_sub (M₂ (jetValue he C₇ c)) (M₁ (F₀ + Q c c)),
    hL c] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h13
  rw [h1, h4, h2, h10, Pi.sub_apply, h7, h8, h9, h3]
  show tripleEquiv (linearizationSymbol he u x 0 0
    (pairJetToTriple (ξ x • (c.1 x).1, fun i => ξ x • (c.1 x).2 i
      + frameDeriv e i ξ x • (c.1 x).1))) = _
  rw [linearizationSymbol_cutoff x _ _ _ h5, map_add, map_smul, sub_eq_add_neg, add_comm, ← h13]
  by_cases hx : ξ x = 0
  · simp [hx]
  · exact add_scale_congr_neg _ _ (h6 hx)

/-- **Convergence inside the region.**  If co-closed configurations bounded in `L²_1` solve the
equations where `ξ` is not zero, the configurations cut off by `ξ` subconverge in `L²_1`. -/
theorem exists_subseq_tendsto_cutoff (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) {C : Configuration he →L[ℝ] Configuration he}
    (hC : ∀ c, ((C c).1 : M → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e] fun x =>
      (ξ x • (c.1 x).1, fun i => ξ x • (c.1 x).2 i + frameDeriv e i ξ x • (c.1 x).1))
    {c : ℕ → Configuration he} {R : ℝ} (hR : ∀ n, ‖c n‖ ≤ R)
    (hco : ∀ n, ∀ᵐ x ∂frameVolume e,
      ∑ i, ((((c n).1 x).2 i).2 i + frameDivergence he i x * ((c n).1 x).1.2 i) = 0)
    (hzero : ∀ n, ∀ᵐ x ∂frameVolume e, ξ x ≠ 0 → seibergWittenAt he u η x ((c n).1 x) = 0) :
    ∃ (φ : ℕ → ℕ) (c₀ : Configuration he),
      StrictMono φ ∧ Tendsto (fun n => C (c (φ n))) atTop (𝓝 c₀) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu.1 hu.2
  obtain ⟨F₀, hF₀⟩ := exists_monopoleConstLp he hu.1 hu.2 η (memLp_pi_iff.2 hη)
  obtain ⟨ι, hι⟩ := exists_jetComp he pairToTriple
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  obtain ⟨M₁, hM₁⟩ := exists_scaleLp (e := e) hξ.continuous
  obtain ⟨M₂, hM₂⟩ := exists_derivativeLp he hu hξ
  set T := linearizationL hE he hu 0
  have hT : ∀ n, T (ι (C (c n))) = M₂ (jetValue he C₇ (c n)) - M₁ (F₀ + Q (c n) (c n)) := fun n =>
    linearizationL_cutoff hE hu hF₀ hQ hC hι hM₁ hM₂ (c n) (hco n) (hzero n)
  -- subsequences
  obtain ⟨φ₁, q, hφ₁, hq⟩ := exists_subseq_tendsto_bilin hE he
    (continuous_monopoleQuadratic_direction he hu.1 hu.2) (T := Q) hQ hR hR
  obtain ⟨K, hK, hKb⟩ :=
    (isCompactOperator_jetValue (V := C₇) he).image_closedBall_subset_compact R
  obtain ⟨k₀, -, φ₂, hφ₂, hk⟩ := hK.tendsto_subseq
    (x := fun n => jetValue he C₇ (c (φ₁ n))) fun n =>
      hKb ⟨c (φ₁ n), mem_closedBall_zero_iff.2 (hR _), rfl⟩
  obtain ⟨C', hC'0, hC'⟩ := (compactResolvent_linearizationL hE he hu 0).exists_norm_le
  obtain ⟨φ₃, J₀, hφ₃, hJ₀⟩ := exists_subseq_tendsto_of_estimate (isCompactOperator_tripleIncl he)
    hC'0 hC' (x := fun n => ι (C (c (φ₁ (φ₂ n))))) (R := ‖ι‖ * (‖C‖ * R))
    (fun n => (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((C.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hR _) C.opNorm_nonneg)) ι.opNorm_nonneg)) (by
      show CauchySeq fun n => T (ι (C (c (φ₁ (φ₂ n)))))
      simp only [hT]
      exact (((M₂.continuous.tendsto _).comp hk).sub ((M₁.continuous.tendsto _).comp
        ((hq.comp hφ₂.tendsto_atTop).const_add F₀))).cauchySeq)
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, p J₀, hφ₁.comp (hφ₂.comp hφ₃), ?_⟩
  refine ((p.continuous.tendsto J₀).comp hJ₀).congr fun n => Subtype.ext (Lp.ext ?_)
  filter_upwards [hp (ι (C (c (φ₁ (φ₂ (φ₃ n)))))), hι (C (c (φ₁ (φ₂ (φ₃ n)))))] with x h1 h2
  simp only [Function.comp_apply]
  rw [h1, h2]
  simp

/-- **Convergence modulo gauge.**  Configurations with bounded values which solve the equations
where `ξ` is not zero are gauge equivalent to co-closed configurations bounded in `L²_1` which,
cut off by `ξ`, subconverge in `L²_1`. -/
theorem exists_subseq_tendsto_cutoff_gaugeEquivalent (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    {F : Configuration he → Lp C₇ 2 (frameVolume e)}
    (hF : ∀ c, ⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x))
    {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) {C : Configuration he →L[ℝ] Configuration he}
    (hC : ∀ c, ((C c).1 : M → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e] fun x =>
      (ξ x • (c.1 x).1, fun i => ξ x • (c.1 x).2 i + frameDeriv e i ξ x • (c.1 x).1))
    {c : ℕ → Configuration he} {B : ℝ} (hB : ∀ n, ‖F (c n)‖ ≤ B)
    (hzero : ∀ n, ∀ᵐ x ∂frameVolume e, ξ x ≠ 0 → seibergWittenAt he u η x ((c n).1 x) = 0) :
    ∃ (φ : ℕ → ℕ) (d : ℕ → Configuration he) (c₀ : Configuration he) (R : ℝ),
      StrictMono φ ∧ (∀ n, GaugeEquivalent he u (c (φ n)) (d n)) ∧ (∀ n, ‖d n‖ ≤ R) ∧
        Tendsto (fun n => C (d n)) atTop (𝓝 c₀) := by
  obtain ⟨R, hR⟩ := exists_gaugeEquivalent_norm_le hE hu hη hF B
  choose d hd hco hdR using fun n => hR (c n) (hB n)
  obtain ⟨φ, c₀, hφ, hc₀⟩ := exists_subseq_tendsto_cutoff hE hu hη hξ hC hdR hco fun n => by
    obtain ⟨γ, hγ, -, him⟩ := hd n
    filter_upwards [hzero n, him.ae_seibergWittenAt hE hu η hγ] with x hx hk hξx
    rw [hk, hx hξx]
    refine Prod.ext ?_ rfl
    simp [spinorSMul]
  exact ⟨φ, fun n => d (φ n), c₀, R, hφ, fun n => hd _, fun n => hdR _, hc₀⟩

end SeibergWitten

end
