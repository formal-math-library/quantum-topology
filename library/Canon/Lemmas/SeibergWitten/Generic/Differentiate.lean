/-
Derivatives of solutions of the linearised Seiberg-Witten operator are weak solutions.
-/
import Canon.Lemmas.SeibergWitten.Generic.Coefficients
import Canon.Lemmas.SpectralFlow.CompactResolvent.WeakSolution
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.SobolevEmbedding.Algebra

/-!
# Differentiated weak solutions

Let `T₀` be the linearised operator of the trivial configuration on a closed three-manifold with
a frame and `B` a smooth symmetric field of bilinear maps.  A square integrable weak solution of
`T₀ v + B (c, v) = g` with `c` of class `L⁴` is of class `L²_1`.  If `v` is of class `L²_1` and
`T₀ v` has a weak derivative along a frame field, the derivative of `v` along that field is a weak
solution, with the commutator of the derivative and `T₀` in the right hand side.

## Main definitions

* `SeibergWitten.operatorZeroAt`: the operator `T₀` at a point, on jets.
* `SeibergWitten.derivCommutator`: the commutator of `T₀` and a derivative along the frame.

## Main results

* `Manifold.clm_eq_zero_of_forall_contMDiff`: smooth jets are dense in `L²_1`.
* `SeibergWitten.exists_jet_of_weakSolution`: weak solutions are of class `L²_1`.
* `SeibergWitten.exists_jet_frameDeriv`: differentiated solutions.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Smooth jets are dense.**  A continuous linear map on jets of class `L²_1` which vanishes on
the jets of smooth functions vanishes. -/
theorem clm_eq_zero_of_forall_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    (Φ : ↥(frameSobolevJets V he) →L[ℝ] F)
    (h : ∀ (f : M → V) (J : ↥(frameSobolevJets V he)), ContMDiff I 𝓘(ℝ, V) ∞ f →
      (∀ᵐ x ∂frameVolume e, J.1 x = (f x, fun i => frameDeriv e i f x)) → Φ J = 0) : Φ = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine ContinuousLinearMap.ext fun J => ?_
  have hf : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1)
  have hg : ∀ i, MemLp (fun x => (J.1 x).2 i) 2 (frameVolume e) := fun i =>
    ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' (Lp.memLp J.1)
  obtain ⟨w, hw, hw2, hdw⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto he hf hg J.2
  have hwm : ∀ n, MemLp (w n) 2 (frameVolume e) := fun n =>
    (hw n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdwm : ∀ n i, MemLp (frameDeriv e i (w n)) 2 (frameVolume e) := fun n i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
      (hw n)).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : ∀ n, MemLp (fun x => (w n x, fun i => frameDeriv e i (w n) x)) 2 (frameVolume e) :=
    fun n => memLp_prod_iff.mpr ⟨hwm n, memLp_pi_iff.mpr fun i => hdwm n i⟩
  set Jn : ℕ → ↥(frameSobolevJets V he) := fun n => sobolevJetOf he _ (hm n) fun i =>
    isWeakFrameDeriv_frameDeriv he i ((hw n).of_le (by simp))
  have hlim : Tendsto Jn atTop (𝓝 J) := by
    rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => eLpNorm (w n - fun x => (J.1 x).1) 2 (frameVolume e) +
        ∑ i, eLpNorm (frameDeriv e i (w n) - fun x => (J.1 x).2 i) 2 (frameVolume e))
      (by simpa using hw2.add (tendsto_finsetSum _ fun i _ => hdw i)) (fun n => zero_le) fun n => ?_
    have h1 : AEStronglyMeasurable
        (fun x => ‖w n x - (J.1 x).1‖) (frameVolume e) := ((hwm n).sub hf).1.norm
    have h2 : ∀ i, AEStronglyMeasurable
        (fun x => ‖frameDeriv e i (w n) x - (J.1 x).2 i‖) (frameVolume e) := fun i =>
      ((hdwm n i).sub (hg i)).1.norm
    refine le_trans (eLpNorm_mono_ae (g := (fun x => ‖w n x - (J.1 x).1‖) +
      ∑ i, fun x => ‖frameDeriv e i (w n) x - (J.1 x).2 i‖) ?_) ?_
    · filter_upwards [sobolevJetOf_ae he _ (hm n) fun i =>
        isWeakFrameDeriv_frameDeriv he i ((hw n).of_le (by simp))] with x hx
      rw [Pi.sub_apply, hx, Pi.add_apply, Finset.sum_apply,
        Real.norm_of_nonneg (by positivity)]
      refine max_le (le_add_of_nonneg_right (by positivity)) ((pi_norm_le_iff_of_nonneg
        (by positivity)).2 fun i => le_add_of_nonneg_of_le (norm_nonneg _)
          (Finset.single_le_sum (f := fun i => ‖frameDeriv e i (w n) x - (J.1 x).2 i‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
    · refine (eLpNorm_add_le h1 (Finset.aestronglyMeasurable_sum _ fun i _ => h2 i)
        one_le_two).trans (add_le_add ?_ ((eLpNorm_sum_le (fun i _ => h2 i) one_le_two).trans
          (Finset.sum_le_sum fun i _ => ?_)))
      · exact (eLpNorm_norm _).le
      · exact (eLpNorm_norm _).le
  have h0 : ∀ n, Φ (Jn n) = 0 := fun n => h (w n) (Jn n) (hw n) (sobolevJetOf_ae he _ _ _)
  exact tendsto_nhds_unique ((Φ.continuous.tendsto J).comp hlim) (by simp [Function.comp_def, h0])

omit [T2Space M] [BoundarylessManifold I M] in
/-- Integration against a continuous field of functionals is a continuous functional on square
integrable functions. -/
theorem exists_fieldFunctional (he : IsLocalFrameOn I E ∞ e univ) {L : M → V →L[ℝ] ℝ}
    (hL : Continuous L) :
    ∃ Φ : Lp V 2 (frameVolume e) →L[ℝ] ℝ, ∀ f, Φ f = ∫ x, L x (f x) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨T, hT⟩ := SobolevEmbedding.exists_coefficientLp (ν := frameVolume e) hL
  set one : Lp ℝ 2 (frameVolume e) :=
    ContinuousMap.toLp 2 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℝ))
  refine ⟨innerSL ℝ one ∘L T, fun f => ?_⟩
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hT f, ContinuousMap.coeFn_toLp (p := 2) (frameVolume e) (𝕜 := ℝ)
    (ContinuousMap.const M (1 : ℝ))] with x hx h1
  rw [hx, h1]
  simp

/-- **Integration by parts for the scalar product with a smooth field.** -/
theorem IsWeakFrameDeriv.integral_inner_eq_neg {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {he : IsLocalFrameOn I E ∞ e univ} {i : ι}
    {κ κ' : M → W} (h : IsWeakFrameDeriv he i κ κ') (hκ : Integrable κ (frameVolume e))
    {b : M → W} (hb : ContMDiff I 𝓘(ℝ, W) ∞ b) :
    Integrable (fun x => ⟪κ' x, b x⟫) (frameVolume e) ∧
      Integrable (fun x => ⟪κ x, frameDeriv e i b x + frameDivergence he i x • b x⟫)
        (frameVolume e) ∧
      ∫ x, ⟪κ' x, b x⟫ ∂frameVolume e =
        -∫ x, ⟪κ x, frameDeriv e i b x + frameDivergence he i x • b x⟫ ∂frameVolume e := by
  have hκ' : Integrable κ' (frameVolume e) := by
    simpa only [one_smul] using
      (h (fun _ => 1) contMDiff_const (HasCompactSupport.of_compactSpace _)).1
  have hint : ∀ {p q : M → W}, Integrable p (frameVolume e) → Continuous q →
      Integrable (fun x => ⟪p x, q x⟫) (frameVolume e) := fun {p q} hp hq => by
    obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
    exact (hp.norm.mul_const R).mono' (hp.1.inner hq.aestronglyMeasurable) (ae_of_all _ fun x =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR x (mem_univ x)) (norm_nonneg _)))
  have hdb : Continuous (frameDeriv e i b) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hb).continuous
  have hb' : Continuous fun x => frameDeriv e i b x + frameDivergence he i x • b x :=
    hdb.add ((continuous_frameDivergence he i).smul hb.continuous)
  refine ⟨hint hκ' hb.continuous, hint hκ hb', ?_⟩
  have hd : ∀ x, frameDeriv e i (fun _ : M => (1 : ℝ)) x = 0 := by
    intro x
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  obtain ⟨i1, i2, i3⟩ := (h.bilin_left (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) hb
    hκ.locallyIntegrable) (fun _ => 1) contMDiff_const (HasCompactSupport.of_compactSpace _)
  simp only [one_smul, hd, zero_add, mul_one] at i1 i2 i3
  rw [eq_neg_iff_add_eq_zero] at i3 ⊢
  rw [← integral_add (hint hκ' hb.continuous) (hint hκ hb'), ← i3, ← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : ∀ p q : W, (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) p q = ⟪q, p⟫ := fun p q =>
    real_inner_comm q p
  simp only [h1, smul_eq_mul, inner_add_right, real_inner_smul_right]
  ring

end Manifold

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- The operator of the trivial configuration at a point, on jets. -/
def operatorZeroAt (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) :
    V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace :=
  baseAt he u x ∘L ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈) + principalCLM

/-- The commutator of the operator of the trivial configuration and the derivative along the
`j`-th frame field, on jets. -/
def derivCommutator (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (j : Fin 3) (x : M) : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace :=
  principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈) ∘L
      ContinuousLinearMap.pi (fun i => ∑ l, structureFunction he i j l x •
        (ContinuousLinearMap.proj l ∘L ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))) -
    frameDeriv e j (baseAt he u) x ∘L ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)

variable (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The operator of the trivial configuration is the pointwise operator. -/
theorem operatorZeroAt_apply (x : M) (J : V₈ × (Fin 3 → V₈)) :
    operatorZeroAt he u x J = tripleEquiv (linearizationSymbol he u x 0 0 J) := by
  have h := linearizationSymbol_eq_add he u x (0 : C₇) J
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero, _root_.zero_apply, add_zero] at h
  rw [h, operatorZeroAt, _root_.add_apply, ContinuousLinearMap.comp_apply, principalCLM_apply,
    baseAt_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
include hu in
/-- The operator of the trivial configuration has smooth coefficients. -/
theorem contMDiff_operatorZeroAt :
    ContMDiff I 𝓘(ℝ, V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace) ∞ (operatorZeroAt he u) :=
  contMDiff_clm_of_apply fun p =>
    (((ContinuousLinearMap.apply ℝ TripleSpace p.1).contMDiff.comp (contMDiff_baseAt he hu)).add
      (contMDiff_const (c := principalCLM p))).congr fun _ => rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
include hu in
/-- The commutator has smooth coefficients. -/
theorem contMDiff_derivCommutator (j : Fin 3) :
    ContMDiff I 𝓘(ℝ, V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace) ∞ (derivCommutator he u j) := by
  refine contMDiff_clm_of_apply fun p => ?_
  have hd : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] TripleSpace) ∞ (frameDeriv e j (baseAt he u)) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) (contMDiff_baseAt he hu)
  refine (((principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈)).contMDiff.comp
      (contMDiff_pi_space.2 fun i => ContMDiff.sum (t := (Finset.univ : Finset (Fin 3)))
        (f := fun l x => structureFunction he i j l x • p.2 l) fun l _ =>
          (contMDiff_structureFunction he i j l).smul contMDiff_const)).sub
    ((ContinuousLinearMap.apply ℝ TripleSpace p.1).contMDiff.comp hd)).congr fun x => ?_
  simp [derivCommutator]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] in
include hu in
/-- The commutator on a smooth function. -/
theorem operatorZeroAt_frameDeriv (j : Fin 3) {f : M → V₈} (hf : ContMDiff I 𝓘(ℝ, V₈) ∞ f)
    (x : M) :
    operatorZeroAt he u x (frameDeriv e j f x, fun i => frameDeriv e i (frameDeriv e j f) x) =
      frameDeriv e j (fun y => operatorZeroAt he u y (f y, fun i => frameDeriv e i f y)) x +
        derivCommutator he u j x (f x, fun i => frameDeriv e i f x) := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hdf : ∀ i, ContMDiff I 𝓘(ℝ, V₈) ∞ (frameDeriv e i f) := fun i =>
    contMDiff_frameDeriv (hei i) hf
  have hp : ContMDiff I 𝓘(ℝ, Fin 3 → V₈) ∞ fun y i => frameDeriv e i f y :=
    contMDiff_pi_space.2 hdf
  have hsplit : (fun y => operatorZeroAt he u y (f y, fun i => frameDeriv e i f y)) = fun y =>
      baseAt he u y (f y) +
        (principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈)) (fun i => frameDeriv e i f y) := by
    funext y
    simp [operatorZeroAt, principalCLM_apply]
  have hZf : MDifferentiableAt I 𝓘(ℝ, TripleSpace) (fun y => baseAt he u y (f y)) x :=
    (contMDiff_bilin (ContinuousLinearMap.id ℝ (V₈ →L[ℝ] TripleSpace)) (contMDiff_baseAt he hu)
      hf).mdifferentiableAt (by simp)
  have hPf : MDifferentiableAt I 𝓘(ℝ, TripleSpace)
      (fun y => (principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈))
        (fun i => frameDeriv e i f y)) x :=
    ((principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈)).contMDiff.comp
      hp).mdifferentiableAt (by simp)
  have hbil : frameDeriv e j (fun y => baseAt he u y (f y)) x =
      frameDeriv e j (baseAt he u) x (f x) + baseAt he u x (frameDeriv e j f x) :=
    frameDeriv_fun_bilin e j (ContinuousLinearMap.id ℝ (V₈ →L[ℝ] TripleSpace))
      ((contMDiff_baseAt he hu).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [hsplit, frameDeriv_fun_add e j hZf hPf, hbil,
    frameDeriv_clm_apply e j (principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈))
      (hp.mdifferentiableAt (by simp))]
  have hpi : frameDeriv e j (fun y i => frameDeriv e i f y) x =
      fun i => frameDeriv e j (frameDeriv e i f) x := funext fun i =>
    (frameDeriv_clm_apply e j (ContinuousLinearMap.proj i : (Fin 3 → V₈) →L[ℝ] V₈)
      (hp.mdifferentiableAt (by simp))).symm
  have hcomm : (fun i => frameDeriv e i (frameDeriv e j f) x) =
      (fun i => frameDeriv e j (frameDeriv e i f) x) +
        fun i => ∑ l, structureFunction he i j l x • frameDeriv e l f x := funext fun i => by
    rw [Pi.add_apply, ← frameDeriv_frameDeriv_sub he i j hf x]
    abel
  rw [hpi, hcomm]
  simp only [operatorZeroAt, derivCommutator, _root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply]
  have h0 : ∀ (a : V₈) (q : Fin 3 → V₈), principalCLM ((a, q) : V₈ × (Fin 3 → V₈)) =
      principalCLM ((0, q) : V₈ × (Fin 3 → V₈)) := fun a q => by simp [principalCLM_apply]
  have hadd : ∀ q q' : Fin 3 → V₈, principalCLM ((0, q + q') : V₈ × (Fin 3 → V₈)) =
      principalCLM ((0, q) : V₈ × (Fin 3 → V₈)) + principalCLM ((0, q') : V₈ × (Fin 3 → V₈)) :=
    fun q q' => by rw [← map_add, Prod.mk_add_mk, add_zero]
  rw [h0 (frameDeriv e j f x), hadd]
  have hpi' : (ContinuousLinearMap.pi fun i => ∑ l, structureFunction he i j l x •
      (ContinuousLinearMap.proj l ∘L ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈)))
        (f x, fun i => frameDeriv e i f x) =
      fun i => ∑ l, structureFunction he i j l x • frameDeriv e l f x := funext fun i => by simp
  rw [hpi']
  abel

include hu in
/-- The operator of the trivial configuration is symmetric on smooth functions. -/
theorem integral_inner_operatorZeroAt (hE : finrank ℝ E = 3) {f b : M → V₈}
    (hf : ContMDiff I 𝓘(ℝ, V₈) ∞ f) (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) :
    ∫ x, ⟪operatorZeroAt he u x (f x, fun i => frameDeriv e i f x), tripleEquiv (b x)⟫
        ∂frameVolume e =
      ∫ x, ⟪tripleEquiv (f x), operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫
        ∂frameVolume e := by
  obtain ⟨K, hK⟩ := exists_jet_of_contMDiff he hf
  obtain ⟨L, hL⟩ := exists_jet_of_contMDiff he hb
  have hsym := inner_linearizationL hE he hu 0 K L
  rw [L2.inner_def, L2.inner_def] at hsym
  refine Eq.trans (integral_congr_ae ?_) (hsym.trans (integral_congr_ae ?_))
  · filter_upwards [coeFn_linearizationL hE he hu 0 K, coeFn_tripleIncl he L,
      Lp.coeFn_zero C₇ 4 (frameVolume e), hK, hL] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, operatorZeroAt_apply]
    rfl
  · filter_upwards [coeFn_linearizationL hE he hu 0 L, coeFn_tripleIncl he K,
      Lp.coeFn_zero C₇ 4 (frameVolume e), hK, hL] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, operatorZeroAt_apply]
    rfl

include hu in
/-- The derivative along the frame of a smooth function against the operator of the trivial
configuration. -/
theorem integral_inner_frameDeriv_operatorZeroAt (hE : finrank ℝ E = 3) (j : Fin 3) {f b : M → V₈}
    (hf : ContMDiff I 𝓘(ℝ, V₈) ∞ f) (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) :
    ∫ x, ⟪tripleEquiv (frameDeriv e j f x),
        operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫ ∂frameVolume e =
      -∫ x, ⟪operatorZeroAt he u x (f x, fun i => frameDeriv e i f x),
          frameDeriv e j (fun y => tripleEquiv (b y)) x +
            frameDivergence he j x • tripleEquiv (b x)⟫ ∂frameVolume e +
        ∫ x, ⟪derivCommutator he u j x (f x, fun i => frameDeriv e i f x), tripleEquiv (b x)⟫
          ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hp := hf.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_frameDeriv (hei i) hf)
  have htb : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ fun x => tripleEquiv (b x) :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp hb
  have hS : ContMDiff I 𝓘(ℝ, TripleSpace) ∞
      fun x => operatorZeroAt he u x (f x, fun i => frameDeriv e i f x) :=
    contMDiff_bilin (ContinuousLinearMap.id ℝ (V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace))
      (contMDiff_operatorZeroAt he hu) hp
  have hSi : Integrable (fun x => operatorZeroAt he u x (f x, fun i => frameDeriv e i f x))
      (frameVolume e) :=
    hS.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨i1, -, i3⟩ := (isWeakFrameDeriv_frameDeriv he j (hS.of_le (by simp))).integral_inner_eq_neg
    hSi htb
  have hC : Integrable (fun x => ⟪derivCommutator he u j x (f x, fun i => frameDeriv e i f x),
      tripleEquiv (b x)⟫) (frameVolume e) :=
    (((contMDiff_derivCommutator he hu j).continuous.clm_apply hp.continuous).inner
      htb.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_inner_operatorZeroAt he hu hE (contMDiff_frameDeriv (hei j) hf) hb, ← i3,
    ← integral_add i1 hC]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (congrArg (fun p => ⟪p, tripleEquiv (b x)⟫) (operatorZeroAt_frameDeriv he hu j hf x)).trans
      (inner_add_left _ _ _))

include hu in
/-- The derivative of a jet of class `L²_1` against the operator of the trivial configuration. -/
theorem integral_inner_jetDeriv (hE : finrank ℝ E = 3) (j : Fin 3)
    (J : ↥(frameSobolevJets V₈ he)) {κ κ' : M → TripleSpace}
    (hκ : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (J.1 x) = κ x)
    (hκi : Integrable κ (frameVolume e)) (hκ' : IsWeakFrameDeriv he j κ κ') {b : M → V₈}
    (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) :
    ∫ x, ⟪tripleEquiv ((J.1 x).2 j), operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫
        ∂frameVolume e =
      ∫ x, (⟪κ' x, tripleEquiv (b x)⟫ + ⟪derivCommutator he u j x (J.1 x), tripleEquiv (b x)⟫)
        ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set Tb : M → TripleSpace := fun x => operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)
  set b' : M → TripleSpace := fun x =>
    frameDeriv e j (fun y => tripleEquiv (b y)) x + frameDivergence he j x • tripleEquiv (b x)
  have htb : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ fun x => tripleEquiv (b x) :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp hb
  have hTb : Continuous Tb := (contMDiff_operatorZeroAt he hu).continuous.clm_apply
    (hb.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_frameDeriv (hei i) hb)).continuous
  have hb' : Continuous b' := (contMDiff_frameDeriv (hei j) htb).continuous.add
      ((continuous_frameDivergence he j).smul htb.continuous)
  set A₁ : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace := (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
    ContinuousLinearMap.proj j ∘L ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈) with hA₁
  obtain ⟨Φ₁, hΦ₁⟩ := exists_fieldFunctional he (L := fun x => innerSL ℝ (Tb x) ∘L A₁)
    (((innerSL ℝ).continuous.comp hTb).clm_comp continuous_const)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_fieldFunctional he
    (L := fun x => innerSL ℝ (b' x) ∘L operatorZeroAt he u x)
    (((innerSL ℝ).continuous.comp hb').clm_comp (contMDiff_operatorZeroAt he hu).continuous)
  obtain ⟨Φ₃, hΦ₃⟩ := exists_fieldFunctional he
    (L := fun x => innerSL ℝ (tripleEquiv (b x)) ∘L derivCommutator he u j x)
    (((innerSL ℝ).continuous.comp htb.continuous).clm_comp
      (contMDiff_derivCommutator he hu j).continuous)
  have hval : ∀ (f : Lp (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)), (Φ₁ + Φ₂ - Φ₃) f =
      ∫ x, ⟪tripleEquiv ((f x).2 j), Tb x⟫ ∂frameVolume e +
        ∫ x, ⟪operatorZeroAt he u x (f x), b' x⟫ ∂frameVolume e -
        ∫ x, ⟪derivCommutator he u j x (f x), tripleEquiv (b x)⟫ ∂frameVolume e := fun f => by
    rw [_root_.sub_apply, _root_.add_apply, hΦ₁, hΦ₂, hΦ₃]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      refine integral_congr_ae (ae_of_all _ fun x => ?_) <;>
      simp only [hA₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply] <;>
      exact real_inner_comm _ _
  have hΦ : (Φ₁ + Φ₂ - Φ₃) ∘L (frameSobolevJets V₈ he).subtypeL = 0 := by
    refine clm_eq_zero_of_forall_contMDiff he _ fun f K hf hK => ?_
    have g1 : ∫ x, ⟪tripleEquiv ((K.1 x).2 j), Tb x⟫ ∂frameVolume e =
        ∫ x, ⟪tripleEquiv (frameDeriv e j f x), Tb x⟫ ∂frameVolume e :=
      integral_congr_ae (hK.mono fun x hx => by simp only [hx])
    have g2 : ∫ x, ⟪operatorZeroAt he u x (K.1 x), b' x⟫ ∂frameVolume e =
        ∫ x, ⟪operatorZeroAt he u x (f x, fun i => frameDeriv e i f x), b' x⟫ ∂frameVolume e :=
      integral_congr_ae (hK.mono fun x hx => by simp only [hx])
    have g3 : ∫ x, ⟪derivCommutator he u j x (K.1 x), tripleEquiv (b x)⟫ ∂frameVolume e =
        ∫ x, ⟪derivCommutator he u j x (f x, fun i => frameDeriv e i f x), tripleEquiv (b x)⟫
          ∂frameVolume e :=
      integral_congr_ae (hK.mono fun x hx => by simp only [hx])
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hval, g1, g2, g3,
      integral_inner_frameDeriv_operatorZeroAt he hu hE j hf hb]
    ring
  have hJ : (Φ₁ + Φ₂ - Φ₃) J.1 = 0 := congrArg (fun Φ : _ →L[ℝ] ℝ => Φ J) hΦ
  obtain ⟨i1, -, i3⟩ := hκ'.integral_inner_eq_neg hκi htb
  have hCb : Integrable (fun x => ⟪derivCommutator he u j x (J.1 x), tripleEquiv (b x)⟫)
      (frameVolume e) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1
      (memLp_clm_field (contMDiff_derivCommutator he hu j).continuous (Lp.memLp J.1))
      (htb.continuous.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)))
  rw [hval, integral_congr_ae (f := fun x => ⟪operatorZeroAt he u x (J.1 x), b' x⟫)
    (g := fun x => ⟪κ x, b' x⟫) (hκ.mono fun x hx => by simp only [hx])] at hJ
  rw [integral_add i1 hCb, i3]
  linarith

/-- The operator `T₀ + B (c, ·)` from `L²_1` to `L²`. -/
def perturbedOperatorL (hE : finrank ℝ E = 3) (B : C(M, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace))
    (c : Lp C₇ 4 (frameVolume e)) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  linearizationL hE he hu 0 + jetFieldMul hE he B c

/-- The perturbed operator is the pointwise one. -/
theorem coeFn_perturbedOperatorL (hE : finrank ℝ E = 3)
    (B : C(M, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace)) (c : Lp C₇ 4 (frameVolume e))
    (J : ↥(frameSobolevJets V₈ he)) :
    perturbedOperatorL he hu hE B c J =ᵐ[frameVolume e]
      fun x => operatorZeroAt he u x (J.1 x) + B x (c x) (J.1 x).1 := by
  filter_upwards [Lp.coeFn_add (linearizationL hE he hu 0 J) (jetFieldMul hE he B c J),
    coeFn_linearizationL hE he hu 0 J, coeFn_jetFieldMul hE he B c J,
    Lp.coeFn_zero C₇ 4 (frameVolume e)] with x h1 h2 h3 h4
  rw [show perturbedOperatorL he hu hE B c J =
      linearizationL hE he hu 0 J + jetFieldMul hE he B c J from rfl, h1,
    Pi.add_apply, h2, h3, h4, operatorZeroAt_apply]
  rfl

/-- The perturbed operator of a symmetric field is self-adjoint with compact resolvent. -/
theorem compactResolvent_perturbedOperatorL (hE : finrank ℝ E = 3)
    (B : C(M, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace))
    (hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫)
    (c : Lp C₇ 4 (frameVolume e)) :
    SpectralFlow.CompactResolvent (tripleIncl he) (perturbedOperatorL he hu hE B c) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  refine SpectralFlow.CompactResolvent.add
    (SpectralFlow.CompactResolvent.of_maximal (isCompactOperator_tripleIncl he)
      (injective_tripleIncl he) (inner_linearizationL hE he hu 0)
      (exists_tripleIncl_eq_of_weakSolution hE he hu))
    (isCompactOperator_jetFieldMul hE he B c) fun a b => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_jetFieldMul hE he B c a, coeFn_jetFieldMul hE he B c b,
    coeFn_tripleIncl he a, coeFn_tripleIncl he b] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact hsym x _ _ _

include hu in
/-- **Weak solutions are of class `L²_1`.**  For a smooth symmetric field `B` and `c` of class
`L⁴` a square integrable weak solution of `T₀ v + B (c, v) = g` is a solution of class `L²_1`. -/
theorem exists_jet_of_weakSolution (hE : finrank ℝ E = 3)
    {B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B)
    (hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫) {c : M → C₇}
    (hc : MemLp c 4 (frameVolume e)) {v : M → V₈} (hv : MemLp v 2 (frameVolume e))
    {g : M → TripleSpace} (hg : MemLp g 2 (frameVolume e))
    (hweak : ∀ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b →
      ∫ x, ⟪tripleEquiv (v x),
        operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) + B x (c x) (b x)⟫
        ∂frameVolume e = ∫ x, ⟪g x, tripleEquiv (b x)⟫ ∂frameVolume e) :
    ∃ a : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (a.1 x).1 = v x) ∧
      ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (a.1 x) + B x (c x) (a.1 x).1 = g x := by
  set Bc : C(M, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) := ⟨B, hB.continuous⟩
  have htv := (tripleEquiv : V₈ →L[ℝ] TripleSpace).comp_memLp' hv
  set T := perturbedOperatorL he hu hE Bc (hc.toLp c)
  have hT : ∀ J, ∀ᵐ x ∂frameVolume e, T J x =
      operatorZeroAt he u x (J.1 x) + B x (c x) (J.1 x).1 := fun J => by
    filter_upwards [coeFn_perturbedOperatorL he hu hE Bc (hc.toLp c) J, hc.coeFn_toLp]
      with x h1 h2
    rw [h1, h2]
    rfl
  have hΦ : innerSL ℝ (htv.toLp _) ∘L T - innerSL ℝ (hg.toLp g) ∘L tripleIncl he = 0 := by
    refine clm_eq_zero_of_forall_contMDiff he _ fun f K hf hK' => ?_
    rw [_root_.sub_apply, sub_eq_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, L2.inner_def,
      L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) ((hweak f hf).trans (integral_congr_ae ?_))
    · filter_upwards [hT K, htv.coeFn_toLp, hK'] with x h1 h2 h3
      rw [h1, h2, h3]
      rfl
    · filter_upwards [coeFn_tripleIncl he K, hg.coeFn_toLp, hK'] with x h1 h2 h3
      rw [h1, h2, h3]
  obtain ⟨a, ha, ha'⟩ :=
    (compactResolvent_perturbedOperatorL he hu hE Bc hsym (hc.toLp c)).exists_eq_of_forall_inner
      (v := htv.toLp _) (g := hg.toLp g) fun b => by
    have h := congrArg (fun Φ : _ →L[ℝ] ℝ => Φ b) hΦ
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      _root_.zero_apply, sub_eq_zero] at h
    exact h
  refine ⟨a, ?_, ?_⟩
  · filter_upwards [coeFn_tripleIncl he a, htv.coeFn_toLp] with x h1 h2
    rw [ha] at h1
    exact tripleEquiv.injective (h1.symm.trans h2)
  · filter_upwards [hT a, hg.coeFn_toLp] with x h1 h2
    rw [← h1, ha', h2]

include hu in
/-- **Differentiated solutions.**  If the weak derivative of `T₀ J` and the commutator combine to
`R - B (c, J')` with `J'` the derivative of `J` along a frame field, then `J'` is of class `L²_1`
and solves `T₀ J' + B (c, J') = R`. -/
theorem exists_jet_frameDeriv (hE : finrank ℝ E = 3) (j : Fin 3)
    {B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B)
    (hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫) {c : M → C₇}
    (hc : MemLp c 4 (frameVolume e)) (J : ↥(frameSobolevJets V₈ he)) {κ κ' R : M → TripleSpace}
    (hκ : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (J.1 x) = κ x)
    (hκi : Integrable κ (frameVolume e)) (hκ' : IsWeakFrameDeriv he j κ κ')
    (hR : MemLp R 2 (frameVolume e))
    (heq : ∀ᵐ x ∂frameVolume e, κ' x + derivCommutator he u j x (J.1 x) =
      R x - B x (c x) ((J.1 x).2 j)) :
    ∃ a : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (a.1 x).1 = (J.1 x).2 j) ∧
      ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (a.1 x) + B x (c x) (a.1 x).1 = R x := by
  have := isFiniteMeasure_frameVolume he
  have hv : MemLp (fun x => (J.1 x).2 j) 2 (frameVolume e) :=
    ((ContinuousLinearMap.proj j : (Fin 3 → V₈) →L[ℝ] V₈).comp
      (ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' (Lp.memLp J.1)
  refine exists_jet_of_weakSolution he hu hE hB hsym hc hv hR fun b hb => ?_
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hc2 : MemLp c 2 (frameVolume e) := hc.mono_exponent (by norm_num)
  have hA : Continuous fun x => (B x).flip (b x) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ C₇ V₈ TripleSpace).continuous.comp hB.continuous).clm_apply
      hb.continuous
  have hBcb : MemLp (fun x => B x (c x) (b x)) 2 (frameVolume e) := memLp_clm_field hA hc2
  have htv : MemLp (fun x => tripleEquiv ((J.1 x).2 j)) 2 (frameVolume e) :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace).comp_memLp' hv
  have htb : MemLp (fun x => tripleEquiv (b x)) 2 (frameVolume e) :=
    (tripleEquiv.continuous.comp hb.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT0 : MemLp (fun x => operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)) 2
      (frameVolume e) :=
    ((contMDiff_operatorZeroAt he hu).continuous.clm_apply
      (hb.prodMk_space (contMDiff_pi_space.2 fun i =>
        contMDiff_frameDeriv (hei i) hb)).continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi : ∀ {p q : M → TripleSpace}, MemLp p 2 (frameVolume e) → MemLp q 2 (frameVolume e) →
      Integrable (fun x => ⟪p x, q x⟫) (frameVolume e) := fun hp hq =>
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hp hq)
  have hkey := integral_inner_jetDeriv he hu hE j J hκ hκi hκ' hb
  have hrhs : ∫ x, (⟪κ' x, tripleEquiv (b x)⟫ +
        ⟪derivCommutator he u j x (J.1 x), tripleEquiv (b x)⟫) ∂frameVolume e =
      ∫ x, (⟪R x, tripleEquiv (b x)⟫ - ⟪tripleEquiv ((J.1 x).2 j), B x (c x) (b x)⟫)
        ∂frameVolume e :=
    integral_congr_ae (heq.mono fun x hx => by
      simp only [← hsym, ← inner_add_left, hx, inner_sub_left])
  rw [hrhs, integral_sub (hi hR htb) (hi htv hBcb)] at hkey
  simp only [inner_add_right]
  rw [integral_add (hi htv hT0) (hi htv hBcb), hkey]
  ring

end SeibergWitten
