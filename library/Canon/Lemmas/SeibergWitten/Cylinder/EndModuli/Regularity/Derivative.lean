/-
Derivatives of local solutions against the operator of the trivial configuration.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Canon.Lemmas.SeibergWitten.Cylinder.PrincipalEstimate
import Canon.Lemmas.SeibergWitten.Generic.Differentiate

/-!
# Differentiated equations on a manifold which need not be compact

Let `T₀` be the linearised operator of the trivial configuration on a framed three-manifold.  If
a triple locally of class `L²_1` has image `κ` under `T₀` with a weak derivative `κ'` along a
frame field, then its derivative along that field is tested by compactly supported smooth triples
as a weak solution with right hand side `κ'` plus the commutator.

## Main results

* `SeibergWitten.Cylinder.integral_inner_operatorZeroAt_of_hasCompactSupport`: the symmetry on
  smooth triples, one of compact support.
* `SeibergWitten.Cylinder.integral_inner_locDeriv`: the differentiated equation.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ W]
  [T2Space M] in
/-- A locally integrable field pairs integrably with a continuous field of compact support. -/
theorem integrable_inner_of_hasCompactSupport {μ : Measure M} {p q : M → W}
    (hp : LocallyIntegrable p μ) (hq : Continuous q) (hqc : HasCompactSupport q) :
    Integrable (fun x => ⟪p x, q x⟫) μ := by
  have hpK := hp.integrableOn_isCompact hqc.isCompact
  obtain ⟨R, hR⟩ := hqc.exists_bound_of_continuous hq
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
    ((hpK.norm.mul_const R).mono' (hpK.1.inner
      (hq.stronglyMeasurable_of_hasCompactSupport hqc).aestronglyMeasurable)
      (ae_of_all _ fun x =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR x) (norm_nonneg _))))
  by_contra hx'
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hx'])

/-- **Integration by parts against a smooth field of compact support**, on a manifold which need
not be compact. -/
theorem IsWeakFrameDeriv.integral_inner_eq_neg_of_hasCompactSupport
    {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {κ κ' : M → W}
    (h : IsWeakFrameDeriv he i κ κ') (hκ : LocallyIntegrable κ (frameVolume e)) {b : M → W}
    (hb : ContMDiff I 𝓘(ℝ, W) ∞ b) (hbc : HasCompactSupport b) :
    Integrable (fun x => ⟪κ' x, b x⟫) (frameVolume e) ∧
      ∫ x, ⟪κ' x, b x⟫ ∂frameVolume e =
        -∫ x, ⟪κ x, frameDeriv e i b x + frameDivergence he i x • b x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hdb : Continuous (frameDeriv e i b) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hb).continuous
  have hb' : Continuous fun x => frameDeriv e i b x + frameDivergence he i x • b x :=
    hdb.add ((continuous_frameDivergence he i).smul hb.continuous)
  have hb'c : HasCompactSupport fun x => frameDeriv e i b x + frameDivergence he i x • b x :=
    HasCompactSupport.intro hbc.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  have j1 := integrable_inner_of_hasCompactSupport h.locallyIntegrable hb.continuous hbc
  have j2 := integrable_inner_of_hasCompactSupport hκ hb' hb'c
  refine ⟨j1, ?_⟩
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_testCutoff e hbc.isCompact
  obtain ⟨i1, i2, i3⟩ := h.bilin_left (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) hb hκ θ hθ hθc
  rw [eq_neg_iff_add_eq_zero] at i3 ⊢
  rw [← integral_add j1 j2, ← i3, ← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hsw : ∀ p q : W, (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) p q = ⟪q, p⟫ := fun p q =>
    real_inner_comm q p
  simp only [hsw, smul_eq_mul, inner_add_right, real_inner_smul_right]
  by_cases hx : x ∈ tsupport b
  · rw [(h1 x hx).1, (h1 x hx).2 i]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]

end Manifold

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- Integrals against a continuous field of functionals of compact support are continuous in
square mean. -/
theorem tendsto_integral_functional {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {L : X → P →L[ℝ] ℝ}
    (hL : Continuous L) (hLc : HasCompactSupport L) {p : ℕ → X → P} {q : X → P}
    (hp : ∀ n, MemLp (p n) 2 ν) (hq : MemLp q 2 ν)
    (h : Tendsto (fun n => eLpNorm (p n - q) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, L x (p n x) ∂ν) atTop (𝓝 (∫ x, L x (q x) ∂ν)) := by
  set B : (P →L[ℝ] ℝ) →L[ℝ] P →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (P →L[ℝ] ℝ)
  have hL2 : MemLp L 2 ν := hL.memLp_of_hasCompactSupport hLc
  have hb : ∀ f : X → P, MemLp f 2 ν → Integrable (fun x => L x (f x)) ν := fun f hf =>
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hL2 hf)
  refine tendsto_integral_of_L1 _ (hb q hq).1 (Eventually.of_forall fun n => hb _ (hp n)) ?_
  have h0 : Tendsto (fun n => (1 : ℝ≥0∞) * eLpNorm L 2 ν * eLpNorm (p n - q) 2 ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hL2.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun n => ?_
  refine le_of_eq_of_le ?_ (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
    hL2.1 ((hp n).sub hq).1 (fun l v => l v) 1 (ae_of_all _ fun x => by
      simpa [← map_sub] using (L x).le_opNNNorm (p n x - q x)))
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_congr fun x => by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

include hu in
/-- The operator of the trivial configuration is symmetric on smooth triples, one of them with
compact support. -/
theorem integral_inner_operatorZeroAt_of_hasCompactSupport {f b : M → V₈}
    (hf : ContMDiff I 𝓘(ℝ, V₈) ∞ f) (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) (hbc : HasCompactSupport b) :
    ∫ x, ⟪operatorZeroAt he u x (f x, fun i => frameDeriv e i f x), tripleEquiv (b x)⟫
        ∂frameVolume e =
      ∫ x, ⟪tripleEquiv (f x), operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫
        ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hdf := fun i => contMDiff_frameDeriv (hei i) hf
  have hdb := fun i => contMDiff_frameDeriv (hei i) hb
  set B : Fin 3 → V₈ →L[ℝ] V₈ →L[ℝ] ℝ := fun i =>
    (innerSL ℝ).bilinearComp (doubleFunction ∘L frameClifford i ∘L doubleFunction ∘L
      (tripleEquiv : V₈ →L[ℝ] TripleSpace)) (tripleEquiv : V₈ →L[ℝ] TripleSpace) with hB
  set h : Fin 3 → M → ℝ := fun i x => B i (f x) (b x)
  have hh : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (h i) := fun i => contMDiff_bilin (B i) hf hb
  have hhc : ∀ i, HasCompactSupport (h i) := fun i => HasCompactSupport.intro hbc.isCompact
    fun x hx => by simp [h, image_eq_zero_of_notMem_tsupport hx]
  have hTf : Continuous fun x => operatorZeroAt he u x (f x, fun i => frameDeriv e i f x) :=
    (contMDiff_operatorZeroAt he hu).continuous.clm_apply
      (hf.prodMk_space (contMDiff_pi_space.2 hdf)).continuous
  have hTb : Continuous fun x => operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) :=
    (contMDiff_operatorZeroAt he hu).continuous.clm_apply
      (hb.prodMk_space (contMDiff_pi_space.2 hdb)).continuous
  have i1 : Integrable (fun x => ⟪operatorZeroAt he u x (f x, fun i => frameDeriv e i f x),
      tripleEquiv (b x)⟫) (frameVolume e) :=
    (hTf.inner (tripleEquiv.continuous.comp hb.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hbc.isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have i2 : Integrable (fun x => ⟪tripleEquiv (f x),
      operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫) (frameVolume e) :=
    ((tripleEquiv.continuous.comp hf.continuous).inner hTb).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hbc.isCompact fun x hx => by
        have hb0 : ((b x, fun i => frameDeriv e i b x) : V₈ × (Fin 3 → V₈)) = 0 :=
          Prod.ext (image_eq_zero_of_notMem_tsupport (f := b) hx)
            (funext fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx)
        simp [hb0])
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  have hd : ∀ i, Integrable (fun x => frameDeriv e i (h i) x + frameDivergence he i x • h i x)
      (frameVolume e) := fun i =>
    ((contMDiff_frameDeriv (hei i) (hh i)).continuous.add ((continuous_frameDivergence he i).smul
      (hh i).continuous)).integrable_of_hasCompactSupport
        ((hasCompactSupport_frameDeriv e i (hhc i)).add (hhc i).smul_left)
  rw [show (0 : ℝ) = ∫ x, ∑ i, (frameDeriv e i (h i) x + frameDivergence he i x • h i x)
      ∂frameVolume e by
    rw [integral_finsetSum _ fun i _ => hd i]
    exact (Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul he i
      ((hh i).of_le (by simp)) (hhc i)).symm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [operatorZeroAt_apply]
  refine (linearizationSymbol_green he hu.2 (contMDiff_direction he u hu.1 hu.2) x 0 0
    (f x, fun i => frameDeriv e i f x) (b x, fun i => frameDeriv e i b x)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdh : frameDeriv e i (h i) x =
      B i (frameDeriv e i f x) (b x) + B i (f x) (frameDeriv e i b x) :=
    frameDeriv_fun_bilin e i (B i) (hf.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp))
  rw [hdh]
  simp only [h, smul_eq_mul, hB, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ← linearizationSymbol_principal he u x 0 0]

include hu in
/-- The derivative along the frame of a smooth triple against the operator of the trivial
configuration applied to a triple of compact support. -/
theorem integral_inner_frameDeriv_of_hasCompactSupport (j : Fin 3) {f b : M → V₈}
    (hf : ContMDiff I 𝓘(ℝ, V₈) ∞ f) (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) (hbc : HasCompactSupport b) :
    ∫ x, ⟪tripleEquiv (frameDeriv e j f x),
        operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫ ∂frameVolume e =
      -∫ x, ⟪operatorZeroAt he u x (f x, fun i => frameDeriv e i f x),
          frameDeriv e j (fun y => tripleEquiv (b y)) x +
            frameDivergence he j x • tripleEquiv (b x)⟫ ∂frameVolume e +
        ∫ x, ⟪derivCommutator he u j x (f x, fun i => frameDeriv e i f x), tripleEquiv (b x)⟫
          ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hp := hf.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_frameDeriv (hei i) hf)
  have htb : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ fun x => tripleEquiv (b x) :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp hb
  have htbc : HasCompactSupport fun x => tripleEquiv (b x) :=
    hbc.comp_left (g := fun v : V₈ => tripleEquiv v) (map_zero _)
  have hS : ContMDiff I 𝓘(ℝ, TripleSpace) ∞
      fun x => operatorZeroAt he u x (f x, fun i => frameDeriv e i f x) :=
    contMDiff_bilin (ContinuousLinearMap.id ℝ (V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace))
      (contMDiff_operatorZeroAt he hu) hp
  obtain ⟨i1, i3⟩ := (isWeakFrameDeriv_frameDeriv he j
    (hS.of_le (by simp))).integral_inner_eq_neg_of_hasCompactSupport
      hS.continuous.locallyIntegrable htb htbc
  have hC : Integrable (fun x => ⟪derivCommutator he u j x (f x, fun i => frameDeriv e i f x),
      tripleEquiv (b x)⟫) (frameVolume e) :=
    (((contMDiff_derivCommutator he hu j).continuous.clm_apply hp.continuous).inner
      htb.continuous).integrable_of_hasCompactSupport (HasCompactSupport.intro hbc.isCompact
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  rw [← integral_inner_operatorZeroAt_of_hasCompactSupport he hu
    (contMDiff_frameDeriv (hei j) hf) hb hbc, ← i3, ← integral_add i1 hC]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (congrArg (fun p => ⟪p, tripleEquiv (b x)⟫) (operatorZeroAt_frameDeriv he hu j hf x)).trans
      (inner_add_left _ _ _))

include hu in
/-- **The differentiated equation.**  If `(a, a')` is locally a jet of class `L²_1` and `T₀` of it
is `κ` with weak derivative `κ'` along the `j`-th field, the derivative `a' j` is tested by
smooth triples of compact support as a weak solution with right hand side `κ'` plus the
commutator. -/
theorem integral_inner_locDeriv (j : Fin 3) {a : M → V₈} {a' : Fin 3 → M → V₈}
    (ha : MemLocFrameL2Sobolev he 1 a) (haa' : ∀ i, IsWeakFrameDeriv he i a (a' i))
    {κ κ' : M → TripleSpace}
    (hκ : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (a x, fun i => a' i x) = κ x)
    (hκi : LocallyIntegrable κ (frameVolume e)) (hκ' : IsWeakFrameDeriv he j κ κ') {b : M → V₈}
    (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) (hbc : HasCompactSupport b) :
    Integrable (fun x => ⟪κ' x, tripleEquiv (b x)⟫) (frameVolume e) ∧
    ∫ x, ⟪tripleEquiv (a' j x), operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫
        ∂frameVolume e =
      ∫ x, ⟪κ' x, tripleEquiv (b x)⟫ ∂frameVolume e +
        ∫ x, ⟪derivCommutator he u j x (a x, fun i => a' i x), tripleEquiv (b x)⟫
          ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have htb : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ fun x => tripleEquiv (b x) :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace).contMDiff.comp hb
  have htbc : HasCompactSupport fun x => tripleEquiv (b x) :=
    hbc.comp_left (g := fun v : V₈ => tripleEquiv v) (map_zero _)
  set Tb : M → TripleSpace := fun x => operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)
  set b' : M → TripleSpace := fun x =>
    frameDeriv e j (fun y => tripleEquiv (b y)) x + frameDivergence he j x • tripleEquiv (b x)
  have hb0 : ∀ x ∉ tsupport b, b x = 0 ∧ (∀ i, frameDeriv e i b x = 0) ∧ Tb x = 0 ∧ b' x = 0 := by
    intro x hx
    have h0 : b x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hd0 : ∀ i, frameDeriv e i b x = 0 := fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx
    refine ⟨h0, hd0, ?_, ?_⟩
    · have : ((b x, fun i => frameDeriv e i b x) : V₈ × (Fin 3 → V₈)) = 0 :=
        Prod.ext h0 (funext hd0)
      simp [Tb, this]
    · simp only [b', h0, map_zero, smul_zero, add_zero]
      exact frameDeriv_eq_zero_of_notMem_tsupport e j fun hx' =>
        hx (closure_mono (Function.support_comp_subset (map_zero tripleEquiv) b) hx')
  have hTb : Continuous Tb := (contMDiff_operatorZeroAt he hu).continuous.clm_apply
    (hb.prodMk_space (contMDiff_pi_space.2 fun i => contMDiff_frameDeriv (hei i) hb)).continuous
  have hb' : Continuous b' := (contMDiff_frameDeriv (hei j) htb).continuous.add
    ((continuous_frameDivergence he j).smul htb.continuous)
  set A₁ : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace := (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
    ContinuousLinearMap.proj j ∘L ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈) with hA₁
  set L : M → V₈ × (Fin 3 → V₈) →L[ℝ] ℝ := fun x =>
    innerSL ℝ (Tb x) ∘L A₁ + innerSL ℝ (b' x) ∘L operatorZeroAt he u x -
      innerSL ℝ (tripleEquiv (b x)) ∘L derivCommutator he u j x with hLdef
  have hL : Continuous L :=
    ((((innerSL ℝ).continuous.comp hTb).clm_comp continuous_const).add
      (((innerSL ℝ).continuous.comp hb').clm_comp
        (contMDiff_operatorZeroAt he hu).continuous)).sub
      (((innerSL ℝ).continuous.comp htb.continuous).clm_comp
        (contMDiff_derivCommutator he hu j).continuous)
  have hLc : HasCompactSupport L := HasCompactSupport.intro hbc.isCompact fun x hx => by
    simp [hLdef, (hb0 x hx).1, (hb0 x hx).2.2.1, (hb0 x hx).2.2.2]
  have hLp : ∀ x p, L x p = ⟪tripleEquiv (p.2 j), Tb x⟫ + ⟪operatorZeroAt he u x p, b' x⟫ -
      ⟪derivCommutator he u j x p, tripleEquiv (b x)⟫ := fun x p => by
    show ⟪Tb x, tripleEquiv (p.2 j)⟫ + ⟪b' x, operatorZeroAt he u x p⟫ -
      ⟪tripleEquiv (b x), derivCommutator he u j x p⟫ = _
    rw [real_inner_comm (tripleEquiv (p.2 j)), real_inner_comm (operatorZeroAt he u x p),
      real_inner_comm (derivCommutator he u j x p)]
  -- approximation of the cut-off jet
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_testCutoff e hbc.isCompact
  have hdθ : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    (contMDiff_frameDeriv (hei i) hθ).continuous
  have hgw := fun i => (haa' i).smul_left hθ (hdθ i) ha.locallyIntegrable
  have hf := ha θ hθ hθc
  have hgm := fun i => (hf.of_isWeakFrameDeriv (hgw i)).memLp
  obtain ⟨w, hw, hwc, hw2, hdw⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto_of_compact he
    hθc.isCompact hf.memLp hgm hgw (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    fun i x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  set q : M → V₈ × (Fin 3 → V₈) := fun x =>
    (θ x • a x, fun i => θ x • a' i x + frameDeriv e i θ x • a x)
  have hqm : MemLp q 2 (frameVolume e) := memLp_prod_iff.mpr ⟨hf.memLp, memLp_pi_iff.mpr hgm⟩
  have hpm : ∀ n, MemLp (fun x => ((w n x, fun i => frameDeriv e i (w n) x) : V₈ × (Fin 3 → V₈))) 2
      (frameVolume e) := fun n => memLp_prod_iff.mpr
    ⟨(hw n).continuous.memLp_of_hasCompactSupport (hwc n), memLp_pi_iff.mpr fun i =>
      (contMDiff_frameDeriv (hei i) (hw n)).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_frameDeriv e i (hwc n))⟩
  have hlim := (convergesInMean_jetMap (ContinuousLinearMap.id ℝ (V₈ × (Fin 3 → V₈)))
    (w := w) (dw := fun i n => frameDeriv e i (w n)) (f := fun x => θ x • a x)
    (g := fun i x => θ x • a' i x + frameDeriv e i θ x • a x)
    ⟨fun n => (hw n).continuous.memLp_of_hasCompactSupport (hwc n), hf.memLp, hw2⟩
    fun i => ⟨fun n => (contMDiff_frameDeriv (hei i) (hw n)).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_frameDeriv e i (hwc n)), hgm i, hdw i⟩).2.2
  have hlim' := tendsto_integral_functional hL hLc hpm hqm hlim
  have hzero : ∀ n, ∫ x, L x (w n x, fun i => frameDeriv e i (w n) x) ∂frameVolume e = 0 := by
    intro n
    have hp : Continuous fun x => ((w n x, fun i => frameDeriv e i (w n) x) :
        V₈ × (Fin 3 → V₈)) :=
      (hw n).continuous.prodMk (continuous_pi fun i =>
        (contMDiff_frameDeriv (hei i) (hw n)).continuous)
    have hsupp : ∀ {F : M → TripleSpace} {G : M → TripleSpace}, Continuous F → Continuous G →
        (∀ x ∉ tsupport b, G x = 0) → Integrable (fun x => ⟪F x, G x⟫) (frameVolume e) :=
      fun hF hG hG0 => (hF.inner hG).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hbc.isCompact fun x hx => by simp [hG0 x hx])
    have i1 := hsupp (F := fun x => tripleEquiv (frameDeriv e j (w n) x))
      (tripleEquiv.continuous.comp (contMDiff_frameDeriv (hei j) (hw n)).continuous) hTb
      fun x hx => (hb0 x hx).2.2.1
    have i2 := hsupp ((contMDiff_operatorZeroAt he hu).continuous.clm_apply hp) hb'
      fun x hx => (hb0 x hx).2.2.2
    have i3 := hsupp ((contMDiff_derivCommutator he hu j).continuous.clm_apply hp) htb.continuous
      fun x hx => by simp [(hb0 x hx).1]
    simp only [hLp]
    rw [integral_sub (f := fun x => ⟪tripleEquiv (frameDeriv e j (w n) x), Tb x⟫ +
        ⟪operatorZeroAt he u x (w n x, fun i => frameDeriv e i (w n) x), b' x⟫) (i1.add i2) i3,
      integral_add i1 i2,
      integral_inner_frameDeriv_of_hasCompactSupport he hu j (hw n) hb hbc]
    ring
  have hq0 : ∫ x, L x (q x) ∂frameVolume e = 0 :=
    tendsto_nhds_unique hlim' (by simp [hzero])
  obtain ⟨k1, k2⟩ := hκ'.integral_inner_eq_neg_of_hasCompactSupport hκi htb htbc
  refine ⟨k1, ?_⟩
  have hqL : (fun x => L x (q x)) =ᵐ[frameVolume e] fun x =>
      ⟪tripleEquiv (a' j x), Tb x⟫ + ⟪κ x, b' x⟫ -
        ⟪derivCommutator he u j x (a x, fun i => a' i x), tripleEquiv (b x)⟫ := by
    filter_upwards [hκ] with x hx
    rw [hLp, ← hx]
    by_cases hxb : x ∈ tsupport b
    · simp [q, (h1 x hxb).1, (h1 x hxb).2]
    · simp [(hb0 x hxb).1, (hb0 x hxb).2.2.1, (hb0 x hxb).2.2.2]
  have hloc : ∀ {F : M → TripleSpace} {G : M → TripleSpace},
      LocallyIntegrable F (frameVolume e) → Continuous G → (∀ x ∉ tsupport b, G x = 0) →
      Integrable (fun x => ⟪F x, G x⟫) (frameVolume e) := fun hF hG hG0 =>
    integrable_inner_of_hasCompactSupport hF hG (HasCompactSupport.intro hbc.isCompact hG0)
  have ha'i : ∀ i, LocallyIntegrable (a' i) (frameVolume e) := fun i => (haa' i).locallyIntegrable
  have t1 : Integrable (fun x => ⟪tripleEquiv (a' j x), Tb x⟫) (frameVolume e) :=
    hloc (fun x => by
      obtain ⟨s, hs, hi⟩ := ha'i j x
      exact ⟨s, hs, (tripleEquiv : V₈ →L[ℝ] TripleSpace).integrable_comp hi⟩) hTb
      fun x hx => (hb0 x hx).2.2.1
  have t2 : Integrable (fun x => ⟪κ x, b' x⟫) (frameVolume e) :=
    hloc hκi hb' fun x hx => (hb0 x hx).2.2.2
  have t3 : Integrable (fun x => ⟪derivCommutator he u j x (a x, fun i => a' i x),
      tripleEquiv (b x)⟫) (frameVolume e) := by
    refine Integrable.congr (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1
      (memLp_clm_field_of_hasCompactSupport
      (A := fun x => θ x • derivCommutator he u j x)
      (hθ.continuous.smul (contMDiff_derivCommutator he hu j).continuous) hθc.smul_right hqm)
      (htb.continuous.memLp_of_hasCompactSupport (p := 2) htbc)))
      (ae_of_all _ fun x => ?_)
    by_cases hxb : x ∈ tsupport b
    · simp only [q, (h1 x hxb).1, (h1 x hxb).2, one_smul, zero_smul, add_zero]
      rfl
    · simp [(hb0 x hxb).1]
  rw [integral_congr_ae hqL, integral_sub
    (f := fun x => ⟪tripleEquiv (a' j x), Tb x⟫ + ⟪κ x, b' x⟫) (t1.add t2) t3,
    integral_add t1 t2] at hq0
  rw [k2]
  linarith

end SeibergWitten.Cylinder

end
