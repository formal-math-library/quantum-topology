/-
The linearised monopole operator on a manifold with a cylindrical end is symmetric.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.SmoothTriples
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Density of smooth triples and symmetry

On a manifold with a cylindrical end the compactly supported smooth triples are dense among the
triples of class `L²_1`: cut-offs reduce to compact support, where mollification applies.  For
such a triple Green's identity of the operator integrates by parts against any triple of class
`L²_1`, so by density the operator of a bounded configuration is symmetric.

## Main results

* `SeibergWitten.Cylinder.induction_on_smooth`: a closed property of smooth triples holds for all.
* `SeibergWitten.Cylinder.inner_boundedLinearization`: the operator is symmetric.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- A jet with compact support is a limit of jets of smooth triples with compact support. -/
private theorem mem_of_supportedJets {P : ↥(frameSobolevJets V₈ he) → Prop}
    (hP : IsClosed {J | P J})
    (hs : ∀ (J : ↥(frameSobolevJets V₈ he)) (w : M → V₈), ContMDiff I 𝓘(ℝ, V₈) ∞ w →
      HasCompactSupport w →
      (∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)) → P J)
    {K : Set M} (hK : IsCompact K) {J : ↥(frameSobolevJets V₈ he)}
    (hJ : J ∈ supportedJets he K) : P J := by
  obtain ⟨f, g, hf, hg, hfg, hf0, hg0, hJfg⟩ := exists_rep_of_supportedJets hK hJ
  obtain ⟨w, hw, hwc, -, hw2, hdw⟩ := exists_approx he isOpen_univ hK (subset_univ K) hf hg hfg
    hf0 hg0
  choose Jn hJn using fun n => exists_jet_of_hasCompactSupport he (hw n) (hwc n)
  have h := convergesInMean_jetMap (ContinuousLinearMap.id ℝ (V₈ × (Fin 3 → V₈))) hw2 hdw
  refine hP.mem_of_tendsto (b := atTop) (f := Jn) ?_
    (Eventually.of_forall fun n => hs (Jn n) (w n) (hw n) (hwc n) (hJn n))
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine h.2.2.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hJn n, hJfg] with x h1 h2
  simp only [Pi.sub_apply, ContinuousLinearMap.id_apply, h1, h2]

/-- **Density of smooth triples.**  A closed property of the jets of compactly supported smooth
triples holds for all jets. -/
theorem induction_on_smooth (h : IsCylindricalEnd he u τ)
    {P : ↥(frameSobolevJets V₈ he) → Prop} (hP : IsClosed {J | P J})
    (hs : ∀ (J : ↥(frameSobolevJets V₈ he)) (w : M → V₈), ContMDiff I 𝓘(ℝ, V₈) ∞ w →
      HasCompactSupport w →
      (∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)) → P J)
    (J : ↥(frameSobolevJets V₈ he)) : P J := by
  obtain ⟨θ, C, -, hθ, hb, hθs, h1⟩ := h.exists_exhaustion
  refine hP.mem_of_tendsto (tendsto_jetSmul hθ hb h1 J) (Eventually.of_forall fun n =>
    mem_of_supportedJets hP hs (h.isCompact_le (2 * (n + 1 : ℝ))) ?_)
  filter_upwards [coeFn_jetSmul he (hθ n) J] with x hx hxs
  have hns : x ∉ tsupport (θ n) := fun hx' => hxs (hθs n hx')
  rw [hx]
  simp [image_eq_zero_of_notMem_tsupport hns, frameDeriv_eq_zero_of_notMem_tsupport e _ hns]
  rfl

/-- Integration by parts of a smooth compactly supported triple against a triple of class
`L²_1`. -/
theorem integral_bilin_eq_zero (B : V₈ →L[ℝ] V₈ →L[ℝ] ℝ) {w : M → V₈}
    (hw : ContMDiff I 𝓘(ℝ, V₈) ∞ w) (hwc : HasCompactSupport w)
    (K : ↥(frameSobolevJets V₈ he)) (i : Fin 3) :
    Integrable (fun x => B (frameDeriv e i w x) (K.1 x).1 + B (w x) ((K.1 x).2 i) +
        frameDivergence he i x * B (w x) (K.1 x).1) (frameVolume e) ∧
      ∫ x, (B (frameDeriv e i w x) (K.1 x).1 + B (w x) ((K.1 x).2 i) +
        frameDivergence he i x * B (w x) (K.1 x).1) ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hf : LocallyIntegrable (fun x => (K.1 x).1) (frameVolume e) :=
    ((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp K.1)).locallyIntegrable
      one_le_two
  obtain ⟨L, hL, hwL⟩ := exists_compact_superset hwc
  obtain ⟨φ, hφ1, hφ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (isClosed_tsupport w) hwL
  obtain ⟨h1, h2, h3⟩ := (K.2 i).bilin_left B hw hf φ φ.contMDiff (HasCompactSupport.intro hL hφ0)
  have hφw : ∀ x ∈ tsupport w, φ x = 1 ∧ frameDeriv e i φ x = 0 := fun x hx => by
    have hev : (φ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := hφ1.filter_mono (nhds_le_nhdsSet hx)
    refine ⟨hev.self_of_nhds, ?_⟩
    unfold frameDeriv
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl
  have e1 : (fun x => φ x • (B (w x) ((K.1 x).2 i) + B (frameDeriv e i w x) (K.1 x).1)) =
      fun x => B (frameDeriv e i w x) (K.1 x).1 + B (w x) ((K.1 x).2 i) := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [(hφw x hx).1, one_smul, add_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  have e2 : (fun x => (frameDeriv e i φ x + frameDivergence he i x * φ x) • B (w x) (K.1 x).1) =
      fun x => frameDivergence he i x * B (w x) (K.1 x).1 := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · simp [(hφw x hx).1, (hφw x hx).2]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e1] at h1 h3
  rw [e2] at h2 h3
  exact ⟨h1.add h2, by rw [integral_add h1 h2, h3, neg_add_cancel]⟩

/-- **The operator is symmetric.** -/
theorem inner_boundedLinearization (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : M → C₇} (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (J K : ↥(frameSobolevJets V₈ he)) :
    ⟪boundedLinearization he u c hc J, tripleIncl he K⟫ =
      ⟪tripleIncl he J, boundedLinearization he u c hc K⟫ := by
  set T := boundedLinearization he u c hc
  refine induction_on_smooth h (P := fun J => ⟪T J, tripleIncl he K⟫ = ⟪tripleIncl he J, T K⟫)
    (isClosed_eq (T.continuous.inner continuous_const)
      ((tripleIncl he).continuous.inner continuous_const)) (fun J w hw hwc hJw => ?_) J
  set B : Fin 3 → V₈ →L[ℝ] V₈ →L[ℝ] ℝ := fun i =>
    (innerSL ℝ).bilinearComp (doubleFunction ∘L frameClifford i ∘L doubleFunction ∘L
      (tripleEquiv : V₈ →L[ℝ] TripleSpace)) (tripleEquiv : V₈ →L[ℝ] TripleSpace) with hB
  have hdiv := fun i => integral_bilin_eq_zero (B i) hw hwc K i
  rw [← sub_eq_zero, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  rw [show (0 : ℝ) = ∫ x, ∑ i, (B i (frameDeriv e i w x) (K.1 x).1 +
      B i (w x) ((K.1 x).2 i) + frameDivergence he i x * B i (w x) (K.1 x).1) ∂frameVolume e by
    rw [integral_finsetSum _ fun i _ => (hdiv i).1]
    exact (Finset.sum_eq_zero fun i _ => (hdiv i).2).symm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_boundedLinearization hc J, coeFn_boundedLinearization hc K,
    coeFn_tripleIncl he J, coeFn_tripleIncl he K, hJw] with x hJ hK hjJ hjK hx
  rw [hJ, hK, hjJ, hjK, hx]
  rw [linearizationSymbol_green he hu.2 (contMDiff_direction he u hu.1 hu.2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hB, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ← linearizationSymbol_principal he u x (c x).1 (c x).2]

end SeibergWitten.Cylinder
