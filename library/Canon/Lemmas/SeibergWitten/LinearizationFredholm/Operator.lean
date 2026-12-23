/-
The linearised Seiberg-Witten operator as a bounded operator from `L²_1` to `L²`.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Triple
import Canon.Lemmas.SeibergWitten.MonopoleMap.Operator
import Canon.Lemmas.Manifold.SobolevEmbedding.Product

/-!
# The linearised operator from `L²_1` to `L²`

On a closed three-manifold with a frame, for a smooth field `u` without zeros, the linearised
operator with gauge fixing of a configuration `c = (ψ, A₀ + i a)` of class `L⁴` is a bounded
operator `T_c` from triples of class `L²_1` to square integrable triples with the Euclidean
scalar product.  It is affine and continuous in `c`, differs from the operator of the trivial
configuration by a compact operator, and is symmetric: the pointwise identity of formal
self-adjointness integrates by the product rule for weak derivatives.

## Main definitions

* `SeibergWitten.tripleIncl`: the inclusion of triples of class `L²_1` in `L²`.
* `SeibergWitten.tripleGerm`: square integrable triples as classes of triples.
* `SeibergWitten.linearizationL`: the operator `T_c`.

## Main results

* `SeibergWitten.tripleGerm_linearizationL`: it lifts `SeibergWitten.linearization`.
* `SeibergWitten.inner_linearizationL`: it is symmetric.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The part of order zero of the trivial configuration at a point, on triples. -/
def baseAt (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) :
    V₈ →L[ℝ] TripleSpace :=
  LinearMap.toContinuousLinearMap
    (tripleEquiv.toLinearEquiv.toLinearMap ∘ₗ linearizationAt he u x 0 0 ∘ₗ
      LinearMap.inl ℝ V₈ (Fin 3 → V₈))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The value of the part of order zero. -/
theorem baseAt_apply (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (v : V₈) : baseAt he u x v = tripleEquiv (linearizationSymbol he u x 0 0 (v, 0)) := rfl

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The part of order zero depends continuously on the point. -/
theorem continuous_baseAt (he : IsLocalFrameOn I E ∞ e univ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    Continuous (baseAt he u) :=
  continuous_clm_apply.2 fun v =>
    (tripleEquiv.continuous.comp
      (continuous_linearizationSymbol_zero he hu.1 hu.2 (v, 0))).congr fun x =>
      (baseAt_apply he u x v).symm

variable {u : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
private theorem continuous_potentialAt (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    Continuous fun x => potentialAt (direction he u x) :=
  continuous_clm_apply.2 fun c => continuous_clm_apply.2 fun v =>
    (tripleEquiv.continuous.comp (((continuous_linearizationCross_direction he hu.1
      hu.2).clm_apply continuous_const).clm_apply continuous_const)).congr fun _ =>
      (potentialAt_apply _ c v).symm

/-- The field of the term linear in the configuration. -/
def potentialField (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    C(M, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) :=
  ⟨fun x => potentialAt (direction he u x), continuous_potentialAt he hu⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
private theorem continuous_smulRight_baseAt (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    Continuous fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (baseAt he u x) := by
  refine (continuous_clm_apply (𝕜 := ℝ) (E := ℝ) (F := V₈ →L[ℝ] TripleSpace)).2 fun r => ?_
  exact (continuous_baseAt he hu).const_smul r

/-- The field of the part of order zero of the trivial configuration, as bilinear in a number
and a triple. -/
def baseField (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    C(M, ℝ →L[ℝ] V₈ →L[ℝ] TripleSpace) :=
  ⟨fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (baseAt he u x),
    continuous_smulRight_baseAt he hu⟩

/-- The principal part applied to the derivatives of a jet. -/
def principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace :=
  ∑ i, doubleFunction ∘L frameClifford i ∘L doubleFunction ∘L
    (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L ContinuousLinearMap.proj i ∘L
      ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈)

/-- The value of the principal part. -/
theorem principalCLM_apply (J : V₈ × (Fin 3 → V₈)) :
    principalCLM J = ∑ i, doubleFunction (frameClifford i (doubleFunction (tripleEquiv (J.2 i)))) := by
  simp [principalCLM]

/-- The inclusion of triples of class `L²_1` in square integrable Euclidean triples. -/
def tripleIncl (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace).compLpL 2 (frameVolume e) ∘L jetValue he V₈

/-- Square integrable Euclidean triples as classes of triples. -/
def tripleGerm (μ : Measure M) : Lp TripleSpace 2 μ →ₗ[ℝ] (ae μ).Germ V₈ :=
  germOperator μ fun _ => tripleEquiv.symm.toLinearEquiv.toLinearMap

/-- The operator `T_c` of a configuration `c` of class `L⁴`, from `L²_1` to `L²`. -/
def linearizationL (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  haveI := isFiniteMeasure_frameVolume he
  principalCLM.compLpL 2 (frameVolume e) ∘L (frameSobolevJets V₈ he).subtypeL +
    jetFieldMul hE he (baseField he hu)
      (ContinuousMap.toLp 4 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℝ))) +
    jetFieldMul hE he (potentialField he hu) c

omit [T2Space M] [CompactSpace M] in
/-- The inclusion is the value in Euclidean coordinates. -/
theorem coeFn_tripleIncl (he : IsLocalFrameOn I E ∞ e univ) (J : ↥(frameSobolevJets V₈ he)) :
    tripleIncl he J =ᵐ[frameVolume e] fun x => tripleEquiv (J.1 x).1 := by
  filter_upwards [(tripleEquiv : V₈ →L[ℝ] TripleSpace).coeFn_compLp (jetValue he V₈ J),
    coeFn_jetValue he J] with x hx hx'
  rw [← hx']
  exact hx

/-- The operator is the pointwise operator. -/
theorem coeFn_linearizationL (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) (J : ↥(frameSobolevJets V₈ he)) :
    linearizationL hE he hu c J =ᵐ[frameVolume e]
      fun x => tripleEquiv (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)) := by
  have := isFiniteMeasure_frameVolume he
  set P := principalCLM.compLpL 2 (frameVolume e) J.1
  set one := ContinuousMap.toLp 4 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℝ))
  set B := jetFieldMul hE he (baseField he hu) one J
  set K := jetFieldMul hE he (potentialField he hu) c J
  have hsum : linearizationL hE he hu c J = P + B + K := rfl
  rw [hsum]
  filter_upwards [Lp.coeFn_add (P + B) K, Lp.coeFn_add P B,
    principalCLM.coeFn_compLp (p := 2) J.1,
    coeFn_jetFieldMul hE he (baseField he hu) one J,
    coeFn_jetFieldMul hE he (potentialField he hu) c J,
    ContinuousMap.coeFn_toLp (p := 4) (frameVolume e) (𝕜 := ℝ) (ContinuousMap.const M (1 : ℝ))]
    with x h1 h2 hP hB hK hone
  rw [h1, Pi.add_apply, h2, Pi.add_apply, linearizationSymbol_eq_add, hB, hK]
  have hP' : P x = principalCLM (J.1 x) := hP
  have hone' : one x = 1 := hone
  rw [hP', hone', principalCLM_apply]
  have h1' : (baseField he hu x) 1 = baseAt he u x := by
    show ((ContinuousLinearMap.id ℝ ℝ).smulRight (baseAt he u x)) 1 = _
    simp
  rw [h1', baseAt_apply]
  show _ + potentialAt (direction he u x) (c x) (J.1 x).1 = _
  abel

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M]
  [BorelSpace M] in
/-- Classes of square integrable triples determine the triples. -/
theorem injective_tripleGerm (μ : Measure M) : Function.Injective (tripleGerm μ) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh => Lp.ext ?_
  have h0 := Germ.coe_eq.1 (hh.trans Germ.coe_zero.symm)
  filter_upwards [h0, Lp.coeFn_zero TripleSpace 2 μ] with x hx hx0
  rw [hx0]
  exact tripleEquiv.symm.map_eq_zero_iff.1 hx

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M]
  [BorelSpace M] in
/-- The classes of Euclidean triples are the square integrable classes. -/
theorem range_tripleGerm (μ : Measure M) :
    LinearMap.range (tripleGerm μ) = squareIntegrableGerms μ V₈ := by
  ext γ
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(tripleEquiv.symm : TripleSpace →L[ℝ] V₈).compLp h, Germ.coe_eq.2 ?_⟩
    filter_upwards [(tripleEquiv.symm : TripleSpace →L[ℝ] V₈).coeFn_compLp h] with x hx
    exact hx
  · rintro ⟨h, rfl⟩
    refine ⟨(tripleEquiv : V₈ →L[ℝ] TripleSpace).compLp h, Germ.coe_eq.2 ?_⟩
    filter_upwards [(tripleEquiv : V₈ →L[ℝ] TripleSpace).coeFn_compLp h] with x hx
    show tripleEquiv.symm _ = _
    rw [hx]
    exact tripleEquiv.symm_apply_apply _

omit [T2Space M] [CompactSpace M] in
/-- The inclusion is the inclusion in classes of triples. -/
theorem tripleGerm_tripleIncl (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets V₈ he)) :
    tripleGerm (frameVolume e) (tripleIncl he J) = sobolevInclusion he V₈ J := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [coeFn_tripleIncl he J] with x hx
  show tripleEquiv.symm _ = _
  rw [hx]
  exact tripleEquiv.symm_apply_apply _

/-- The bounded operator lifts the linearisation. -/
theorem tripleGerm_linearizationL (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ}
    (hc : (c : M → C₇) =ᵐ[frameVolume e] fun x => (ψ x, a x))
    (J : ↥(frameSobolevJets V₈ he)) :
    tripleGerm (frameVolume e) (linearizationL hE he hu c J) = linearization he u ψ a J := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [coeFn_linearizationL hE he hu c J, hc] with x hx hcx
  show tripleEquiv.symm _ = linearizationAt he u x (ψ x) (a x) _
  rw [hx, hcx]
  exact tripleEquiv.symm_apply_apply _

/-- **The operator is symmetric.** -/
theorem inner_linearizationL (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) (J K : ↥(frameSobolevJets V₈ he)) :
    ⟪linearizationL hE he hu c J, tripleIncl he K⟫ =
      ⟪tripleIncl he J, linearizationL hE he hu c K⟫ := by
  set B : Fin 3 → V₈ →L[ℝ] V₈ →L[ℝ] ℝ := fun i =>
    (innerSL ℝ).bilinearComp (doubleFunction ∘L frameClifford i ∘L doubleFunction ∘L
      (tripleEquiv : V₈ →L[ℝ] TripleSpace)) (tripleEquiv : V₈ →L[ℝ] TripleSpace) with hB
  have hfst : ∀ L : ↥(frameSobolevJets V₈ he), MemLp (fun x => (L.1 x).1) 2 (frameVolume e) := fun L =>
    (ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp L.1)
  have hsnd : ∀ (L : ↥(frameSobolevJets V₈ he)) i, MemLp (fun x => (L.1 x).2 i) 2 (frameVolume e) :=
    fun L i => ((ContinuousLinearMap.proj i : (Fin 3 → V₈) →L[ℝ] V₈).comp
      (ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' (Lp.memLp L.1)
  have hdiv : ∀ i, Integrable (fun x => B i ((J.1 x).2 i) (K.1 x).1 +
        B i (J.1 x).1 ((K.1 x).2 i) + frameDivergence he i x * B i (J.1 x).1 (K.1 x).1) (frameVolume e) ∧
      ∫ x, (B i ((J.1 x).2 i) (K.1 x).1 + B i (J.1 x).1 ((K.1 x).2 i) +
        frameDivergence he i x * B i (J.1 x).1 (K.1 x).1) ∂frameVolume e = 0 := fun i => by
    obtain ⟨h1, h2, h3⟩ := (SobolevEmbedding.isWeakFrameDeriv_bilin he (B i) (hfst J) (hsnd J)
      J.2 (hfst K) (hsnd K i) (K.2 i)) (fun _ => 1) contMDiff_const
      (HasCompactSupport.of_compactSpace _)
    have hd : ∀ x, frameDeriv e i (fun _ : M => (1 : ℝ)) x = 0 := by
      intro x
      unfold frameDeriv
      rw [mfderiv_const]
      rfl
    simp only [smul_eq_mul, one_mul, hd, zero_add, mul_one] at h1 h2 h3
    refine ⟨h1.add h2, ?_⟩
    rw [integral_add h1 h2, h3]
    exact neg_add_cancel _
  rw [← sub_eq_zero, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  rw [show (0 : ℝ) = ∫ x, ∑ i, (B i ((J.1 x).2 i) (K.1 x).1 + B i (J.1 x).1 ((K.1 x).2 i) +
      frameDivergence he i x * B i (J.1 x).1 (K.1 x).1) ∂frameVolume e by
    rw [integral_finsetSum _ fun i _ => (hdiv i).1]
    exact (Finset.sum_eq_zero fun i _ => (hdiv i).2).symm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linearizationL hE he hu c J, coeFn_linearizationL hE he hu c K,
    coeFn_tripleIncl he J, coeFn_tripleIncl he K] with x hJ hK hjJ hjK
  rw [hJ, hK, hjJ, hjK]
  rw [linearizationSymbol_green he hu.2 (contMDiff_direction he u hu.1 hu.2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hB, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← linearizationSymbol_principal
      he u x (c x).1 (c x).2]

end SeibergWitten
