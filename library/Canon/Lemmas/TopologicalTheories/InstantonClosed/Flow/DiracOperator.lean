/-
Operators of Dirac type with a variable matrix in a fixed frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.JetOperator
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.Manifold.SobolevEmbedding.Product
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Canon.Lemmas.SpectralFlow.CompactResolvent.Maximal

/-!
# Operators of Dirac type for a field of matrices

On a closed manifold with a frame `e` let `σ` be skew operators with the relations of Clifford and
`A` a smooth field of invertible matrices.  The operator of Dirac type of the fields
`e' a = ∑ b, A a b e b`, made symmetric for the volume of `e` by half their divergences, is
self-adjoint with compact resolvent on jets of class `L²_1`: a weak solution is, divided by the
ratio of the two volumes, a weak solution for the frame `e'`, so it has weak derivatives.

## Main definitions

* `FarTopology.InstantonClosed.IsCliffordSystem`: the relations.
* `FarTopology.InstantonClosed.diracL`: the operator from `L²_1` to `L²`.

## Main results

* `FarTopology.InstantonClosed.exists_eq_of_smooth_weak`: weak solutions are solutions.
* `FarTopology.InstantonClosed.compactResolvent_diracL`: compact resolvent.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Skew operators with the relations of Clifford. -/
structure IsCliffordSystem (σ : Fin 3 → F →L[ℝ] F) : Prop where
  /-- The operators are skew. -/
  skew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫
  /-- The relations. -/
  clifford : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The term of order zero that makes the operator symmetric. -/
def halfDivergence (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → F →L[ℝ] F)
    (A : M → Matrix (Fin 3) (Fin 3) ℝ) (x : M) : F →L[ℝ] F :=
  (1 / 2 : ℝ) • ∑ b, ∑ a,
    (frameDeriv e b (fun y => A y a b) x + frameDivergence he b x * A x a b) • σ a

/-- The operator at a point, applied to a value and derivatives. -/
def diracAt (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → F →L[ℝ] F)
    (A : M → Matrix (Fin 3) (Fin 3) ℝ) (x : M) : (F × (Fin 3 → F)) →L[ℝ] F :=
  (∑ b, ∑ a, A x a b • (σ a ∘L ContinuousLinearMap.proj (φ := fun _ : Fin 3 => F) b ∘L
      ContinuousLinearMap.snd ℝ F (Fin 3 → F))) +
    halfDivergence he σ A x ∘L ContinuousLinearMap.fst ℝ F (Fin 3 → F)

omit [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The operator at a point in terms of the value and the derivatives. -/
theorem diracAt_apply (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → F →L[ℝ] F)
    (A : M → Matrix (Fin 3) (Fin 3) ℝ) (x : M) (p : F) (d : Fin 3 → F) :
    diracAt he σ A x (p, d) =
      (∑ b, ∑ a, A x a b • σ a (d b)) + halfDivergence he σ A x p := by
  simp [diracAt]

/-- The operator applied to a smooth function. -/
def diracFun (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → F →L[ℝ] F)
    (A : M → Matrix (Fin 3) (Fin 3) ℝ) (φ : M → F) (x : M) : F :=
  diracAt he σ A x (φ x, fun i => frameDeriv e i φ x)

/-- A field of matrices with smooth entries and invertible values. -/
structure IsFrameChange (A : M → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- The entries are smooth. -/
  smooth : ∀ a b, ContMDiff I 𝓘(ℝ) ∞ fun x => A x a b
  /-- The matrices are invertible. -/
  isUnit_det : ∀ x, IsUnit (A x).det

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The identity matrices change no frame. -/
theorem isFrameChange_one : IsFrameChange (I := I) (fun _ : M => (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  ⟨fun _ _ => contMDiff_const, fun _ => by simp⟩

variable {A : M → Matrix (Fin 3) (Fin 3) ℝ} {σ : Fin 3 → F →L[ℝ] F}

omit [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M] in
/-- The operator at a point depends continuously on the point. -/
theorem continuous_diracAt (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A) :
    Continuous (diracAt he σ A) := by
  have hd : ∀ a b, Continuous fun x => frameDeriv e b (fun y => A y a b) x := fun a b =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he b).continuous (hA.smooth a b)
      (by simp)
  have hH : Continuous (halfDivergence he σ A) := by
    unfold halfDivergence
    exact Continuous.const_smul (continuous_finsetSum Finset.univ fun b _ =>
      continuous_finsetSum Finset.univ fun a _ => ((hd a b).add
        ((continuous_frameDivergence he b).mul (hA.smooth a b).continuous)).smul
          (continuous_const (y := σ a))) (1 / 2 : ℝ)
  exact (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
    (hA.smooth a b).continuous.smul continuous_const).add (hH.clm_comp continuous_const)

/-- The operator as a continuous field. -/
def diracField (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → F →L[ℝ] F)
    (A : M → Matrix (Fin 3) (Fin 3) ℝ) (hA : IsFrameChange (I := I) A) :
    C(M, (F × (Fin 3 → F)) →L[ℝ] F) :=
  ⟨diracAt he σ A, continuous_diracAt he hA⟩

variable [T2Space M] [CompactSpace M]

/-- The operator from `L²_1` to `L²`. -/
def diracL (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → F →L[ℝ] F)
    (A : M → Matrix (Fin 3) (Fin 3) ℝ) (hA : IsFrameChange (I := I) A) :
    ↥(frameSobolevJets F he) →L[ℝ] Lp F 2 (frameVolume e) :=
  jetOp he F F (diracField he σ A hA)

omit [T2Space M] in
/-- The operator is the pointwise operator. -/
theorem coeFn_diracL (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A)
    (J : ↥(frameSobolevJets F he)) :
    diracL he σ A hA J =ᵐ[frameVolume e] fun x => diracAt he σ A x (J.1 x) :=
  coeFn_jetOp he _ J

/-- A smooth function has a jet whose image is the operator applied to the function. -/
theorem exists_jet_diracFun (he : IsLocalFrameOn I E ∞ e univ) (hA : IsFrameChange (I := I) A)
    {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) :
    ∃ J : ↥(frameSobolevJets F he), SeibergWitten.jetValue he F J =ᵐ[frameVolume e] φ ∧
      diracL he σ A hA J =ᵐ[frameVolume e] diracFun he σ A φ := by
  obtain ⟨J, hJ, hv⟩ := exists_jet_of_smooth he hφ
  refine ⟨J, hv, ?_⟩
  filter_upwards [coeFn_diracL (σ := σ) he hA J, hJ] with x h1 h2
  rw [h1, h2]
  rfl

/-- **The operator is symmetric.** -/
theorem inner_diracL (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) (J K : ↥(frameSobolevJets F he)) :
    ⟪diracL he σ A hA J, SeibergWitten.jetValue he F K⟫ =
      ⟪SeibergWitten.jetValue he F J, diracL he σ A hA K⟫ := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have := isLocallyFiniteMeasure_frameVolume he
  have hfst : ∀ L : ↥(frameSobolevJets F he), MemLp (fun x => (L.1 x).1) 2 (frameVolume e) :=
    fun L => (ContinuousLinearMap.fst ℝ F (Fin 3 → F)).comp_memLp' (Lp.memLp L.1)
  have hsnd : ∀ (L : ↥(frameSobolevJets F he)) i,
      MemLp (fun x => (L.1 x).2 i) 2 (frameVolume e) :=
    fun L i => ((ContinuousLinearMap.proj i : (Fin 3 → F) →L[ℝ] F).comp
      (ContinuousLinearMap.snd ℝ F (Fin 3 → F))).comp_memLp' (Lp.memLp L.1)
  set B : Fin 3 → F →L[ℝ] F →L[ℝ] ℝ := fun a =>
    (innerSL ℝ).bilinearComp (σ a) (ContinuousLinearMap.id ℝ F) with hB
  set u : M → F := fun x => (J.1 x).1
  set v : M → F := fun x => (K.1 x).1
  set du : Fin 3 → M → F := fun b x => (J.1 x).2 b
  set dv : Fin 3 → M → F := fun b x => (K.1 x).2 b
  set g : Fin 3 → Fin 3 → M → ℝ := fun a b x =>
    A x a b * (⟪σ a (du b x), v x⟫ + ⟪σ a (u x), dv b x⟫) +
      (frameDeriv e b (fun y => A y a b) x + frameDivergence he b x * A x a b) *
        ⟪σ a (u x), v x⟫ with hg
  have hg0 : ∀ a b, Integrable (g a b) (frameVolume e) ∧
      ∫ x, g a b x ∂frameVolume e = 0 := fun a b => by
    have hw := SobolevEmbedding.isWeakFrameDeriv_bilin he (B a) (hfst J) (hsnd J) J.2 (hfst K)
      (hsnd K b) (K.2 b)
    have hloc : Integrable (fun x => B a (u x) (v x)) (frameVolume e) :=
      memLp_one_iff_integrable.1 ((B a).memLp_of_bilin 1 (hfst J) (hfst K))
    obtain ⟨h1, h2, h3⟩ := (hw.smul_left (hA.smooth a b)
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he b).continuous
        (hA.smooth a b) (by simp)) hloc.locallyIntegrable
      ).integral_eq_neg_integral_frameDivergence_smul
    have hpt : g a b = fun x => (A x a b • (B a (du b x) (v x) + B a (u x) (dv b x)) +
        frameDeriv e b (fun y => A y a b) x • B a (u x) (v x)) +
        frameDivergence he b x • (A x a b • B a (u x) (v x)) := by
      funext x
      simp only [hg, hB, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hpt]
    refine ⟨h1.add h2, ?_⟩
    rw [integral_add h1 h2, h3]
    exact neg_add_cancel _
  rw [← sub_eq_zero, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  rw [show (0 : ℝ) = ∫ x, ∑ b, ∑ a, g a b x ∂frameVolume e by
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => (hg0 a b).1]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [integral_finsetSum _ fun a _ => (hg0 a b).1]
    exact Finset.sum_eq_zero fun a _ => (hg0 a b).2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_diracL (σ := σ) he hA J, coeFn_diracL (σ := σ) he hA K,
    SeibergWitten.coeFn_jetValue he J, SeibergWitten.coeFn_jetValue he K] with x hJ hK hjJ hjK
  rw [hJ, hK, hjJ, hjK, show J.1 x = (u x, fun b => du b x) from rfl,
    show K.1 x = (v x, fun b => dv b x) from rfl, diracAt_apply, diracAt_apply]
  simp only [halfDivergence, hg, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    inner_add_left, inner_add_right, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have h1 := hσ.skew a (u x) (dv b x)
  have h2 := hσ.skew a (u x) (v x)
  rw [h1, h2]
  ring

/-- **Weak solutions against smooth functions are solutions.** -/
theorem exists_eq_of_smooth_weak (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) (h k : Lp F 2 (frameVolume e))
    (hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ →
      ∫ x, ⟪h x, diracFun he σ A φ x⟫ ∂frameVolume e =
        ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) :
    ∃ a, SeibergWitten.jetValue he F a = h ∧ diracL he σ A hA a = k := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have := isLocallyFiniteMeasure_frameVolume he
  set e' : Fin 3 → (x : M) → TangentSpace I x := fun a x => ∑ b, A x a b • e b x with he'def
  have he' : IsLocalFrameOn I E ∞ e' univ :=
    SeibergWitten.isLocalFrameOn_sum_smul he hA.smooth hA.isUnit_det
  have hM : ∀ x, frameMatrix he e' x = A x := fun x =>
    SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl
  set ρ : M → ℝ := fun x => frameRatio he e' x with hρ
  have hρs : ContMDiff I 𝓘(ℝ) ∞ ρ := contMDiff_frameRatio he he'
  have hρ0 : ∀ x, 0 < ρ x := frameRatio_pos he he'
  have hρi : Continuous fun x => (ρ x)⁻¹ := hρs.continuous.inv₀ fun x => (hρ0 x).ne'
  set Z : M → F →L[ℝ] F := fun x => ContinuousLinearMap.adjoint (halfDivergence he σ A x)
  have hZc : Continuous Z := by
    have hd : Continuous fun x => diracAt he σ A x ∘L ContinuousLinearMap.inl ℝ F (Fin 3 → F) :=
      (continuous_diracAt he hA).clm_comp continuous_const
    have heq : (fun x => diracAt he σ A x ∘L ContinuousLinearMap.inl ℝ F (Fin 3 → F)) =
        halfDivergence he σ A := by
      funext x
      refine ContinuousLinearMap.ext fun p => ?_
      simp [diracAt_apply]
    rw [heq] at hd
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).continuous.comp hd
  -- multiplication by continuous fields keeps square integrability
  have hmul : ∀ {B : M → F →L[ℝ] F}, Continuous B → ∀ {f : M → F},
      MemLp f 2 (frameVolume e) → MemLp (fun x => B x (f x)) 2 (frameVolume e) := by
    intro B hB f hf
    obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hB.continuousOn
    refine MemLp.of_le_mul (c := R) hf
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        hB.aestronglyMeasurable hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    exact ((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR x (mem_univ x)) (norm_nonneg _))
  have hsm : ∀ {c : M → ℝ}, Continuous c → ∀ {f : M → F},
      MemLp f 2 (frameVolume e) → MemLp (fun x => c x • f x) 2 (frameVolume e) := fun {c} hc _ hf => by
    simpa using hmul (B := fun x => c x • ContinuousLinearMap.id ℝ F) (hc.smul continuous_const) hf
  -- square integrability passes between the two volumes
  have hto : ∀ {f : M → F}, MemLp f 2 (frameVolume e) → MemLp f 2 (frameVolume e') := by
    intro f hf
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρs.continuous.continuousOn
    refine hf.of_measure_le_smul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    rw [frameVolume_eq_withDensity_frameRatio he he', ← withDensity_const]
    refine withDensity_mono (Eventually.of_forall fun x => ?_)
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x (mem_univ x)))
  have hfrom : ∀ {f : M → F}, MemLp f 2 (frameVolume e') → MemLp f 2 (frameVolume e) := by
    intro f hf
    have hs := contMDiff_frameRatio he' he
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuous.continuousOn
    refine hf.of_measure_le_smul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    rw [frameVolume_eq_withDensity_frameRatio he' he, ← withDensity_const]
    refine withDensity_mono (Eventually.of_forall fun x => ?_)
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x (mem_univ x)))
  set h' : M → F := fun x => (ρ x)⁻¹ • h x with hh'
  set k' : M → F := fun x => (ρ x)⁻¹ • (k x - Z x (h x)) with hk'
  have hh'm : MemLp h' 2 (frameVolume e') := hto (hsm hρi (Lp.memLp h))
  have hk'm : MemLp k' 2 (frameVolume e') :=
    hto (hsm hρi ((Lp.memLp k).sub (hmul hZc (Lp.memLp h))))
  have hweak' : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ →
      ∫ x, ⟪h' x, ∑ a, σ a (frameDeriv e' a φ x)⟫ ∂frameVolume e' =
        ∫ x, ⟪k' x, φ x⟫ ∂frameVolume e' := by
    intro φ hφ
    have hφc : MemLp φ 2 (frameVolume e) :=
      hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun x => ⟪h x, halfDivergence he σ A x (φ x)⟫) (frameVolume e) := by
      refine ((memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 (hmul hZc (Lp.memLp h))
        hφc))).congr (ae_of_all _ fun x => ?_)
      exact ContinuousLinearMap.adjoint_inner_left _ _ _
    obtain ⟨J, hJv, hJd⟩ := exists_jet_diracFun (σ := σ) he hA hφ
    have hi2 : Integrable (fun x => ⟪h x, diracFun he σ A φ x⟫) (frameVolume e) :=
      (L2.integrable_inner (𝕜 := ℝ) h (diracL he σ A hA J)).congr
        (hJd.mono fun x hx => by simp [hx])
    have hi3 : Integrable (fun x => ⟪k x, φ x⟫) (frameVolume e) :=
      (L2.integrable_inner (𝕜 := ℝ) k (SeibergWitten.jetValue he F J)).congr
        (hJv.mono fun x hx => by simp [hx])
    rw [integral_frameVolume_eq_integral_frameRatio_smul he he',
      integral_frameVolume_eq_integral_frameRatio_smul he he']
    have hl : ∀ x, frameRatio he e' x • ⟪h' x, ∑ a, σ a (frameDeriv e' a φ x)⟫ =
        ⟪h x, diracFun he σ A φ x⟫ - ⟪h x, halfDivergence he σ A x (φ x)⟫ := fun x => by
      rw [diracFun, diracAt_apply, inner_add_right, add_sub_cancel_right, hh']
      simp only [smul_eq_mul, real_inner_smul_left, ← mul_assoc,
        show frameRatio he e' x = ρ x from rfl, mul_inv_cancel₀ (hρ0 x).ne', one_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frameDeriv_eq_sum_frameMatrix_smul he e' a φ x, hM]
      simp [map_sum]
    have hr : ∀ x, frameRatio he e' x • ⟪k' x, φ x⟫ =
        ⟪k x, φ x⟫ - ⟪h x, halfDivergence he σ A x (φ x)⟫ := fun x => by
      rw [hk']
      simp only [smul_eq_mul, real_inner_smul_left, ← mul_assoc,
        show frameRatio he e' x = ρ x from rfl, mul_inv_cancel₀ (hρ0 x).ne', one_mul,
        inner_sub_left, Z, ContinuousLinearMap.adjoint_inner_left]
    simp only [hl, hr]
    rw [integral_sub hi2 hi1, integral_sub hi3 hi1, hweak φ hφ]
  choose G hG hGw using fun a => FrameDiracType.exists_isWeakFrameDeriv_of_weakSolution he'
    hσ.skew hσ.clifford hh'm hk'm hweak' a
  set D : Fin 3 → M → F := fun b x => ρ x • (∑ a, frameMatrix he' e x b a • G a x) +
    frameDeriv e b ρ x • h' x with hD
  have hρd : ∀ b, Continuous (frameDeriv e b ρ) := fun b =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he b).continuous hρs (by simp)
  have hDw : ∀ b, IsWeakFrameDeriv he b h (D b) := fun b => by
    refine ((IsWeakFrameDeriv.of_frames he' he hGw b).smul_left hρs (hρd b)
      ((hfrom hh'm).locallyIntegrable (by norm_num))).congr (ae_of_all _ fun x => ?_) EventuallyEq.rfl
    simp [hh', smul_smul, mul_inv_cancel₀ (hρ0 x).ne']
  have hDm : ∀ b, MemLp (D b) 2 (frameVolume e) := fun b =>
    (hsm hρs.continuous (memLp_finsetSum _ fun a _ =>
      hsm (contMDiff_frameMatrix he' he b a).continuous (hfrom (hG a)))).add
        (hsm (hρd b) (hfrom hh'm))
  set Fl : M → F × (Fin 3 → F) := fun x => (h x, fun b => D b x)
  have hFm : MemLp Fl 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨Lp.memLp h, memLp_pi_iff.mpr hDm⟩
  set a := sobolevJetOf he Fl hFm hDw
  have ha : SeibergWitten.jetValue he F a = h := by
    refine Lp.ext ?_
    filter_upwards [SeibergWitten.coeFn_jetValue he a, sobolevJetOf_ae he Fl hFm hDw] with x hx hx'
    rw [hx, show a.1 x = Fl x from hx']
  refine ⟨a, ha, sub_eq_zero.1 (eq_zero_of_forall_smooth (he := he) fun φ hφ => ?_)⟩
  obtain ⟨J, hJv, hJd⟩ := exists_jet_diracFun (σ := σ) he hA hφ
  have e1 : ⟪diracL he σ A hA a - k, SeibergWitten.jetValue he F J⟫ = 0 := by
    rw [inner_sub_left, inner_diracL hσ he hA, ha, sub_eq_zero, L2.inner_def, L2.inner_def]
    refine (integral_congr_ae ?_).trans ((hweak φ hφ).trans (integral_congr_ae ?_))
    · exact hJd.mono fun x hx => by simp [hx]
    · exact hJv.mono fun x hx => by simp [hx]
  rw [← e1, L2.inner_def]
  exact integral_congr_ae (hJv.mono fun x hx => by simp [hx])

/-- The inclusion of jets is compact and injective and the operator symmetric and maximal. -/
theorem compactResolvent_diracL (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) :
    SpectralFlow.CompactResolvent (SeibergWitten.jetValue he F) (diracL he σ A hA) := by
  have := completeSpace_frameSobolevJets (V := F) he
  refine SpectralFlow.CompactResolvent.of_maximal (SeibergWitten.isCompactOperator_jetValue he)
    (SeibergWitten.injective_jetValue he) (inner_diracL hσ he hA) fun h k hw =>
      exists_eq_of_smooth_weak hσ he hA h k fun φ hφ => ?_
  obtain ⟨J, hJv, hJd⟩ := exists_jet_diracFun (σ := σ) he hA hφ
  refine (integral_congr_ae ?_).trans ((hw J).trans (integral_congr_ae ?_))
  · exact hJd.mono fun x hx => by simp [hx]
  · exact hJv.mono fun x hx => by simp [hx]

end FarTopology.InstantonClosed
