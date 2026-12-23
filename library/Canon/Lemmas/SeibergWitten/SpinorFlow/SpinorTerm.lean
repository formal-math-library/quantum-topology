/-
The spectral flow between large multiples of two spinors without zeros.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.SmoothRepresentative
import Canon.Lemmas.InstantonFloer.Closed.RelativeDegree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge
import Canon.Lemmas.SeibergWitten.SpinorFlow.Basic
import Canon.Lemmas.SeibergWitten.SpinorFlow.LargeFlow
import Canon.Lemmas.SeibergWitten.VortexLine.Massive
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.RelativeDegree
import Canon.Lemmas.FurtherTheory.EmptyLink.NormalisedGauge

/-!
# The terms of two spinors

The spinor enters the extended Hessian of the Chern-Simons-Dirac functional through a term of order
zero which anticommutes with the symbol.  The spectral flow between large multiples of the terms of
two spinors without zeros is the difference of their degrees, whatever bounded terms are added.

## Main result

* `SeibergWitten.SpinorFlow.exists_forall_boundedFlow_eq_spinorDegree`
-/

open Set Filter MeasureTheory Manifold AffineMap MonopoleFloer
open scoped Manifold ContDiff ENNReal RealInnerProductSpace Quaternion
open FarTopology.InstantonClosed SpectralFlow.CompactResolvent FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine (massTerm massTerm_apply inner_massTerm norm_massTerm_sq
  sliceSymbol_massTerm)

noncomputable section

namespace SeibergWitten.SpinorFlow

section Abstract

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j D : X →L[ℝ] 𝓗}
  {T S P P' : 𝓗 →L[ℝ] 𝓗} {r : ℝ}

/-- Let the product of the operator with a bounded operator be of order zero.  Then there is no flow
between terms whose products with the latter are large. -/
theorem boundedFlow_eq_zero_of_inner_eq (hD : SpectralFlow.CompactResolvent j D)
    (h : ∀ a, 2 * ⟪D a, T (j a)⟫ = ⟪S (j a), j a⟫) (hr : ‖S‖ < 2 * r) (hP : P ∈ symmOps 𝓗)
    (hP' : P' ∈ symmOps 𝓗) (h1 : ∀ v, r * ‖v‖ ^ 2 ≤ ⟪P v, T v⟫)
    (h2 : ∀ v, r * ‖v‖ ^ 2 ≤ ⟪P' v, T v⟫) : boundedFlow j D P P' = 0 := by
  have h3 : ∀ L : 𝓗 →L[ℝ] 𝓗, (∀ v, r * ‖v‖ ^ 2 ≤ ⟪L v, T v⟫) →
      Function.Injective (perturbed j D L) := fun L hL =>
    (injective_iff_map_eq_zero _).2 fun a ha => by
    have e1 : ⟪perturbed j D L a, T (j a)⟫ = 0 := by rw [ha, inner_zero_left]
    rw [perturbed_apply, inner_add_left] at e1
    have e2 := h a
    have e3 := hL (j a)
    have e4 : -(‖S‖ * ‖j a‖ ^ 2) ≤ ⟪S (j a), j a⟫ := by
      rw [neg_le, ← inner_neg_left]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
    have e5 : (2 * r - ‖S‖) * ‖j a‖ ^ 2 ≤ 0 := by linarith
    have e6 : ‖j a‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right e5 (by linarith)
    exact (map_eq_zero_iff _ hD.injective).1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm e6 (sq_nonneg _))))
  refine segmentFlow_eq_zero (S := perturbed j D) convex_symmOps
    (continuous_perturbed j D).continuousOn (fun p hp => compactResolvent_perturbed hD hp) hP hP'
      fun s hs => ?_
  rw [eigenCount_singleton_zero hD.injective (h3 _ fun v => ?_),
    eigenCount_singleton_zero hD.injective (h3 _ h1)]
  simp only [lineMap_apply_module, _root_.add_apply, _root_.smul_apply, inner_add_left,
    real_inner_smul_left]
  have := mul_le_mul_of_nonneg_left (h1 v) (sub_nonneg.2 hs.2)
  have := mul_le_mul_of_nonneg_left (h2 v) hs.1
  linarith

/-- Flows between terms with the same ends up to terms without flow. -/
theorem boundedFlow_eq_of_eq_zero (hD : SpectralFlow.CompactResolvent j D) {A A' : 𝓗 →L[ℝ] 𝓗}
    (hP : P ∈ symmOps 𝓗) (hP' : P' ∈ symmOps 𝓗) (hA : A ∈ symmOps 𝓗) (hA' : A' ∈ symmOps 𝓗)
    (h : boundedFlow j D P A = 0) (h' : boundedFlow j D P' A' = 0) :
    boundedFlow j D P P' = boundedFlow j D A A' := by
  have f₁ := boundedFlow_add hD hP hA hA'
  have f₂ := boundedFlow_add hD hP hP' hA'
  omega

end Abstract

section Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)
  {f f' : M → ℍ[ℝ]} {T T' : Lp SpinorPair 2 (frameVolume e.toFun) →L[ℝ]
    Lp SpinorPair 2 (frameVolume e.toFun)}

omit [T2Space M] [CompactSpace M] in
/-- A unit spinor acts as an isometry. -/
theorem norm_eq_of_forall_ae_eq (hf : ∀ y, ‖f y‖ = 1)
    (hT : ∀ v, T v =ᵐ[frameVolume e.toFun] fun y => massTerm (f y) (v y))
    (v : Lp SpinorPair 2 (frameVolume e.toFun)) : ‖T v‖ = ‖v‖ := by
  have h1 : ∀ᵐ y ∂frameVolume e.toFun, ‖T v y‖ = ‖v y‖ := by
    filter_upwards [hT v] with y hy
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hy, norm_massTerm_sq, hf y, one_pow, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h1.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (h1.mono fun _ h => h.ge))

omit [T2Space M] [CompactSpace M] in
/-- The product of the terms of a spinor and of its direction is positive. -/
theorem mul_sq_norm_le_inner {m : ℝ} (hm : 0 < m) (h0 : ∀ y, m ≤ ‖f y‖)
    (hT : ∀ v, T v =ᵐ[frameVolume e.toFun] fun y => massTerm (f y) (v y))
    (hT' : ∀ v, T' v =ᵐ[frameVolume e.toFun] fun y => massTerm (‖f y‖⁻¹ • f y) (v y))
    (v : Lp SpinorPair 2 (frameVolume e.toFun)) : m * ‖v‖ ^ 2 ≤ ⟪T v, T' v⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner v v).const_mul m) (L2.integrable_inner _ _) ?_
  filter_upwards [hT v, hT' v] with y h1 h2
  rw [h1, h2, map_smul, _root_.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_massTerm_sq]
  refine (mul_le_mul_of_nonneg_right (h0 y) (sq_nonneg _)).trans_eq ?_
  have := (hm.trans_le (h0 y)).ne'
  field_simp

/-- There is no flow between large multiples of a spinor without zeros and of its direction. -/
theorem exists_forall_boundedFlow_normalized (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hf0 : ∀ y, f y ≠ 0) (hT : ∀ v, T v =ᵐ[frameVolume e.toFun] fun y => massTerm (f y) (v y))
    (hT' : ∀ v, T' v =ᵐ[frameVolume e.toFun] fun y => massTerm (‖f y‖⁻¹ • f y) (v y)) (C : ℝ) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ t' ≥ t₀, ∀ K ∈ symmOps (Lp SpinorPair 2 (frameVolume e.toFun)), ‖K‖ ≤ C →
      boundedFlow (jetValue e.isFrame SpinorPair)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) (t • T + K) (t' • T') = 0 := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) e.isFrame
  have hg := FurtherTheory.EmptyLink.inv_norm_smul_mem_gaugeGroup hf hf0
  have hn := norm_eq_of_forall_ae_eq e hg.2 hT'
  have hs : T ∈ symmOps _ := mem_symmOps_of_forall_ae_eq (fun _ => inner_massTerm _) hT
  have hs' : T' ∈ symmOps _ := mem_symmOps_of_forall_ae_eq (fun _ => inner_massTerm _) hT'
  obtain ⟨S, -, hS⟩ := exists_forall_two_mul_inner_eq e.isFrame isCliffordSystem_sliceSymbol
    (contMDiff_clm_of_apply fun v => (massTerm.flip v).contMDiff.comp hg.1)
      (fun _ => inner_massTerm _) (fun _ k v => by rw [sliceSymbol_massTerm, neg_neg]) hT'
  obtain ⟨m, hm, h0⟩ := isCompact_univ.exists_forall_le' hf.continuous.norm.continuousOn (a := 0)
    fun y _ => norm_pos_iff.2 (hf0 y)
  have hp := mul_sq_norm_le_inner e hm (fun y => h0 y (mem_univ y)) hT hT'
  refine ⟨max (‖S‖ + 1) ((‖S‖ + 1 + C) / m), fun t ht t' ht' K hK hC => ?_⟩
  have ht1 := (le_max_left _ _).trans ht
  have ht2 := (div_le_iff₀ hm).1 ((le_max_right _ _).trans ht)
  refine boundedFlow_eq_zero_of_inner_eq (compactResolvent_diracL isCliffordSystem_sliceSymbol _
    isFrameChange_one) hS (r := ‖S‖ + 1) (by linarith [norm_nonneg S])
      (add_mem_symmOps (smul_mem_symmOps hs t) hK) (smul_mem_symmOps hs' t') (fun v => ?_)
        fun v => ?_
  · have h1 : -(C * ‖v‖ ^ 2) ≤ ⟪K v, T' v⟫ := by
      rw [neg_le, ← inner_neg_left]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg, hn, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (K.le_of_opNorm_le hC v) (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (hp v) ((by positivity : 0 ≤ ‖S‖ + 1).trans ht1)
    have h3 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg ‖v‖)
    rw [_root_.add_apply, _root_.smul_apply, inner_add_left, real_inner_smul_left]
    linarith
  · rw [_root_.smul_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ht') (sq_nonneg _)

/-- Right multiplications which carry multiplications by unit spinors to each other. -/
theorem exists_isGaugeField_massTerm {g g' : M → ℍ[ℝ]}
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup M) (hg' : g' ∈ InstantonFloer.Closed.gaugeGroup M) :
    ∃ G G' : M → SpinorPair →L[ℝ] SpinorPair, ∃ hG : IsGaugeField (I := 𝓡 3) sliceSymbol G G',
      (∀ y v, massTerm (g' y) v = G' y (massTerm (g y) (G y v))) ∧
        (gaugeFlow e.isFrame isFrameChange_one hG : ℝ) =
          InstantonFloer.Closed.gaugeDegree e g - InstantonFloer.Closed.gaugeDegree e g' := by
  obtain ⟨G, G', hG, hGh, hflow⟩ := exists_isGaugeField_sliceSymbol e
    (InstantonFloer.Closed.mul_mem_gaugeGroup (InstantonFloer.Closed.star_mem_gaugeGroup hg') hg)
  refine ⟨G, G', hG, fun y v => ?_, hflow.trans (gaugeDegree_star_mul hg' hg)⟩
  obtain ⟨V, w⟩ := v
  refine (injective_iff_map_eq_zero (G y)).2 (fun v hv => norm_eq_zero.1
    (by rw [← hG.norm_map y, hv, norm_zero])) ?_
  have a := InstantonFloer.Closed.mul_star_of_mem_gaugeGroup hg y
  have a' := InstantonFloer.Closed.mul_star_of_mem_gaugeGroup hg' y
  rw [hG.apply_inv, hGh, massTerm_apply, hGh, massTerm_apply]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · show w * _ = w * _ * _
    rw [mul_assoc, mul_assoc, a, mul_one]
  · show V * _ * _ = V * _
    rw [mul_assoc, ← mul_assoc (g' y), a', one_mul]

/-- The flow between large multiples of two unit spinors. -/
theorem exists_forall_boundedFlow_unit {g g' : M → ℍ[ℝ]}
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup M) (hg' : g' ∈ InstantonFloer.Closed.gaugeGroup M)
    (hT : ∀ v, T v =ᵐ[frameVolume e.toFun] fun y => massTerm (g y) (v y))
    (hT' : ∀ v, T' v =ᵐ[frameVolume e.toFun] fun y => massTerm (g' y) (v y)) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, (boundedFlow (jetValue e.isFrame SpinorPair)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one) (t • T) (t • T') : ℝ) =
        InstantonFloer.Closed.gaugeDegree e g - InstantonFloer.Closed.gaugeDegree e g' := by
  obtain ⟨G, G', hG, h1, h2⟩ := exists_isGaugeField_massTerm e hg hg'
  have hi : ∀ y, Function.Injective (massTerm (g y)) := fun y =>
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have h := norm_massTerm_sq (g y) v
      rw [hv, hg.2 y, norm_zero, zero_pow two_ne_zero, one_pow, one_mul] at h
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h.symm)
  obtain ⟨t₀, h⟩ := exists_forall_boundedFlow_eq e.isFrame isCliffordSystem_sliceSymbol
    (contMDiff_clm_of_apply fun v => (massTerm.flip v).contMDiff.comp hg.1)
      (fun _ => inner_massTerm _) (fun _ k v => by rw [sliceSymbol_massTerm, neg_neg]) hi hG h1
        hT hT' 0
  refine ⟨t₀, fun t ht => ?_⟩
  rw [← h2, ← h t ht t ht 0 zero_mem_symmOps 0 zero_mem_symmOps (by simp) (by simp), add_zero,
    add_zero]

/-- **The flow between large multiples of two spinors** without zeros. -/
theorem exists_forall_boundedFlow_eq_spinorDegree (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f') (hf0 : ∀ y, f y ≠ 0) (hf0' : ∀ y, f' y ≠ 0)
    (hT : ∀ v, T v =ᵐ[frameVolume e.toFun] fun y => massTerm (f y) (v y))
    (hT' : ∀ v, T' v =ᵐ[frameVolume e.toFun] fun y => massTerm (f' y) (v y)) (C : ℝ) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ t' ≥ t₀, ∀ K ∈ symmOps (Lp SpinorPair 2 (frameVolume e.toFun)),
      ∀ K' ∈ symmOps (Lp SpinorPair 2 (frameVolume e.toFun)), ‖K‖ ≤ C → ‖K'‖ ≤ C →
        (boundedFlow (jetValue e.isFrame SpinorPair)
          (diracL e.isFrame sliceSymbol _ isFrameChange_one) (t • T + K) (t' • T' + K') : ℝ) =
            spinorDegree e f - spinorDegree e f' := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) e.isFrame
  have := isFiniteMeasure_frameVolume e.isFrame
  have := secondCountableTopology_of_compact e.isFrame
  have hcr := compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame
    (isFrameChange_one (I := 𝓡 3) (M := M))
  have hg := FurtherTheory.EmptyLink.inv_norm_smul_mem_gaugeGroup hf hf0
  have hg' := FurtherTheory.EmptyLink.inv_norm_smul_mem_gaugeGroup hf' hf0'
  have hc (g : M → ℍ[ℝ]) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
      Continuous fun y => massTerm (g y) := massTerm.continuous.comp hg.continuous
  have hs {g : M → ℍ[ℝ]} {L : Lp SpinorPair 2 (frameVolume e.toFun) →L[ℝ]
      Lp SpinorPair 2 (frameVolume e.toFun)}
      (hL : ∀ v, L v =ᵐ[frameVolume e.toFun] fun y => massTerm (g y) (v y)) (r : ℝ) :
      r • L ∈ symmOps _ :=
    smul_mem_symmOps (mem_symmOps_of_forall_ae_eq (fun _ => inner_massTerm _) hL) r
  have hT₁ := coeFn_fieldOp (V := SpinorPair) (W := SpinorPair) (frameVolume e.toFun)
    ⟨_, hc _ hg.1⟩
  have hT₂ := coeFn_fieldOp (V := SpinorPair) (W := SpinorPair) (frameVolume e.toFun)
    ⟨_, hc _ hg'.1⟩
  obtain ⟨t₁, h₁⟩ := exists_forall_boundedFlow_normalized e hf hf0 hT hT₁ C
  obtain ⟨t₂, h₂⟩ := exists_forall_boundedFlow_normalized e hf' hf0' hT' hT₂ C
  obtain ⟨t₃, h₃⟩ := exists_forall_boundedFlow_unit e hg hg' hT₁ hT₂
  refine ⟨max t₁ t₂, fun t ht t' ht' K hK K' hK' hKC hKC' => ?_⟩
  obtain ⟨r, r₁, r₂, r₃⟩ : ∃ r, t₁ ≤ r ∧ t₂ ≤ r ∧ t₃ ≤ r :=
    ⟨max (max t₁ t₂) t₃, by simp, by simp, by simp⟩
  have e₁ := boundedFlow_eq_of_eq_zero hcr (add_mem_symmOps (hs hT t) hK)
    (add_mem_symmOps (hs hT' t') hK') (hs hT₁ r) (hs hT₂ r)
      (h₁ t ((le_max_left _ _).trans ht) r r₁ K hK hKC)
        (h₂ t' ((le_max_right _ _).trans ht') r r₂ K' hK' hKC')
  exact (congrArg (Int.cast (R := ℝ)) e₁).trans (h₃ r r₃)

end Closed

end SeibergWitten.SpinorFlow
