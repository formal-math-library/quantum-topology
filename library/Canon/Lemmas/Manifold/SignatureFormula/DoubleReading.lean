/-
Readings of an operator on two copies of a space of sections.
-/
import Canon.Lemmas.Manifold.SignatureFormula.DoubleFrame
import Canon.Lemmas.Riemannian.Weitzenbock.LocalIndex

/-!
# Doubled readings

If an operator on a space of sections is read in charts of Dirac frame data, the operator acting on
two copies of the space is read in the doubled data, with the same weights.  A regular operator
stays regular on two copies.

## Main definitions

* `Supplements.RealIndex.pairEnd`, `pairRead`: the operator and the readings on two copies.

## Main results

* `Supplements.RealIndex.isReadingAtlas_pair`.
* `Supplements.RealIndex.regularOperator_pairEnd`.
-/

open Finset Set MeasureTheory Filter CliffordFour Riemannian.Weitzenbock
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace Supplements.RealIndex

variable {E W S : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S]

/-- An endomorphism acting on two copies of its space. -/
def pairEnd (T : Module.End ℝ S) : Module.End ℝ (WithLp 2 (S × S)) :=
  (WithLp.linearEquiv 2 ℝ (S × S)).symm.toLinearMap ∘ₗ T.prodMap T ∘ₗ
    (WithLp.linearEquiv 2 ℝ (S × S)).toLinearMap

/-- The value of the endomorphism on two copies. -/
theorem pairEnd_apply (T : Module.End ℝ S) (s : WithLp 2 (S × S)) :
    pairEnd T s = WithLp.toLp 2 (T s.fst, T s.snd) :=
  rfl

/-- The readings of two sections side by side. -/
def pairRead (read : S →ₗ[ℝ] E → W) : WithLp 2 (S × S) →ₗ[ℝ] E → WithLp 2 (W × W) where
  toFun s y := WithLp.toLp 2 (read s.fst y, read s.snd y)
  map_add' s t := funext fun y => by simp [← WithLp.toLp_add]
  map_smul' r s := funext fun y => by simp [← WithLp.toLp_smul]

/-- The reading of a pair. -/
theorem pairRead_apply (read : S →ₗ[ℝ] E → W) (s : WithLp 2 (S × S)) (y : E) :
    pairRead read s y = WithLp.toLp 2 (read s.fst y, read s.snd y) :=
  rfl

section Put

variable [MeasurableSpace E] {read : S →ₗ[ℝ] E → W} {m : E → ℝ} {μ : Measure E}

/-- The parts of a function whose products are those of a pair. -/
theorem isPut_fst_snd {f : E → WithLp 2 (W × W)} {s : WithLp 2 (S × S)}
    (h : IsPut (pairRead read) m μ f s) :
    IsPut read m μ (fun y => (f y).fst) s.fst ∧ IsPut read m μ (fun y => (f y).snd) s.snd := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have e := h (WithLp.toLp 2 (t, 0))
    simpa [pairRead_apply] using e
  · have e := h (WithLp.toLp 2 (0, t))
    simpa [pairRead_apply] using e

/-- The products of a pair from those of its parts. -/
theorem isPut_pair {f : E → WithLp 2 (W × W)} {s : WithLp 2 (S × S)}
    (h1 : IsPut read m μ (fun y => (f y).fst) s.fst)
    (h2 : IsPut read m μ (fun y => (f y).snd) s.snd)
    (i1 : ∀ t, Integrable (fun y => m y * ⟪read t y, (f y).fst⟫) μ)
    (i2 : ∀ t, Integrable (fun y => m y * ⟪read t y, (f y).snd⟫) μ) :
    IsPut (pairRead read) m μ f s := fun t => by
  rw [WithLp.prod_inner_apply]
  refine (congrArg₂ (· + ·) (h1 t.fst) (h2 t.snd)).trans ?_
  rw [← integral_add (i1 _) (i2 _)]
  exact integral_congr_ae (.of_forall fun y => by simp [pairRead_apply, mul_add])

end Put

section Chart

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {T : Module.End ℝ S} {read : S →ₗ[ℝ] E → W} {m : E → ℝ} {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ]

/-- **The operator on two copies is read in the doubled data.** -/
theorem isSmoothReading_pair {F : DiracFrame (Fin 4) E W} {γ : Fin 4 → W →L[ℝ] W}
    (h : IsSmoothReading T read F γ m μ) :
    IsSmoothReading (pairEnd T) (pairRead read) (doubleFrame F) (fun a => double (γ a)) m μ := by
  have hF := h.isDiracFrame
  have hfst : ∀ {f : E → WithLp 2 (W × W)}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ (fun y => (f y).fst) ∧ HasCompactSupport (fun y => (f y).fst) ∧
        tsupport (fun y => (f y).fst) ⊆ tsupport f := fun {f} hf hc =>
    ⟨(DiracSystem.sumFst W W).contDiff.comp hf, hc.comp_left (g := WithLp.fst) rfl,
      closure_mono fun y hy h0 => hy (by simp [h0])⟩
  have hsnd : ∀ {f : E → WithLp 2 (W × W)}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ (fun y => (f y).snd) ∧ HasCompactSupport (fun y => (f y).snd) ∧
        tsupport (fun y => (f y).snd) ⊆ tsupport f := fun {f} hf hc =>
    ⟨(DiracSystem.sumSnd W W).contDiff.comp hf, hc.comp_left (g := WithLp.snd) rfl,
      closure_mono fun y hy h0 => hy (by simp [h0])⟩
  have hd : ∀ {f : E → W}, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ F.domain →
      ∀ t, Integrable (fun y => m y * ⟪read t y, F.dirac f y⟫) μ := fun {f} hf hc hU t => by
    have hs := F.tsupport_dirac_subset f
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))
    refine h.integrable_inner hF.isOpen t (continuous_of_tsupport fun y hy => ?_)
      (hc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hU)
    refine ContinuousOn.continuousAt (s := F.domain) ?_ (hF.isOpen.mem_nhds (hU (hs hy)))
    exact continuousOn_finsetSum _ fun a _ => (hF.contDiffOn_cliff a).continuousOn.clm_apply
      (hF.contDiffOn_nabla a (hf.of_le h2).contDiffOn).continuousOn
  exact
  { continuousOn_read := fun s => (WithLp.prod_continuous_toLp 2 W W).comp_continuousOn
      ((h.continuousOn_read s.fst).prodMk (h.continuousOn_read s.snd))
    continuousOn_density := h.continuousOn_density
    density_pos := h.density_pos
    exists_put := fun f hf hc hU => by
      obtain ⟨hf1, hc1, hs1⟩ := hfst hf hc
      obtain ⟨hf2, hc2, hs2⟩ := hsnd hf hc
      obtain ⟨s, hs, he⟩ := h.exists_put _ hf1 hc1 (hs1.trans hU)
      obtain ⟨t, ht, he'⟩ := h.exists_put _ hf2 hc2 (hs2.trans hU)
      refine ⟨WithLp.toLp 2 (s, t), isPut_pair hs ht
        (fun v => h.integrable_inner hF.isOpen v hf1.continuous hc1 (hs1.trans hU))
        (fun v => h.integrable_inner hF.isOpen v hf2.continuous hc2 (hs2.trans hU)), fun y hy => ?_⟩
      exact congrArg (WithLp.toLp 2) (Prod.ext (he hy) (he' hy))
    map_put := fun f s hf hc hU hs => by
      obtain ⟨hf1, hc1, hs1⟩ := hfst hf hc
      obtain ⟨hf2, hc2, hs2⟩ := hsnd hf hc
      obtain ⟨h1, h2⟩ := isPut_fst_snd hs
      have e : ∀ y, (doubleFrame F).dirac f y = WithLp.toLp 2
          (F.dirac (fun z => (f z).fst) y, F.dirac (fun z => (f z).snd) y) := fun y =>
        dirac_doubleFrame ((hf.differentiable (by simp)) y)
      rw [show (doubleFrame F).dirac f = fun y => WithLp.toLp 2
        (F.dirac (fun z => (f z).fst) y, F.dirac (fun z => (f z).snd) y) from funext e]
      exact isPut_pair (h.map_put _ _ hf1 hc1 (hs1.trans hU) h1)
        (h.map_put _ _ hf2 hc2 (hs2.trans hU) h2) (hd hf1 hc1 (hs1.trans hU))
        (hd hf2 hc2 (hs2.trans hU))
    isDiracFrame := isDiracFrame_doubleFrame hF
    contDiffOn_vec := h.contDiffOn_vec
    contDiffOn_coeff := h.contDiffOn_coeff
    contDiffOn_conn := fun a => contDiff_double.comp_contDiffOn (h.contDiffOn_conn a)
    cliff_eq := fun a y hy => congrArg double (h.cliff_eq a y hy)
    map_frameMap := h.map_frameMap }

/-- **An atlas of readings doubles.** -/
theorem isReadingAtlas_pair {J : Type*} [Fintype J] {read : J → S →ₗ[ℝ] E → W}
    {F : J → DiracFrame (Fin 4) E W} {γ : Fin 4 → W →L[ℝ] W} {m χ : J → E → ℝ} {K : J → Set E}
    (h : IsReadingAtlas T read F γ m χ K μ) :
    IsReadingAtlas (pairEnd T) (fun j => pairRead (read j)) (fun j => doubleFrame (F j))
      (fun a => double (γ a)) m χ K μ where
  chart j := isSmoothReading_pair (h.chart j)
  isCompact := h.isCompact
  subset := h.subset
  continuousOn_weight := h.continuousOn_weight
  weight_nonneg := h.weight_nonneg
  norm_sq s := by
    have hint : ∀ j t, IntegrableOn (fun y => χ j y * m j y * ‖read j t y‖ ^ 2) (K j) μ :=
      fun j t => (((h.continuousOn_weight j).mul (((h.chart j).continuousOn_density).mono
        (h.subset j))).mul ((((h.chart j).continuousOn_read t).mono (h.subset j)).norm.pow 2)
          ).integrableOn_compact (h.isCompact j)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    refine (congrArg₂ (· + ·) (h.norm_sq s.fst) (h.norm_sq s.snd)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_add (hint j _) (hint j _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [pairRead_apply, WithLp.prod_norm_sq_eq_of_L2]
    exact (mul_add _ _ _).symm

end Chart

/-- **A regular operator is regular on two copies.** -/
theorem regularOperator_pairEnd {T : Module.End ℝ S} (hT : SpectralFlow.RegularOperator T) :
    SpectralFlow.RegularOperator (pairEnd T) where
  isSymmetric s t := by
    simp only [pairEnd_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (hT.isSymmetric _ _) (hT.isSymmetric _ _)
  exists_cauchySeq_subseq C u hu hTu := by
    have h1 : ∀ v : WithLp 2 (S × S), ‖v.fst‖ ≤ ‖v‖ ∧ ‖v.snd‖ ≤ ‖v‖ := fun v => by
      have h := WithLp.prod_norm_sq_eq_of_L2 v
      exact ⟨by nlinarith [norm_nonneg v, norm_nonneg v.fst, sq_nonneg ‖v.snd‖],
        by nlinarith [norm_nonneg v, norm_nonneg v.snd, sq_nonneg ‖v.fst‖]⟩
    obtain ⟨φ, hφ, hcφ⟩ := hT.exists_cauchySeq_subseq C (fun n => (u n).fst)
      (fun n => (h1 _).1.trans (hu n)) fun n => (h1 (pairEnd T (u n))).1.trans (hTu n)
    obtain ⟨ψ, hψ, hcψ⟩ := hT.exists_cauchySeq_subseq C (fun n => (u (φ n)).snd)
      (fun n => (h1 _).2.trans (hu _)) fun n => (h1 (pairEnd T (u (φ n)))).2.trans (hTu _)
    exact ⟨φ ∘ ψ, hφ.comp hψ, (WithLp.prod_uniformContinuous_toLp 2 S S).comp_cauchySeq
      ((hcφ.comp_tendsto hψ.tendsto_atTop).prodMk hcψ)⟩
  exists_tendsto μ u hu h := by
    obtain ⟨a, ha⟩ := hT.exists_tendsto μ (fun n => (u n).fst)
      ((DiracSystem.sumFst S S).uniformContinuous.comp_cauchySeq hu) fun v => by
        simpa [pairEnd_apply] using h (WithLp.toLp 2 (v, 0))
    obtain ⟨b, hb⟩ := hT.exists_tendsto μ (fun n => (u n).snd)
      ((DiracSystem.sumSnd S S).uniformContinuous.comp_cauchySeq hu) fun v => by
        simpa [pairEnd_apply] using h (WithLp.toLp 2 (0, v))
    exact ⟨WithLp.toLp 2 (a, b), ((WithLp.prod_continuous_toLp 2 S S).tendsto (a, b)).comp
      (ha.prodMk_nhds hb)⟩

end Supplements.RealIndex
