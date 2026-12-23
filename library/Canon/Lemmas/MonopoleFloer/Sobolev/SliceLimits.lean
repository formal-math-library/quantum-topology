/-
The slices of configurations on the cylinder which converge in a Sobolev norm.
-/
import Canon.Lemmas.MonopoleFloer.Push.TripleLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace

/-!
# Slices of limits in Sobolev norms

Smooth configurations on the cylinder may form a Cauchy sequence in the norms of `L²_{m+1}` on
compact sets.  Then their slices converge in the order `m`, locally uniformly in the time.

## Main definition

* `MonopoleFloer.IsSobolevCauchy e k f`: the Cauchy sequences.

## Main result

* `MonopoleFloer.IsSobolevCauchy.exists_tendsto_embed`: the slices.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory UniformSpace Module Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The functions `f n` are smooth and form a Cauchy sequence in the norm of `L²_k` on every compact
set. -/
structure IsSobolevCauchy (e : ι → (x : M) → TangentSpace I x) (k : ℕ) (f : ℕ → M → V) : Prop where
  contMDiff (n : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ (f n)
  tendsto (K : Set M) : IsCompact K →
    Tendsto (fun p : ℕ × ℕ => sobolevSize e K k (f p.1 - f p.2)) atTop (𝓝 0)

variable {e : ι → (x : M) → TangentSpace I x} {k : ℕ} {f : ℕ → M → V}

/-- Cauchy sequences are Cauchy sequences in the lower orders. -/
theorem IsSobolevCauchy.mono (h : IsSobolevCauchy e k f) {l : ℕ} (hl : l ≤ k) :
    IsSobolevCauchy e l f :=
  ⟨h.contMDiff, fun K hK => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto K hK) (fun _ => zero_le) fun p => monotone_nat_of_le_succ
      (f := fun k => sobolevSize e K k (f p.1 - f p.2)) (fun _ => sobolevSize_le_succ) hl⟩

/-- Linear maps preserve Cauchy sequences. -/
theorem IsSobolevCauchy.clm_comp [T2Space M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (h : IsSobolevCauchy e k f) (he : IsLocalFrameOn I E ∞ e univ)
    (L : V →L[ℝ] W) : IsSobolevCauchy e k fun n x => L (f n x) := by
  refine ⟨fun n => L.contMDiff.comp (h.contMDiff n), fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := exists_sobolevSize_apply_le he hK (contMDiff_const (c := L)) k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    simpa using ENNReal.Tendsto.const_mul (h.tendsto K hK) (.inr (ENNReal.coe_ne_top (r := C))))
    (fun _ => zero_le) fun p => ?_
  refine (congrArg _ (funext fun x => ?_)).trans_le (hC _ ((h.contMDiff p.1).sub (h.contMDiff p.2)))
  exact (map_sub L _ _).symm

/-- Derivatives of Cauchy sequences. -/
theorem IsSobolevCauchy.frameDeriv (h : IsSobolevCauchy e (k + 1) f)
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) :
    IsSobolevCauchy e k fun n => frameDeriv e i (f n) := by
  refine ⟨fun n => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
    (h.contMDiff n), fun K hK => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto K hK)
    (fun _ => zero_le) fun p => ?_
  refine (congrArg _ (funext fun x => ?_)).trans_le (sobolevSize_frameDeriv_le i)
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x))
    (mfderiv_sub ((h.contMDiff p.1).mdifferentiableAt (by simp))
      ((h.contMDiff p.2).mdifferentiableAt (by simp)))).symm

end Definition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- The slices of a section over the cylinder are bounded in the order `m` by the norm of `L²_{m+1}`
over an interval of times. -/
theorem exists_norm_embed_le_sobolevSize (hj : IsJetScale hT) (m : ℕ) (a : ℝ) : ∃ C : ℝ≥0,
    ∀ v : ℝ → FrameFields e.isFrame SpinorPair,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(v t)) → ∀ t ∈ Icc (a - 1) (a + 1),
        ENNReal.ofReal ‖hT.embed m (v t)‖ ≤ C * sobolevSize (cylinderFrame e.toFun)
          (Icc (a - 1) (a + 1) ×ˢ univ) (m + 1) fun p => v p.1 p.2 := by
  have he := isLocalFrameOn_cylinderFrame e.isFrame
  have hK : IsCompact (Icc (a - 1) (a + 1) ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨A, hA0, hA⟩ := exists_norm_embed_triple_le hj m
  obtain ⟨B, hB⟩ := exists_fieldNorm_le_sobolevSize e.isFrame m
  let L₁ : SpinorPair →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] :=
    .inl ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L .pi (fun _ => .fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])) ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
  let L₂ : SpinorPair →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] := .snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
  obtain ⟨C₁, hC₁⟩ := exists_sobolevSize_apply_le he hK (contMDiff_const (c := L₁)) (m + 1)
  obtain ⟨C₂, hC₂⟩ := exists_sobolevSize_apply_le he hK (contMDiff_const (c := L₂)) (m + 1)
  refine ⟨A.toNNReal * (B * C₁ + B * C₂), fun v hv t ht => ?_⟩
  set S := sobolevSize (cylinderFrame e.toFun) (Icc (a - 1) (a + 1) ×ˢ univ) (m + 1)
    fun p : ℝ × Y => v p.1 p.2
  have h1 : FarTopology.InstantonClosed.IsSmoothFamily (fun t => (extendedSection.symm ⇑(v t)).1) ∧
      IsSmoothFamily fun t => (extendedSection.symm ⇑(v t)).2 :=
    isSmoothFamily_extendedSection_iff.1 (by simpa only [LinearEquiv.apply_symm_apply] using hv)
  have h2 : ENNReal.ofReal (fieldNorm e.toFun m (fun y _ => (extendedSection.symm ⇑(v t)).1 y, 0)) ≤
      B * C₁ * S := by
    rw [mul_assoc]
    exact (hB _ _ (by linarith) (fun t => (fun y _ => (extendedSection.symm ⇑(v t)).1 y, 0))
      ⟨contMDiff_pi_space.2 fun _ => h1.1, contMDiff_const⟩ t ht).trans (mul_le_mul_right
        (hC₁ _ hv) _)
  have h3 : ENNReal.ofReal (fieldNorm e.toFun m (extendedSection.symm ⇑(v t)).2) ≤ B * C₂ * S := by
    rw [mul_assoc]
    exact (hB _ _ (by linarith) (fun t => (extendedSection.symm ⇑(v t)).2) h1.2 t ht).trans
      (mul_le_mul_right (hC₂ _ hv) _)
  refine (ENNReal.ofReal_le_ofReal (hA (v t))).trans ?_
  rw [ENNReal.ofReal_mul hA0]
  push_cast
  rw [mul_assoc, add_mul]
  exact mul_le_mul_right (ENNReal.ofReal_add_le.trans (add_le_add h2 h3)) _

/-- **Slices of limits.**  Sections over the cylinder which form a Cauchy sequence in `L²_{m+1}` on
compact sets have slices which converge in the order `m`, locally uniformly in the time. -/
theorem IsSobolevCauchy.exists_tendsto_embed (hj : IsJetScale hT) {m : ℕ}
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (h : IsSobolevCauchy (cylinderFrame e.toFun) (m + 1) fun n (p : ℝ × Y) => v n p.1 p.2) :
    ∃ x : ℝ → Completion (FrameFields e.isFrame SpinorPair), Continuous x ∧
      ∀ t, Tendsto (fun p : ℕ × ℝ => hT.embed m (v p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (x t)) := by
  have h1 (a : ℝ) : UniformCauchySeqOn (fun n t => hT.embed m (v n t)) atTop
      (Icc (a - 1) (a + 1)) := by
    obtain ⟨C, hC⟩ := exists_norm_embed_le_sobolevSize hj m a
    have h2 := ENNReal.Tendsto.const_mul (h.tendsto (Icc (a - 1) (a + 1) ×ˢ univ)
      (isCompact_Icc.prod isCompact_univ)) (.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h2
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1
      (h2.eventually_lt_const (ENNReal.ofReal_pos.2 hε))
    refine ⟨N, fun k hk l hl t ht => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 ((hC (fun t => v k t - v l t)
      ((h.contMDiff k).sub (h.contMDiff l)) t ht).trans_lt (hN k l hk hl))
  have h0 (t : ℝ) : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  choose x hx using fun t => cauchySeq_tendsto_of_complete ((h1 t).cauchySeq (h0 t))
  have h2 : TendstoLocallyUniformly (fun n t => hT.embed m (v n t)) x atTop := fun U hU t =>
    ⟨_, Icc_mem_nhds (by linarith) (by linarith),
      (h1 t).tendstoUniformlyOn_of_tendsto (fun s _ => hx s) U hU⟩
  have hxc : Continuous x := h2.continuous (.of_forall fun n =>
    hj.continuous_embed (h.contMDiff n) m)
  refine ⟨x, hxc, fun t => ?_⟩
  exact (tendsto_of_tendsto_of_dist ((hxc.tendsto t).comp tendsto_snd)
    (tendsto_uniformity_iff_dist_tendsto_zero.1
      (tendstoLocallyUniformly_iff_forall_tendsto.1 h2 t)))

end MonopoleFloer
