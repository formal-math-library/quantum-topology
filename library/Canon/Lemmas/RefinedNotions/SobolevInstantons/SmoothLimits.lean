/-
Rough sections over orbifolds as uniform limits of smooth ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.BoundedJet

/-!
# Rough sections as uniform limits

A section of class `L²_m` over an orbifold, where `m` is greater than the dimension, is equal almost
everywhere to a section which is near each point a uniform limit of smooth sections, together with
the covariant derivative.

## Main definition

* `RefinedNotions.IsContinuousSection`: the section is near each point a uniform limit of smooth ones.

## Main result

* `RefinedNotions.exists_tendstoUniformlyOn`: the limits.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Module MeasureTheory
open FurtherProofs.Orbifold OrbifoldSpace
open FurtherProofs.InstantonKnot (ae_eq_of_convergesInMean)

noncomputable section

namespace RefinedNotions

/-- Uniform limits on a space of finite measure are limits in the mean. -/
private theorem convergesInMean_of_tendstoUniformly {Y W : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup W] {μ : Measure Y} [IsFiniteMeasure μ] {u : ℕ → Y → W} {v : Y → W}
    (hu : ∀ k, MemLp (u k) 2 μ) (h : TendstoUniformly u v atTop) :
    Manifold.ConvergesInMean 2 μ u v := by
  have h1 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ y, ‖u k y - v y‖ ≤ ε :=
    (Metric.tendstoUniformly_iff.1 h ε hε).mono fun k hk y => by
      rw [← dist_eq_norm, dist_comm]
      exact (hk y).le
  have hv : AEStronglyMeasurable v μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hu k).1) (ae_of_all _ fun y => h.tendsto_at y)
  refine ⟨hu, ?_, ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_⟩
  · obtain ⟨k, hk⟩ := (h1 one_pos).exists
    have h2 := (hu k).sub (MemLp.of_bound ((hu k).1.sub hv) 1 (ae_of_all _ hk))
    rwa [sub_sub_cancel] at h2
  · have h2 : Tendsto (fun ε : ℝ => μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ε) (𝓝[>] 0)
        (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹)
        (ENNReal.continuous_ofReal.tendsto 0) (Or.inr (by finiteness))
      rw [ENNReal.ofReal_zero, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε, hε0⟩ := ((h2.eventually (ge_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact (h1 hε0).mono fun k hk => (eLpNorm_le_of_ae_bound (ae_of_all _ hk)).trans hε

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}

/-- Near each point the section `f` is a uniform limit of smooth sections. -/
def IsContinuousSection (F : MetricBundle T V) (f : X → V) : Prop :=
  ∀ x, ∃ w : ℕ → X → V, (∀ k, F.IsSmooth (w k)) ∧ ∃ O ∈ 𝓝 x, TendstoUniformlyOn w f atTop O

variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [T2Space X] [FiniteDimensional ℝ V]
  {f v : X → V} {a b : X → PiLp 2 fun _ : Fin n => V}

/-- The covariant derivative of a section is determined on open sets. -/
private theorem ae_eq_of_ae_eq (ha : F.IsLocalJet f a) (hb : F.IsLocalJet v b) {O : Set X}
    (hO : IsOpen O) (h : ∀ᵐ x ∂T.volume, x ∈ O → f x = v x) :
    ∀ᵐ x ∂T.volume, x ∈ O → a x = b x := by
  have := secondCountableTopology_quotient I X
  refine (measure_null_of_locally_null _ fun x hx => ?_ : T.volume {x | ¬(x ∈ O → a x = b x)} = 0)
  obtain ⟨hxO, -⟩ := Classical.not_imp.1 hx
  obtain ⟨θ, hθ, h1, h0, -⟩ := exists_isSmoothFunction_one_nhds I isClosed_singleton
    (singleton_subset_iff.2 (hO.interior_eq.symm ▸ hxO))
  have h2 : (fun y => θ y • f y) =ᵐ[T.volume] fun y => θ y • v y := h.mono fun y hy => by
    by_cases hyO : y ∈ O
    · simp only [hy hyO]
    · simp only [h0 y hyO, zero_smul]
  have h3 := ((ha.smul hθ).congr h2 (ae_eq_refl _)).ae_eq (hb.smul hθ)
  have h4 := (eventually_nhdsSet_iff_forall.1 h1 x rfl).eventually_nhds
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h4),
    measure_mono_null (fun y hy => mt (fun h5 _ => PiLp.ext fun i => ?_) hy.1) (ae_iff.1 h3)⟩
  have h6 : θ =ᶠ[𝓝 y] fun _ => 1 := hy.2
  simpa [T.frameDeriv_congr i h6, MetricFrame.frameDeriv_fun_const, h6.self_of_nhds] using
    congrArg (fun v => v i) h5

omit [T2Space X] in
/-- Uniform limits of smooth sections are equal on an open set if they are so almost everywhere. -/
private theorem eqOn_of_tendstoUniformly {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {G : MetricBundle T W} {w w' : ℕ → X → W} {c c' : X → W}
    (hw : ∀ k, G.IsSmooth (w k)) (hw' : ∀ k, G.IsSmooth (w' k)) (hc : TendstoUniformly w c atTop)
    (hc' : TendstoUniformly w' c' atTop) {O : Set X} (hO : IsOpen O)
    (h : ∀ᵐ x ∂T.volume, x ∈ O → c x = c' x) : EqOn c c' O := by
  have h1 : Continuous fun x => ‖c x - c' x‖ :=
    (uniformContinuous_norm.comp_tendstoUniformly (hc.sub hc')).continuous
      (Frequently.of_forall fun k => ((hw k).sub (hw' k)).continuous_norm)
  have h2 := Measure.eqOn_open_of_ae_eq (μ := T.volume) (f := fun x => ‖c x - c' x‖)
    (g := fun _ => 0) ((ae_restrict_iff' hO.measurableSet).2 (h.mono fun x hx hxO => by
      simp only [hx hxO, sub_self, norm_zero])) hO h1.continuousOn continuousOn_const
  exact fun x hx => sub_eq_zero.1 (norm_eq_zero.1 (h2 hx))

/-- A uniform limit from estimates of the differences. -/
private theorem exists_tendstoUniformly_of_enorm_sub_le {Y W : Type*} [NormedAddCommGroup W]
    [CompleteSpace W] {u : ℕ → Y → W} {r : ℕ × ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ p y, ‖u p.1 y - u p.2 y‖ₑ ≤ r p) : ∃ v, TendstoUniformly u v atTop := by
  have h1 : UniformCauchySeqOn u atTop univ := Metric.uniformCauchySeqOn_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1
      (hr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
    refine ⟨N, fun p hp q hq y _ => ?_⟩
    rw [dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1
      ((ofReal_norm (u p y - u q y)).trans_lt ((h (p, q) y).trans_lt (hN p q hp hq)))
  choose v hv using fun y => cauchySeq_tendsto_of_complete (h1.cauchySeq (mem_univ y))
  exact ⟨v, tendstoUniformlyOn_univ.1 (h1.tendstoUniformlyOn_of_tendsto fun y _ => hv y)⟩

/-- A section of class `L²_m` is on each compact set equal to a uniform limit of smooth sections
with their covariant derivatives. -/
private theorem exists_tendstoUniformly (hf : F.MemLoc (1 + finrank ℝ E) f)
    (ha : F.IsLocalJet f a) {L : Set X} (hL : IsCompact L) :
    ∃ (w : ℕ → X → V) (v : X → V) (b : X → PiLp 2 fun _ : Fin n => V), (∀ k, F.IsSmooth (w k)) ∧
      TendstoUniformly w v atTop ∧ TendstoUniformly (fun k => F.gradient (w k)) b atTop ∧
      F.IsLocalJet v b ∧ ∀ᵐ x ∂T.volume, x ∈ L → f x = v x := by
  have := locallyCompactSpace_quotient I X
  have := FiniteDimensional.complete ℝ V
  obtain ⟨S, w, hS, hw, hwS, -, hcau, hlim⟩ := hf.exists_seq_cauchy hL
  obtain ⟨S', hS', hSS⟩ := exists_compact_superset hS
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_eLpNorm hS hSS 1
  have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hcau (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h1
  have h2 (p : ℕ × ℕ) (x : X) : F.orderSize 1 (fun y => w p.1 y - w p.2 y) x ≤
      C * eLpNorm (F.orderSize (1 + finrank ℝ E) fun y => w p.1 y - w p.2 y) 2 T.volume := by
    by_cases hx : x ∈ S
    · exact (hC _ ((hw p.1).sub (hw p.2)) x hx).trans
        (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
    · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport 1 fun h => hx
        ((tsupport_sub _ _).trans (union_subset (hwS _) (hwS _)) h)]
      exact zero_le
  obtain ⟨v, hv⟩ := exists_tendstoUniformly_of_enorm_sub_le h1 fun p x =>
    (F.enorm_le_orderSize 1 _ x).trans (h2 p x)
  obtain ⟨b, hb⟩ := exists_tendstoUniformly_of_enorm_sub_le (u := fun k => F.gradient (w k)) h1
    fun p x => by
      have h3 := F.gradient_add (((hw p.1).sub (hw p.2)).isDiffAt x) ((hw p.2).isDiffAt x)
      simp only [sub_add_cancel] at h3
      rw [h3, add_sub_cancel_right]
      exact le_add_self.trans (h2 p x)
  have hfin {K : Set X} (hK : IsCompact K) : IsFiniteMeasure (T.volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine ⟨w, v, b, hw, hv, hb, ⟨w, hw, fun K hK => ?_, fun i K hK => ?_⟩, ?_⟩
  · have := hfin hK
    exact convergesInMean_of_tendstoUniformly (fun k => (hw k).memLp_restrict 2 hK) hv
  · have := hfin hK
    exact convergesInMean_of_tendstoUniformly (fun k => (hw k).memLp_deriv_restrict 2 i hK)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i).uniformContinuous.comp_tendstoUniformly hb)
  · have := hfin hL
    have h3 (k : ℕ) := (hw k).memLp_restrict 2 hL
    exact (ae_restrict_iff' hL.measurableSet).1 (ae_eq_of_convergesInMean two_ne_zero two_ne_zero
      ⟨h3, ha.memLp hL, hlim⟩ (convergesInMean_of_tendstoUniformly h3 hv))

/-- **Sections of class `L²_m`** are uniform limits of smooth sections, with their covariant
derivatives, if `m` is greater than the dimension. -/
theorem exists_tendstoUniformlyOn (hf : F.MemLoc (1 + finrank ℝ E) f) (ha : F.IsLocalJet f a) :
    ∃ (v : X → V) (b : X → PiLp 2 fun _ : Fin n => V), f =ᵐ[T.volume] v ∧ a =ᵐ[T.volume] b ∧
      ∀ x, ∃ w : ℕ → X → V, (∀ k, F.IsSmooth (w k)) ∧ ∃ O ∈ 𝓝 x, TendstoUniformlyOn w v atTop O ∧
        TendstoUniformlyOn (fun k => F.gradient (w k)) b atTop O := by
  have := locallyCompactSpace_quotient I X
  have := sigmaCompactSpace_quotient I X
  let K : CompactExhaustion X := default
  choose w v b hw hv hb hj he using fun j => exists_tendstoUniformly hf ha (K.isCompact j)
  have he' (j : ℕ) := ae_eq_of_ae_eq ha (hj j) isOpen_interior
    ((he j).mono fun x hx h => hx (interior_subset h))
  have hN (x : X) : x ∈ interior (K (K.find x + 1)) := K.subset_interior_succ _ (K.mem_find x)
  have h1 (j : ℕ) : EqOn (v j) (fun x => v (K.find x + 1) x) (interior (K j)) := fun x hx =>
    eqOn_of_tendstoUniformly (hw _) (hw _) (hv _) (hv _) (isOpen_interior.inter isOpen_interior)
      (by filter_upwards [he j, he (K.find x + 1)] with y h h' hy using
        (h (interior_subset hy.1)).symm.trans (h' (interior_subset hy.2))) ⟨hx, hN x⟩
  have h2 (j : ℕ) : EqOn (b j) (fun x => b (K.find x + 1) x) (interior (K j)) := fun x hx =>
    eqOn_of_tendstoUniformly (G := F.forms) (fun k => MetricBundle.isSmooth_gradient (hw _ k))
      (fun k => MetricBundle.isSmooth_gradient (hw _ k)) (hb _) (hb _)
      (isOpen_interior.inter isOpen_interior)
      (by filter_upwards [he' j, he' (K.find x + 1)] with y h h' hy using
        (h hy.1).symm.trans (h' hy.2)) ⟨hx, hN x⟩
  refine ⟨_, _, (ae_all_iff.2 he).mono fun x hx => hx _ (interior_subset (hN x)),
    (ae_all_iff.2 he').mono fun x hx => hx _ (hN x), fun x => ⟨w (K.find x + 1), hw _, _,
      isOpen_interior.mem_nhds (hN x), ?_, ?_⟩⟩
  · exact (hv _).tendstoUniformlyOn.congr_right (h1 _)
  · exact (hb _).tendstoUniformlyOn.congr_right (h2 _)

end RefinedNotions
