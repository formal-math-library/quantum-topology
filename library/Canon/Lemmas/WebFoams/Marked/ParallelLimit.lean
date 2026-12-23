/-
Limits of sections over orbifolds whose derivatives tend to zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalRellich

/-!
# Nearly parallel sections

If the covariant derivatives of a bounded sequence of sections tend to zero in square mean on
compact sets, then a part of the sequence tends to a parallel section at almost all points.  The
sections need only be defined near larger and larger compact sets.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_parallel_limit`
-/

open scoped Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {R : ℝ} {w : ℕ → M → V}

/-- Sections near larger and larger compact sets, cut off. -/
private theorem exists_cutoffs (hR : 0 ≤ R) (hw : ∀ K : Set M, IsCompact K → ∀ᶠ m in atTop,
    ∀ x ∈ K, F.IsSmoothAt (w m) x ∧ ‖w m x‖ ≤ R) : ∃ (φ : ℕ → ℕ) (f : ℕ → M → V), StrictMono φ ∧
      (∀ m, F.IsSmooth (f m)) ∧ (∀ m x, ‖f m x‖ ≤ R) ∧ ∀ K : Set M, IsCompact K →
        ∀ᶠ m in atTop, ∀ x ∈ K, f m =ᶠ[𝓝 x] w (φ m) := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I M
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  let K : CompactExhaustion M := default
  obtain ⟨φ, hφ, hφw⟩ := extraction_forall_of_eventually fun m => hw (K (m + 1)) (K.isCompact _)
  have hθ (m : ℕ) : ∃ θ : M → ℝ, IsSmoothFunction I θ ∧ tsupport θ ⊆ K (m + 1) ∧
      (∀ x ∈ K m, θ =ᶠ[𝓝 x] fun _ => 1) ∧ ∀ x, |θ x| ≤ 1 := by
    obtain ⟨θ, hθ, hθ1, hθ0, hθI⟩ := exists_isSmoothFunction_one_nhds I
      (K.isCompact m).isClosed (K.subset_interior_succ m)
    refine ⟨θ, hθ, closure_minimal (fun x hx => by_contra fun h => hx (hθ0 x h))
      (K.isCompact _).isClosed, fun x hx => hθ1.filter_mono (nhds_le_nhdsSet hx), fun x => ?_⟩
    exact abs_le.2 ⟨by linarith [(hθI x).1], (hθI x).2⟩
  choose θ hθs hθt hθ1 hθb using hθ
  refine ⟨φ, fun m x => θ m x • w (φ m) x, hφ, fun m => isSmooth_iff.2 fun x => ?_,
    fun m x => ?_, fun L hL => ?_⟩
  · by_cases hx : x ∈ tsupport (θ m)
    · exact (hφw m x (hθt m hx)).1.smul ((hθs m).isSmoothFunctionAt x)
    · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, Pi.zero_apply]
  · rw [norm_smul, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (θ m)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hθb m x)).trans (hφw m x (hθt m hx)).2
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_mul]
      exact hR
  · obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hL
    filter_upwards [eventually_ge_atTop j] with m hm x hx
    filter_upwards [hθ1 m x (K.subset hm (hj hx))] with y hy
    rw [hy, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Limits of sections on the whole orbifold. -/
private theorem exists_parallel_limit_of_isSmooth (hw : ∀ m, F.IsSmooth (w m))
    (hR : ∀ m x, ‖w m x‖ ≤ R) (h : ∀ i, ConvergesLocally 2 T.volume (fun m => F.deriv i (w m)) 0) :
    ∃ (φ : ℕ → ℕ) (v : M → V), StrictMono φ ∧ F.IsSmooth v ∧ F.gradient v = 0 ∧
      ∀ᵐ x ∂T.volume, Tendsto (fun k => w (φ k) x) atTop (𝓝 (v x)) := by
  have hg (K : Set M) (hK : IsCompact K) : ConvergesInMean 2 (T.volume.restrict K)
      (fun m x => (WithLp.toLp 2 fun i => F.deriv i (w m) x : PiLp 2 fun _ : Fin n => V)) 0 :=
    InstantonKnot.convergesInMean_piLp fun i => h i K hK
  obtain ⟨φ, f, hφ, hf, hae⟩ := exists_subseq_convergesLocally (fun m => (hw m).isLocalJet)
    fun K hK => by
      have : IsFiniteMeasure (T.volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      obtain ⟨C, hC⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp
        (hg K hK).2.2).bddAbove_range
      refine ⟨max (eLpNorm (fun _ : M => R) 2 (T.volume.restrict K)).toNNReal C, fun m => ⟨?_, ?_⟩⟩
      · refine (eLpNorm_mono_real (hR m)).trans ?_
        rw [← ENNReal.coe_toNNReal (memLp_const R).eLpNorm_ne_top]
        exact ENNReal.coe_le_coe.2 (le_max_left _ _)
      · have h1 := hC (mem_range_self m)
        rw [Function.comp_apply, sub_zero] at h1
        rw [← ENNReal.coe_toNNReal ((hg K hK).1 m).eLpNorm_ne_top]
        exact ENNReal.coe_le_coe.2 (h1.trans (le_max_right _ _))
  have h0 : F.IsLocalJet f 0 := .of_convergesLocally (fun k => (hw (φ k)).isLocalJet) hf
    fun i K hK => ⟨fun k => (h i K hK).1 (φ k), MemLp.zero, (h i K hK).2.2.comp hφ.tendsto_atTop⟩
  obtain ⟨v, hv, hfv, hv0⟩ := h0.exists_parallel
  exact ⟨φ, v, hφ, hv, hv0, by filter_upwards [hae, hfv] with x hx hx' using hx' ▸ hx⟩

/-- **Bounded sections whose derivatives tend to zero** have a parallel limit. -/
theorem exists_parallel_limit (hR : 0 ≤ R) (hw : ∀ K : Set M, IsCompact K → ∀ᶠ m in atTop,
      ∀ x ∈ K, F.IsSmoothAt (w m) x ∧ ‖w m x‖ ≤ R)
    (h : ∀ i, ∀ K : Set M, IsCompact K →
      Tendsto (fun m => eLpNorm (F.deriv i (w m)) 2 (T.volume.restrict K)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (v : M → V), StrictMono φ ∧ F.IsSmooth v ∧ F.gradient v = 0 ∧
      ∀ᵐ x ∂T.volume, Tendsto (fun k => w (φ k) x) atTop (𝓝 (v x)) := by
  obtain ⟨φ, f, hφ, hf, hfR, hfw⟩ := exists_cutoffs hR hw
  obtain ⟨ψ, v, hψ, hv, hv0, hae⟩ := exists_parallel_limit_of_isSmooth hf hfR fun i K hK => by
    refine ⟨fun m => ((isSmooth_gradient (hf m)).memLp_restrict 2 hK).eval_piLp i, MemLp.zero,
      ((h i K hK).comp hφ.tendsto_atTop).congr' ?_⟩
    filter_upwards [hfw K hK] with m hm
    refine eLpNorm_congr_ae ((ae_restrict_mem hK.measurableSet).mono fun x hx => ?_)
    rw [sub_zero, deriv_congr_of_eventuallyEq (hm x hx)]
  refine ⟨φ ∘ ψ, v, hφ.comp hψ, hv, hv0, hae.mono fun x hx => hx.congr' ?_⟩
  filter_upwards [hψ.tendsto_atTop.eventually (hfw {x} isCompact_singleton)] with k hk
  exact (hk x rfl).eq_of_nhds

end FurtherProofs.Orbifold.MetricBundle
