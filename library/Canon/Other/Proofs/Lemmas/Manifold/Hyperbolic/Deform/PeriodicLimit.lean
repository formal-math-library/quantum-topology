import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.InvariantOperator

/-!
# Periodisations converge with their test fields

Test fields with supports in one compact set that converge in the mean square have periodisations
that converge on a fundamental domain; the limit is recognised by its pairings with periodised
test fields, since these separate square integrable fields.

## Main results

* `Canon.IsTransport.eq_zero_of_forall_inner`
* `Canon.IsTransport.tendsto_toLp_periodise`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace Filter
open scoped ContDiff RealInnerProductSpace

namespace Canon

open UpperHalfSpace3 EquivariantForm

/-- The square of the `L²` seminorm is the integral of the square. -/
theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    (f : α → E) : eLpNorm f 2 μ ^ 2 = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  simp

/-- The square of the norm of a class is the integral of the square. -/
theorem enorm_toLp_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) : ‖hf.toLp‖ₑ ^ 2 = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  rw [Lp.enorm_toLp hf, eLpNorm_two_sq]

/-- The classes of functions converging in the mean square converge in pairing. -/
theorem tendsto_integral_inner {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {w : ℕ → α → E} {f b : α → E}
    (hw : ∀ n, MemLp (w n) 2 μ) (hf : MemLp f 2 μ) (hb : MemLp b 2 μ)
    (h : Tendsto (fun n => eLpNorm (w n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, ⟪w n a, b a⟫ ∂μ) atTop (𝓝 (∫ a, ⟪f a, b a⟫ ∂μ)) := by
  have hi : ∀ {a : α → E} (ha : MemLp a 2 μ), ∫ x, ⟪a x, b x⟫ ∂μ = ⟪ha.toLp, hb.toLp⟫ :=
    fun {a} ha => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
      rw [h1, h2]
  rw [funext fun n => hi (hw n), hi hf]
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hw f hf).2 h).inner tendsto_const_nhds

namespace IsTransport

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {Ω : Set UpperHalfSpace3}
  {R : Γ → Space → E →L[ℝ] E} (hR : IsTransport R)
  (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] in
/-- A square integrable function has a finite integral of its square. -/
theorem _root_.Canon.lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [← eLpNorm_two_sq]
  exact ENNReal.pow_lt_top hf.2

include hR hΩ in
/-- Periodised test fields separate square integrable fields on the domain. -/
theorem eq_zero_of_forall_inner (L : Lp E 2 (hyperbolicMeasure.restrict Ω))
    (h : ∀ (ξ : Space → E) (hξ : IsTest ξ), ⟪L, (hR.memLp_periodise hΩ hξ).toLp⟫ = 0) : L = 0 := by
  have hm := hR.aestronglyMeasurable_domainExtension hΩ (Lp.aestronglyMeasurable L)
  have hu := hR.isInvariantField_domainExtension (Ω := Ω) (fun p => L p)
  have hae := hR.domainExtension_ae_eq hΩ (fun p => L p)
  have hL : MemLp (fun p => domainExtension R Ω (fun p => L p) p.toEuclidean) 2
      (hyperbolicMeasure.restrict Ω) := (Lp.memLp L).ae_eq hae.symm
  have hLL : hL.toLp = L := Lp.ext (hL.coeFn_toLp.trans hae)
  have h0 := hR.ae_eq_zero_of_forall_integral_inner hΩ hu hm (lintegral_enorm_sq_lt_top hL)
    fun ξ hξ => by rw [← hR.inner_toLp_periodise hΩ hu hm hL hξ, hLL, h ξ hξ]
  refine Lp.ext ?_
  filter_upwards [h0, hae, Lp.coeFn_zero E 2 (hyperbolicMeasure.restrict Ω)] with p h1 h2 h3
  rw [h3, Pi.zero_apply, ← h2, h1]

include hR hΩ in
/-- The distance of periodisations is bounded by that of the test fields. -/
theorem enorm_toLp_periodise_sub_le {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf) :
    ∃ N : ℕ, ∀ (w w' : Space → E) (hw : IsTest w) (hw' : IsTest w'), tsupport w ⊆ K →
      tsupport w' ⊆ K →
      ‖(hR.memLp_periodise hΩ hw).toLp - (hR.memLp_periodise hΩ hw').toLp‖ₑ ^ 2 ≤
        N * eLpNorm (w - w') 2 halfMeasure ^ 2 := by
  obtain ⟨N, hN⟩ := hR.lintegral_periodise_le hΩ hK hKu
  refine ⟨N, fun w w' hw hw' hs hs' => ?_⟩
  have h0 : ∀ v ∉ K, w v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport fun h => hv (hs h)
  have h0' : ∀ v ∉ K, w' v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport fun h => hv (hs' h)
  have hsub : ∀ p : UpperHalfSpace3, periodise R w p.toEuclidean - periodise R w' p.toEuclidean =
      periodise R (w - w') p.toEuclidean := fun p => by
    have hv := toEuclidean_mem_upperHalf p
    have hfin := finite_chartMap_mem (Γ := Γ) (isCompact_singleton (x := p.toEuclidean))
      (singleton_subset_iff.2 hv) hK hKu
    have hmem : ∀ γ : Γ, chartMap γ.1 p.toEuclidean ∈ K → γ ∈ hfin.toFinset := fun γ hγ =>
      hfin.mem_toFinset.2 ⟨_, rfl, hγ⟩
    rw [periodise_eq_sum h0 hv hmem, periodise_eq_sum h0' hv hmem, periodise_eq_sum
      (f := w - w') (fun v hv => by simp [h0 v hv, h0' v hv]) hv hmem, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun γ _ => (map_sub _ _ _).symm
  rw [← MemLp.toLp_sub, enorm_toLp_sq, eLpNorm_two_sq]
  refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (hN (w - w')
    (fun v hv => by simp [h0 v hv, h0' v hv]) (hw.contDiff.continuous.sub
      hw'.contDiff.continuous).aestronglyMeasurable)
  rw [Pi.sub_apply, hsub]

include hR hΩ in
/-- Periodisations of test fields that converge in the mean square converge to the field with the
limit of their pairings. -/
theorem tendsto_toLp_periodise {K : Set Space} (hK : IsCompact K) (hKu : K ⊆ upperHalf)
    {w : ℕ → Space → E} (hw : ∀ n, IsTest (w n)) (hwK : ∀ n, tsupport (w n) ⊆ K) {f : Space → E}
    (hf : AEStronglyMeasurable f halfMeasure)
    (h : Tendsto (fun n => eLpNorm (w n - f) 2 halfMeasure) atTop (𝓝 0))
    {g : Lp E 2 (hyperbolicMeasure.restrict Ω)}
    (hg : ∀ (ξ : Space → E) (hξ : IsTest ξ), Tendsto (fun n => ∫ v, ⟪w n v, periodise R ξ v⟫
      ∂halfMeasure) atTop (𝓝 ⟪g, (hR.memLp_periodise hΩ hξ).toLp⟫)) :
    Tendsto (fun n => (hR.memLp_periodise hΩ (hw n)).toLp) atTop (𝓝 g) := by
  obtain ⟨N, hN⟩ := hR.enorm_toLp_periodise_sub_le hΩ hK hKu
  set P := fun n => (hR.memLp_periodise hΩ (hw n)).toLp with hP
  have hC : CauchySeq P := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ (N : ℝ) * (2 * δ) ^ 2 < ε ^ 2 := by
      refine ⟨ε / (2 * (N + 1)), by positivity, ?_⟩
      rw [show (2 : ℝ) * (ε / (2 * (N + 1))) = ε / (N + 1) by field_simp, div_pow,
        mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg (N : ℝ), (Nat.cast_nonneg N : (0 : ℝ) ≤ N), pow_pos hε 2]
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      ((ENNReal.tendsto_nhds_zero.1 h) _ (ENNReal.ofReal_pos.2 hδ))
    refine ⟨n₀, fun a ha b hb => ?_⟩
    have hm : ∀ n, AEStronglyMeasurable (w n - f) halfMeasure := fun n =>
      (hw n).contDiff.continuous.aestronglyMeasurable.sub hf
    have hab : eLpNorm (w a - w b) 2 halfMeasure ≤ ENNReal.ofReal (2 * δ) := by
      rw [← sub_sub_sub_cancel_right (w a) (w b) f]
      refine (eLpNorm_sub_le (hm a) (hm b) one_le_two).trans ?_
      rw [two_mul, ENNReal.ofReal_add hδ.le hδ.le]
      exact add_le_add (hn₀ a ha) (hn₀ b hb)
    have hle := (hN _ _ (hw a) (hw b) (hwK a) (hwK b)).trans
      (mul_le_mul_right (pow_le_pow_left' hab 2) _)
    rw [← ENNReal.ofReal_pow (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    rw [dist_eq_norm]
    exact abs_lt_of_sq_lt_sq' (hle.trans_lt hδε) hε.le |>.2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  suffices L = g from this ▸ hL
  refine sub_eq_zero.1 (hR.eq_zero_of_forall_inner hΩ _ fun ξ hξ => ?_)
  rw [inner_sub_left, sub_eq_zero]
  refine tendsto_nhds_unique (hL.inner tendsto_const_nhds) ((hg ξ hξ).congr fun n => ?_)
  have hξ0 : ∀ v ∉ tsupport ξ, ξ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  have hPξ := hR.contDiffOn_periodise hξ.hasCompactSupport hξ.tsupport_subset hξ0
    hξ.contDiff.contDiffOn
  have hmeas : AEStronglyMeasurable (periodise R ξ) halfMeasure := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_upperHalf]
    exact hPξ.continuousOn.aestronglyMeasurable isOpen_upperHalf.measurableSet
  have hu := hR.isInvariantField_periodise hξ.hasCompactSupport hξ.tsupport_subset hξ0
  have := hR.inner_toLp_periodise hΩ hu hmeas (hR.memLp_periodise hΩ hξ) (hw n)
  rw [real_inner_comm]
  exact ((integral_congr_ae (ae_of_all _ fun v => real_inner_comm _ _)).trans this.symm)

end IsTransport

end Canon

end
