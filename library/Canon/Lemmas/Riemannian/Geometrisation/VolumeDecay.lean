/-
The normalised volume of a Ricci flow that exists for all time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone

/-!
# The decay of the normalised volume

With `R ≥ -n / (2 (t + d))` the normalised volume `V (t + d) ^ (-n/2)` of a Ricci flow does not
increase, and its rate of decrease is the integral of the defect `R + n / (2 (t + d)) ≥ 0`.  So
the defect vanishes in every smooth limit of the rescaled flows, where the rigidity
`Riemannian.hasConstantCurvature_of_scal_eq_riccati` then gives constant curvature.

* `Riemannian.IsRicciFlowOn.hasDerivAt_normalisedVolume`, `antitoneOn_normalisedVolume`;
* `LongTime.tendsto_sub_of_antitoneOn`: the decrease between two times tending to infinity tends
  to zero;
* `LongTime.eq_zero_of_tendsto_setIntegral`: a locally uniform limit of nonnegative functions
  whose integrals tend to zero vanishes.
-/

open Bundle Set Function MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace LongTime

/-- A nonnegative function that does not increase loses arbitrarily little between times that
tend to infinity. -/
theorem tendsto_sub_of_antitoneOn {f : ℝ → ℝ} {a : ℝ} (hf : AntitoneOn f (Ici a))
    (h0 : ∀ t ∈ Ici a, 0 ≤ f t) {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun i => f (p i) - f (q i)) l (𝓝 0) := by
  have hanti : Antitone fun t => f (max t a) := fun s t hst =>
    hf (mem_Ici.2 (le_max_right s a)) (mem_Ici.2 (le_max_right t a)) (max_le_max hst le_rfl)
  have hbdd : BddBelow (range fun t => f (max t a)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact h0 _ (mem_Ici.2 (le_max_right t a))⟩
  set L := ⨅ t, f (max t a)
  have hlim : Tendsto (fun t => f (max t a)) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hev : ∀ {r : ι → ℝ}, Tendsto r l atTop → Tendsto (fun i => f (r i)) l (𝓝 L) :=
    fun {r} hr => (hlim.comp hr).congr'
      ((hr.eventually (eventually_ge_atTop a)).mono fun i hi => by simp [max_eq_left hi])
  simpa using (hev hp).sub (hev hq)

/-- A limit, uniform on a compact set, of continuous nonnegative functions whose integrals over
the set tend to zero vanishes in its interior. -/
theorem eq_zero_of_tendsto_setIntegral {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {ι : Type*} {l : Filter ι} [l.NeBot] {h : ι → X → ℝ} {h₀ : X → ℝ}
    {K : Set X} (hK : IsCompact K) (hc : ∀ᶠ i in l, ContinuousOn (h i) K)
    (hu : TendstoUniformlyOn h h₀ l K) (hpos : ∀ᶠ i in l, ∀ x ∈ K, 0 ≤ h i x)
    (hint : Tendsto (fun i => ∫ x in K, h i x ∂μ) l (𝓝 0)) {x : X} (hx : x ∈ interior K) :
    h₀ x = 0 := by
  have hc₀ : ContinuousOn h₀ K := hu.continuousOn hc.frequently
  have hn₀ : ∀ z ∈ K, 0 ≤ h₀ z := fun z hz =>
    ge_of_tendsto (hu.tendsto_at hz) (hpos.mono fun i hi => hi z hz)
  have hi₀ : IntegrableOn h₀ K μ := hc₀.integrableOn_compact hK
  have hlim : Tendsto (fun i => ∫ z in K, h i z ∂μ) l (𝓝 (∫ z in K, h₀ z ∂μ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hμ : μ K < ⊤ := hK.measure_lt_top
    set δ := ε / (μ.real K + 1) with hδdef
    have hpos' : 0 < μ.real K + 1 := by positivity
    have hδ : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ, hc] with i hi hci
    rw [dist_eq_norm, ← integral_sub (hci.integrableOn_compact hK) hi₀]
    refine (norm_setIntegral_le_of_norm_le_const hμ (C := δ) fun z hz => ?_).trans_lt ?_
    · rw [← dist_eq_norm, dist_comm]
      exact (hi z hz).le
    · rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ hpos']
      nlinarith
  have hz : ∫ z in K, h₀ z ∂μ = 0 := tendsto_nhds_unique hlim hint
  by_contra hne
  have hlt : 0 < h₀ x := lt_of_le_of_ne (hn₀ x (interior_subset hx)) (Ne.symm hne)
  obtain ⟨U, hUo, hxU, hU⟩ : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, z ∈ K ∧ h₀ x / 2 < h₀ z := by
    have hev : ∀ᶠ z in 𝓝 x, z ∈ K ∧ h₀ x / 2 < h₀ z :=
      Filter.Eventually.and (mem_interior_iff_mem_nhds.1 hx)
        ((hc₀.continuousAt (mem_interior_iff_mem_nhds.1 hx)).eventually_const_lt
          (half_lt_self hlt))
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
    exact ⟨U, hUo, hxU, hU⟩
  have hUK : U ⊆ K := fun z hz => (hU z hz).1
  have hUfin : μ U ≠ ⊤ := ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have hUpos : 0 < μ.real U :=
    ENNReal.toReal_pos (hUo.measure_pos μ ⟨x, hxU⟩).ne' hUfin
  have h1 : h₀ x / 2 * μ.real U ≤ ∫ z in U, h₀ z ∂μ := by
    calc h₀ x / 2 * μ.real U = ∫ _ in U, h₀ x / 2 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const hUfin) (hi₀.mono_set hUK)
          hUo.measurableSet fun z hz => (hU z hz).2.le
  have h2 : ∫ z in U, h₀ z ∂μ ≤ ∫ z in K, h₀ z ∂μ :=
    setIntegral_mono_set hi₀
      ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hn₀))
      (Eventually.of_forall hUK)
  have h3 : 0 < h₀ x / 2 * μ.real U := mul_pos (half_pos hlt) hUpos
  linarith

end LongTime

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {a b d : ℝ}

/-- The normalised volume `V (t + d) ^ (-n/2)` changes at the rate given by the integral of the
defect `R + n / (2 (t + d))`, given the first variation of the volume. -/
theorem IsRicciFlowOn.hasDerivAt_normalisedVolume {t : ℝ} (htd : 0 < t + d)
    (hV : HasDerivAt (fun s => (Riemannian.volumeMeasure (g s)).real univ)
      (-∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) t) :
    HasDerivAt (fun s => (Riemannian.volumeMeasure (g s)).real univ * (s + d) ^ (-(n : ℝ) / 2))
      (-(∫ x, (Global.scal (g t) x + n / (2 * (t + d))) ∂(Riemannian.volumeMeasure (g t))) *
        (t + d) ^ (-(n : ℝ) / 2)) t := by
  have := isFiniteMeasure_volumeMeasure (g t)
  have hp : HasDerivAt (fun s => (s + d) ^ (-(n : ℝ) / 2))
      (-(n : ℝ) / 2 * (t + d) ^ (-(n : ℝ) / 2 - 1)) t := by
    simpa using ((hasDerivAt_id t).add_const d).rpow_const (p := -(n : ℝ) / 2) (Or.inl htd.ne')
  refine (hV.mul hp).congr_deriv ?_
  rw [integral_add (Global.integrable_of_continuous (g t) (Global.contMDiff_scal (g t)).continuous)
    (integrable_const _), integral_const, smul_eq_mul, Real.rpow_sub_one htd.ne']
  field_simp
  ring

/-- With `R ≥ -n / (2 (a + d))` at the initial time the normalised volume of a Ricci flow does not
increase, given the first variation of the volume. -/
theorem IsRicciFlowOn.antitoneOn_normalisedVolume (h : IsRicciFlowOn g (Icc a b)) (hn : 0 < n)
    (hd : 0 < a + d) (hVc : ContinuousOn (fun t => (Riemannian.volumeMeasure (g t)).real univ)
      (Icc a b))
    (hV : ∀ t ∈ Ioo a b, HasDerivAt (fun s => (Riemannian.volumeMeasure (g s)).real univ)
      (-∫ x, Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) t)
    (h0 : ∀ x, -(n : ℝ) / (2 * (a + d)) ≤ Global.scal (g a) x) :
    AntitoneOn (fun s => (Riemannian.volumeMeasure (g s)).real univ * (s + d) ^ (-(n : ℝ) / 2))
      (Icc a b) := by
  have hpos : ∀ t ∈ Icc a b, 0 < t + d := fun t ht => by linarith [ht.1]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (hVc.mul
    (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
      fun t ht => Or.inl (hpos t ht).ne')) (fun t ht => ?_) (fun t ht => ?_)
    (f' := fun t => -(∫ x, (Global.scal (g t) x + n / (2 * (t + d)))
      ∂(Riemannian.volumeMeasure (g t))) * (t + d) ^ (-(n : ℝ) / 2))
  · rw [interior_Icc] at ht
    exact (IsRicciFlowOn.hasDerivAt_normalisedVolume (hpos t (Ioo_subset_Icc_self ht))
      (hV t ht)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (integral_nonneg fun x => ?_))
      (Real.rpow_nonneg (hpos t (Ioo_subset_Icc_self ht)).le _)
    have := h.neg_div_le_scal hn hd h0 (Ioo_subset_Icc_self ht) x
    rw [neg_div] at this
    simp only [Pi.zero_apply]
    linarith

end Riemannian
