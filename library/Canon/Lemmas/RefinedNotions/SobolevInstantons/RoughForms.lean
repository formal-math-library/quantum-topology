/-
One-forms of Sobolev class over the orbifold of a cobordism.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits
import Canon.Lemmas.RefinedNotions.SobolevInstantons.GaugeInCharts
import Canon.Lemmas.RefinedNotions.SobolevInstantons.SmoothLimits
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormFamilies

/-!
# One-forms of Sobolev class over the orbifold of a cobordism

The one-forms of class `L²₅` over a cobordism with data of singular instanton homology are defined
in the charts, by limits of smooth one-forms.  Over the orbifold they are of class `L²₅` too.

## Main results

* `RefinedNotions.isContinuousSection_read`: uniform limits of smooth one-forms.
* `RefinedNotions.tendsto_eLpNorm_read_sub`: Cauchy sequences in the charts and over the orbifold.
* `RefinedNotions.memLoc_read`: **the class of the one-forms over the orbifold.**
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory InstantonWeb
open FarTopology.Excision FarTopology.Excision.CobordismData
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace RefinedNotions

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄} [Nonempty L.Y] [Nonempty L'.Y]
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄} {hα : X.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : X.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (X.slices α β e).quaternions}
  {δ : ℝ} [LindelofSpace W] {u : FrameOneForm X.atlas} {v : ℕ → FrameOneForm X.atlas}

/-- **Uniform limits** of smooth one-forms in the charts are continuous sections. -/
theorem isContinuousSection_read
    (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    (hv : ∀ n, c.bundle.IsOneForm (v n)) (h : ∀ i, ∀ C ⊆ X.atlas.domain i, IsCompact C →
      TendstoUniformlyOn (fun n => v n i) (u i) atTop C) :
    IsContinuousSection m.bundle.forms (m.read u) := fun x => by
  obtain ⟨i, z, hz, rfl⟩ := X.atlas.exists_chart x
  obtain ⟨D, hD⟩ := (m.isReadAt_read hz).exists_orderSize_le
    (fun b => (m.isConnection_read b.2).1) 0
  obtain ⟨K, hK, hzK, hKi⟩ := exists_compact_subset (X.atlas.isOpen_domain i) hz
  refine ⟨fun n => m.read (v n), fun n => (m.isConnection_read (hv n)).1, _,
    (nhds_chart X.atlas i hz).symm ▸ image_mem_map (inter_mem (mem_interior_iff_mem_nhds.1 hzK) hD),
    UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (Metric.uniformCauchySeqOn_iff.2
      fun ε hε => ?_) fun y _ => tendsto_read m (fun i z hz =>
        (h i {z} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at rfl) y⟩
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (h i K hKi hK).uniformCauchySeqOn
    (ε / (D + 1)) (by positivity)
  refine ⟨N, fun k hk n hn => ?_⟩
  rintro _ ⟨y, ⟨hyK, hy⟩, rfl⟩
  have h1 : ‖m.read (v k - v n) (X.atlas.chart i y)‖ₑ ≤
      D * ‖iteratedFDeriv ℝ 0 ((v k - v n) i) y‖ₑ := by
    have h1 := hy ⟨v k - v n, (oneForms c.bundle).sub_mem (hv k) (hv n)⟩
    rwa [zero_add, Finset.sum_range_one] at h1
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  have h3 : m.read (v k - v n) = m.read (v k) - m.read (v n) := map_sub m.readMap _ _
  have h4 : ‖(v k - v n) i y‖ < ε / (D + 1) := (dist_eq_norm _ _).symm.trans_lt (hN k hk n hn y hyK)
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm,
    norm_iteratedFDeriv_zero, h3] at h2
  rw [lt_div_iff₀ (by positivity)] at h4
  rw [dist_eq_norm]
  refine h2.trans_lt ?_
  nlinarith [norm_nonneg ((v k - v n) i y)]

variable [MeasurableSpace W] [BorelSpace W]

/-- **Cauchy sequences in the charts** are Cauchy sequences over the orbifold. -/
theorem tendsto_eLpNorm_read_sub (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    (hv : ∀ n, c.bundle.IsOneForm (v n)) {k : ℕ} (h : TendsToIn X.leftEnd X.rightEnd 0 k v u) :
    Tendsto (fun p : ℕ × ℕ => eLpNorm (m.bundle.forms.orderSize k (m.read (v p.1) - m.read (v p.2)))
      2 m.frame.volume) atTop (𝓝 0) := by
  have h1 := ((m.isFamily_read hδ).tendsto_iff hδ k (l := atTop)
    (u := fun p : ℕ × ℕ => ⟨v p.1 - v p.2, (oneForms c.bundle).sub_mem (hv p.1) (hv p.2)⟩)
    (r := fun _ => 2) fun _ => one_lt_two).2 ⟨?_, ?_⟩
  · have h2 := ((ENNReal.continuous_rpow_const (y := 2⁻¹)).tendsto 0).comp h1
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun p => ?_
    have h3 : m.read (v p.1 - v p.2) = m.read (v p.1) - m.read (v p.2) := map_sub m.readMap _ _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ← h3]
    simp
  · have h2 := h.2.1
    simp only [SobolevLimits.normSq_zero] at h2
    exact h2
  · rw [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_one]
    have hS (C : Set (Coord 3)) : {z : Coord 4 | 2 ≤ (-1 : ℝ) * z 0 ∧ spacePart z ∈ C} =
        {z | z 0 ≤ -2 ∧ spacePart z ∈ C} := Set.ext fun z => by simp [le_neg]
    have h2 := h.2.2
    simp only [SobolevLimits.normSq_zero] at h2
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, hS]
    exact h2

/-- **The class of the one-forms** over the orbifold. -/
theorem memLoc_read (hδ : 0 ≤ δ) (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    (hu : u ∈ X.variations c 0) : m.bundle.forms.MemLoc 5 (m.read u) := by
  obtain ⟨v, hv, h⟩ := hu
  have hw (n : ℕ) := (m.isConnection_read (hv n).1).1
  have hcau := tendsto_eLpNorm_read_sub hδ m (fun n => (hv n).1) h
  have hlim (x : Bifold X.atlas) := tendsto_read m (fun i z _ => h.1 i z) x
  refine MetricBundle.memLoc_of_forall_exists_seq fun K hK => ?_
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (hcau.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨D, hD⟩ := (hw N).exists_orderSize_le_of_isCompact hK 5
  have : IsFiniteMeasure (m.frame.volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hN' : eLpNorm (m.bundle.forms.orderSize 5 (m.read (v N))) 2
      (m.frame.volume.restrict K) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (eLpNorm_mono_enorm_ae (g := fun _ => (D : ℝ≥0∞))
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hD)))
    rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := D))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  have hu : AEStronglyMeasurable (m.read u) (m.frame.volume.restrict K) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => ((hw n).memLp_restrict 2 hK).1)
      (ae_of_all _ hlim)
  have h0 : Tendsto (fun n => eLpNorm (m.read (v n) - m.read u) 2 (m.frame.volume.restrict K)) atTop
      (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (hcau.eventually (ge_mem_nhds hε))
    refine ⟨N, fun n hn => (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k => (((hw n).memLp_restrict 2 hK).sub ((hw k).memLp_restrict 2 hK)).1) _
        (ae_of_all _ fun x => tendsto_const_nhds.sub (hlim x))).trans
          (liminf_le_of_frequently_le' (Eventually.frequently ?_))⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_trans ?_ (hN n k hn hk))
    exact eLpNorm_mono_enorm fun x => m.bundle.forms.enorm_le_orderSize 5 _ x
  refine ⟨fun n => m.read (v (N + n)), 1 + (eLpNorm (m.bundle.forms.orderSize 5 (m.read (v N))) 2
    (m.frame.volume.restrict K)).toNNReal, fun n => hw _, fun n => ?_,
    fun n => (hw _).memLp_restrict 2 hK, ?_, ?_⟩
  · rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hN']
    have h1 := MetricBundle.orderSize_add_le 5 ((hw (N + n)).sub (hw N)) (hw N)
    simp only [sub_add_cancel] at h1
    refine (eLpNorm_mono_enorm h1).trans ((eLpNorm_add_le
      (MetricBundle.measurable_orderSize 5 ((hw _).sub (hw N))).aestronglyMeasurable
        (MetricBundle.measurable_orderSize 5 (hw N)).aestronglyMeasurable one_le_two).trans
          (add_le_add ?_ le_rfl))
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hN _ _ (Nat.le_add_right N n) le_rfl)
  · obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds zero_lt_one)).exists
    have h1 := ((hw n).memLp_restrict 2 hK).sub (f := m.read (v n)) (g := m.read (v n) - m.read u)
      ⟨((hw n).memLp_restrict 2 hK).1.sub hu, hn.trans ENNReal.one_lt_top⟩
    rwa [sub_sub_cancel] at h1
  · exact h0.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)

end RefinedNotions
