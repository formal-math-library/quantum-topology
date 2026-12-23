/-
Where the energy of a sequence concentrates.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences

/-!
# Concentration of the energy

A sequence of measures with bounded mass has a subsequence for which only boundedly many points
keep at least the mass `ε` in each of their neighbourhoods: along a subsequence the masses of the
sets of a countable basis converge, and disjoint basic neighbourhoods of the points add up.

For densities `u n ≥ 0` on `ℝ × M` with energy at most `E` on each slab of unit length this gives
in each slab at most `E / ε` bad times and bad points.  Near any other time a slab, and near any
other point a product of an interval and a neighbourhood, has energy at most `ε` for large `n`.

## Main definitions

* `FarTopology.InstantonClosed.concentrationSet`: where the mass stays at least `ε`.
* `FarTopology.InstantonClosed.energyMeasure`: the measure with a given density on `ℝ × M`.

## Main results

* `FarTopology.InstantonClosed.exists_finite_concentrationSet`: finiteness along a subsequence.
* `FarTopology.InstantonClosed.exists_concentration`: bad times and bad points of densities.
* `FarTopology.InstantonClosed.exists_radius_of_disjoint_concentrationSet`: one radius on a
  compact set of good points.
-/

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

noncomputable section

namespace FarTopology.InstantonClosed

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The points that keep at least the mass `ε` in each neighbourhood, infinitely often. -/
def concentrationSet (μ : ℕ → Measure X) (ε : ℝ≥0∞) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, ε ≤ μ n U}

variable {μ : ℕ → Measure X} {ε : ℝ≥0∞}

/-- Off the concentration set some neighbourhood has little mass for large `n`. -/
theorem notMem_concentrationSet {x : X} :
    x ∉ concentrationSet μ ε ↔ ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, μ n U < ε := by
  simp [concentrationSet]

/-- The concentration set is closed. -/
theorem isClosed_concentrationSet : IsClosed (concentrationSet μ ε) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨U, hU, hsmall⟩ := notMem_concentrationSet.1 hx
  refine mem_of_superset (eventually_mem_nhds_iff.2 hU) fun y hy => ?_
  exact notMem_concentrationSet.2 ⟨U, hy, hsmall⟩

/-- A subsequence concentrates at no further point. -/
theorem concentrationSet_comp_subset {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    concentrationSet (fun n => μ (φ n)) ε ⊆ concentrationSet μ ε :=
  fun _ hx U hU => hφ.tendsto_atTop.frequently (hx U hU)

/-- **Finitely many concentration points.**  Along a subsequence, an open set of eventual mass at most
`E` holds at most `E / ε` of them. -/
theorem exists_finite_concentrationSet [SecondCountableTopology X] [T2Space X]
    [OpensMeasurableSpace X] (μ : ℕ → Measure X) (hε : ε ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (W : Set X) (E : ℝ≥0∞), IsOpen W → E ≠ ⊤ →
      (∀ᶠ n in atTop, μ n W ≤ E) → (concentrationSet (fun n => μ (φ n)) ε ∩ W).Finite ∧
        ((concentrationSet (fun n => μ (φ n)) ε ∩ W).ncard : ℝ≥0∞) * ε ≤ E := by
  classical
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  obtain ⟨m, φ, hφ, hm⟩ :=
    SeqCompactSpace.tendsto_subseq fun (n : ℕ) (B : countableBasis X) => μ n B
  refine ⟨φ, hφ, fun W E hW hE hmass => ?_⟩
  have hlim := fun B => (tendsto_pi_nhds.1 hm) B
  have hbound : ∀ F : Finset X, ↑F ⊆ concentrationSet (fun n => μ (φ n)) ε ∩ W →
      (F.card : ℝ≥0∞) * ε ≤ E := by
    intro F hF
    obtain ⟨U, hU, hdisj⟩ := F.finite_toSet.t2_separation
    choose B hB hxB hBU using fun x : F => (isBasis_countableBasis X).exists_subset_of_mem_open
      (mem_inter (hU x).1 (hF x.2).2) ((hU x).2.inter hW)
    have hle : ∀ x : F, ε ≤ m ⟨B x, hB x⟩ := fun x => by
      by_contra h
      exact notMem_concentrationSet.2 ⟨B x, (isOpen_of_mem_countableBasis (hB x)).mem_nhds (hxB x),
        (hlim ⟨B x, hB x⟩).eventually_lt_const (not_le.1 h)⟩ (hF x.2).1
    have hsum : ∑ x : F, m ⟨B x, hB x⟩ ≤ E := by
      refine le_of_tendsto (tendsto_finsetSum _ fun x _ => hlim ⟨B x, hB x⟩)
        ((hφ.tendsto_atTop.eventually hmass).mono fun n hn => ?_)
      simp only [Function.comp_apply]
      rw [← measure_biUnion_finset (fun x _ y _ hxy => (hdisj x.2 y.2
        (fun h => hxy (Subtype.ext h))).mono ((hBU x).trans inter_subset_left)
          ((hBU y).trans inter_subset_left))
        fun x _ => (isOpen_of_mem_countableBasis (hB x)).measurableSet]
      exact (measure_mono (iUnion₂_subset fun x _ => (hBU x).trans inter_subset_right)).trans hn
    calc (F.card : ℝ≥0∞) * ε = ∑ _x : F, ε := by simp
      _ ≤ ∑ x : F, m ⟨B x, hB x⟩ := Finset.sum_le_sum fun x _ => hle x
      _ ≤ E := hsum
  have hfin : (concentrationSet (fun n => μ (φ n)) ε ∩ W).Finite := by
    by_contra hinf
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hε hE
    obtain ⟨F, hF, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf k
    exact not_le.2 hk (hbound F hF)
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card _ hfin]
  exact hbound _ (by simp)

/-- On a compact set off the concentration set one radius has little mass for large `n`. -/
theorem exists_radius_of_disjoint_concentrationSet {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : ℕ → Measure X} {ε : ℝ≥0∞} {K : Set X} (hK : IsCompact K)
    (hd : Disjoint K (concentrationSet μ ε)) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ x ∈ K, μ n (Metric.ball x r) < ε := by
  choose U hU hsmall using fun x : K =>
    notMem_concentrationSet.1 (disjoint_left.1 hd x.2)
  obtain ⟨t, hKt⟩ := hK.elim_finite_subcover (fun x : K => interior (U x))
    (fun x => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hx⟩)⟩
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x : {x // x ∈ t} => interior (U x.1)) (fun _ => isOpen_interior) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  refine ⟨r, hr, (Finset.eventually_all t).2 (fun x _ => hsmall x) |>.mono fun n hn x hx => ?_⟩
  obtain ⟨y, hy⟩ := hball x hx
  exact (measure_mono (hy.trans interior_subset)).trans_lt (hn y.1 y.2)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- The measure on `ℝ × M` with density `u`. -/
def energyMeasure (ν : Measure M) (u : ℝ → M → ℝ) : Measure (ℝ × M) :=
  ((volume : Measure ℝ).prod ν).withDensity fun p => ENNReal.ofReal (u p.1 p.2)

variable [CompactSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M] {ν : Measure M}
  [IsFiniteMeasure ν] {u : ℝ → M → ℝ}

/-- The mass of a product of an interval and a set is the iterated integral of the density. -/
theorem energyMeasure_Ioo_prod (hu : Continuous fun p : ℝ × M => u p.1 p.2)
    (hpos : ∀ t x, 0 ≤ u t x) {a b : ℝ} (hab : a ≤ b) {U : Set M} (hU : MeasurableSet U) :
    energyMeasure ν u (Ioo a b ×ˢ U) = ENNReal.ofReal (∫ s in a..b, ∫ y in U, u s y ∂ν) := by
  have hfin : (volume.restrict (Ioo a b) : Measure ℝ) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) := ⟨lt_top_iff_ne_top.2 hfin⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    isCompact_univ).exists_bound_of_continuousOn hu.continuousOn
  have hint : Integrable (fun p : ℝ × M => u p.1 p.2)
      ((volume.restrict (Ioo a b)).prod (ν.restrict U)) := by
    refine Integrable.of_bound hu.aestronglyMeasurable C ?_
    rw [Measure.prod_restrict]
    exact (ae_restrict_iff' (measurableSet_Ioo.prod hU)).2 (Eventually.of_forall fun p hp =>
      hC p ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)
  rw [energyMeasure, withDensity_apply _ (measurableSet_Ioo.prod hU), ← Measure.prod_restrict,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun p => hpos _ _),
    integral_prod _ hint, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

variable [T2Space M]

/-- **Bad times and bad points.**  Densities with energy at most `E` on each slab of unit length
have a subsequence with at most `E / ε` bad times and as many bad points in each slab; at every
other time and point the energy nearby is at most `ε` for large `n`. -/
theorem exists_concentration {u : ℕ → ℝ → M → ℝ}
    (hu : ∀ n, Continuous fun p : ℝ × M => u n p.1 p.2) (hpos : ∀ n t x, 0 ≤ u n t x) {E ε : ℝ}
    (hε : 0 < ε) (hE : ∀ n t, ∫ s in t..(t + 1), ∫ y, u n s y ∂ν ≤ E) :
    ∃ (φ : ℕ → ℕ) (T : Set ℝ) (S : Set (ℝ × M)), StrictMono φ ∧ IsClosed T ∧ IsClosed S ∧
      (∀ t, (T ∩ Ioo t (t + 1)).Finite ∧ (T ∩ Ioo t (t + 1)).ncard * ε ≤ E) ∧
      (∀ t, (S ∩ Ioo t (t + 1) ×ˢ univ).Finite ∧ (S ∩ Ioo t (t + 1) ×ˢ univ).ncard * ε ≤ E) ∧
      (∀ p ∈ S, p.1 ∈ T) ∧
      (∀ a b, Disjoint (Icc a b) T → ∃ r > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
        ∫ s in (t - r)..(t + r), ∫ y, u (φ n) s y ∂ν ≤ ε) ∧
      ∀ p, p ∉ S → ∃ r > 0, ∃ U ∈ 𝓝 p.2, IsOpen U ∧ ∀ᶠ n in atTop,
        ∫ s in (p.1 - r)..(p.1 + r), ∫ y in U, u (φ n) s y ∂ν ≤ ε := by
  set μ := fun n => energyMeasure ν (u n)
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hE0 : 0 ≤ E := (intervalIntegral.integral_nonneg (by linarith) fun s _ =>
    integral_nonneg fun x => hpos 0 s x).trans (hE 0 0)
  have hslab : ∀ n t, μ n (Ioo t (t + 1) ×ˢ univ) ≤ ENNReal.ofReal E := fun n t => by
    rw [energyMeasure_Ioo_prod (hu n) (hpos n) (by linarith) MeasurableSet.univ]
    simp only [setIntegral_univ]
    exact ENNReal.ofReal_le_ofReal (hE n t)
  have hmap : ∀ n (A : Set ℝ), MeasurableSet A →
      (μ n).map Prod.fst A = μ n (A ×ˢ univ) := fun n A hA => by
    rw [Measure.map_apply measurable_fst hA, prod_univ]
  have hcount : ∀ {k : ℕ}, (k : ℝ≥0∞) * ENNReal.ofReal ε ≤ ENNReal.ofReal E → k * ε ≤ E :=
    fun {k} h => by
      rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff hE0] at h
  obtain ⟨φ₁, hφ₁, hT⟩ := exists_finite_concentrationSet (fun n => (μ n).map Prod.fst) hε'
  obtain ⟨φ₂, hφ₂, hS⟩ := exists_finite_concentrationSet (fun n => μ (φ₁ n)) hε'
  have hsub := concentrationSet_comp_subset (μ := fun n => (μ (φ₁ n)).map Prod.fst)
    (ε := ENNReal.ofReal ε) hφ₂
  refine ⟨φ₁ ∘ φ₂, concentrationSet (fun n => (μ (φ₁ (φ₂ n))).map Prod.fst) (ENNReal.ofReal ε),
    concentrationSet (fun n => μ (φ₁ (φ₂ n))) (ENNReal.ofReal ε), hφ₁.comp hφ₂,
    isClosed_concentrationSet, isClosed_concentrationSet, fun t => ?_, fun t => ?_,
    fun p hp A hA => ?_, fun a b hd => ?_, fun p hp => ?_⟩
  · obtain ⟨hfin, hcard⟩ := hT (Ioo t (t + 1)) _ isOpen_Ioo ENNReal.ofReal_ne_top
      (.of_forall fun n => (hmap n _ measurableSet_Ioo).le.trans (hslab _ t))
    have hss := inter_subset_inter_left (Ioo t (t + 1)) hsub
    exact ⟨hfin.subset hss, hcount (le_trans (by gcongr) hcard)⟩
  · obtain ⟨hfin, hcard⟩ := hS (Ioo t (t + 1) ×ˢ univ) _ (isOpen_Ioo.prod isOpen_univ)
      ENNReal.ofReal_ne_top (.of_forall fun n => hslab _ t)
    exact ⟨hfin, hcount hcard⟩
  · refine (hp (Prod.fst ⁻¹' A) (continuous_fst.continuousAt.preimage_mem_nhds hA)).mono
      fun n hn => hn.trans ?_
    exact Measure.le_map_apply measurable_fst.aemeasurable _
  · obtain ⟨r, hr, hev⟩ := exists_radius_of_disjoint_concentrationSet isCompact_Icc hd
    refine ⟨r, hr, hev.mono fun n hn t ht => ?_⟩
    have h := hn t ht
    rw [Real.ball_eq_Ioo, hmap _ _ measurableSet_Ioo,
      energyMeasure_Ioo_prod (hu _) (hpos _) (by linarith) MeasurableSet.univ,
      ENNReal.ofReal_lt_ofReal_iff hε] at h
    simpa only [setIntegral_univ, Function.comp_apply] using h.le
  · obtain ⟨W, hW, hev⟩ := notMem_concentrationSet.1 hp
    rw [nhds_prod_eq] at hW
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_prod_iff.1 hW
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 hA
    refine ⟨r, hr, interior V, interior_mem_nhds.2 hV, isOpen_interior, hev.mono fun n hn => ?_⟩
    have h := (measure_mono ((Set.prod_mono hrA interior_subset).trans hAV)).trans_lt hn
    rw [Real.ball_eq_Ioo, energyMeasure_Ioo_prod (hu _) (hpos _) (by linarith)
      isOpen_interior.measurableSet, ENNReal.ofReal_lt_ofReal_iff hε] at h
    exact h.le

end FarTopology.InstantonClosed
