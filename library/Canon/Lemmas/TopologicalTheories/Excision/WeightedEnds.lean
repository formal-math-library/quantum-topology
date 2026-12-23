/-
Members of the weighted Sobolev spaces of a cobordism over its ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits

/-!
# The weighted Sobolev spaces over the ends

A section with compact support vanishes far out on the ends of a cobordism.  So the members of the
weighted Sobolev spaces are square integrable, with the weight, over the half cylinders on the
compact parts of the charts of the ends.  In particular one that does not depend on the time far
out on an end, and is not zero there, belongs to the weights of one sign only: to positive ones at
the first end and to negative ones at the second.

## Main results

* `FarTopology.Excision.lintegral_lt_top_of_tendsToIn`: square integrability over the ends.
* `FarTopology.Excision.weight_of_tendsToIn`: sections that do not depend on the time.
* `FarTopology.Excision.CobordismData.weight_of_mem_variations`,
  `FarTopology.Excision.CobordismData.weight_of_mem_values`: the same for the spaces of a cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open InstantonFloer.Admissible (timeCut_eq_zero)

noncomputable section

namespace FarTopology.Excision

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ε : ℝ}

/-- The square mean with the weight is the norm of order zero. -/
theorem normSq_order_zero (ε : ℝ) (C : Set (Coord 4)) (v : Coord 4 → F) :
    normSq ε 0 C v = ∫⁻ z in C, ‖Real.exp (ε * z 0) • v z‖ₑ ^ 2 := by
  simp only [normSq, zero_add, Finset.range_one, Finset.sum_singleton, ← ofReal_norm,
    norm_iteratedFDeriv_zero]

/-- A limit of sections that vanish off compact sets is square integrable with the weight. -/
theorem lintegral_lt_top_of_tendsto {Ω H : Set (Coord 4)} (hΩ : IsOpen Ω) (hH : IsClosed H)
    (h : H ⊆ Ω) {k : ℕ} {φ : ℕ → Coord 4 → F} {u : Coord 4 → F} (hφ : ∀ n, ContDiffOn ℝ ∞ (φ n) Ω)
    (hs : ∀ n, ∃ K : Set (Coord 4), IsCompact K ∧ ∀ z ∈ H, z ∉ K → φ n z = 0)
    (hu : ∀ z, Tendsto (fun n => φ n z) atTop (𝓝 (u z)))
    (hc : Tendsto (fun n : ℕ × ℕ => normSq ε k H (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    ∫⁻ z in H, ‖Real.exp (ε * z 0) • u z‖ₑ ^ 2 < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 (hc.eventually_lt_const one_pos)
  have hm := hH.measurableSet
  have h0 : normSq ε 0 H (φ N) < ⊤ := by
    obtain ⟨K, hK, hK0⟩ := hs N
    have hHK : IsCompact (H ∩ K) := hK.inter_left hH
    obtain ⟨c, hb⟩ := hHK.exists_bound_of_continuousOn
      ((contDiffOn_weight ε (hφ N)).continuousOn.mono (inter_subset_left.trans h))
    rw [normSq_order_zero]
    calc _ ≤ ∫⁻ z in H, (H ∩ K).indicator (fun _ => ENNReal.ofReal c ^ 2) z :=
          setLIntegral_mono' hm fun z hz => by
            by_cases hzK : z ∈ K
            · rw [indicator_of_mem (show z ∈ H ∩ K from ⟨hz, hzK⟩), ← ofReal_norm]
              exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hb z ⟨hz, hzK⟩)) 2
            · simp [hK0 z hz hzK]
      _ ≤ ∫⁻ z, (H ∩ K).indicator (fun _ => ENNReal.ofReal c ^ 2) z := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal c ^ 2 * volume (H ∩ K) := lintegral_indicator_const hHK.measurableSet _
      _ < ⊤ := ENNReal.mul_lt_top (by finiteness) hHK.measure_lt_top
  have h1 : ∀ m ≥ N, normSq ε 0 H (φ m) ≤ 4 * (1 + normSq ε 0 H (φ N)) := fun m hm' => by
    rw [← sub_add_cancel (φ m) (φ N)]
    refine (normSq_add_le hΩ h hm ε 0 ((hφ m).sub (hφ N)) (hφ N)).trans ?_
    gcongr
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans (hN m hm' N le_rfl).le
  refine lt_of_le_of_lt ?_ (by finiteness : 4 * (1 + normSq ε 0 H (φ N)) < ⊤)
  calc _ = ∫⁻ z in H, liminf (fun m => ‖Real.exp (ε * z 0) • φ m z‖ₑ ^ 2) atTop := by
        refine setLIntegral_congr_fun hm fun z _ => ?_
        exact (((ENNReal.continuous_pow 2).tendsto _).comp
          ((continuous_enorm.tendsto _).comp ((hu z).const_smul _))).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ z in H, ‖Real.exp (ε * z 0) • φ m z‖ₑ ^ 2) atTop :=
        lintegral_liminf_le' fun m => by
          have h3 := ((contDiffOn_weight ε (hφ m)).continuousOn.mono h).norm.aemeasurable hm
            (μ := volume)
          simpa only [enorm_norm] using h3.enorm.pow_const 2
    _ ≤ _ := liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono fun m hm' => by
        rw [← normSq_order_zero]
        exact h1 m hm').frequently

/-- The points with bounded time over a compact set form a compact set. -/
theorem isCompact_boundedTime (r : ℝ) {C : Set (Coord 3)} (hC : IsCompact C) :
    IsCompact {z : Coord 4 | |z 0| ≤ r ∧ spacePart z ∈ C} := by
  have h : Continuous fun p : ℝ × Coord 3 => timeCons p.1 p.2 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      cases k using Fin.cases <;> simp <;> fun_prop)
  refine (((isCompact_Icc (a := -r) (b := r)).prod hC).image h).of_isClosed_subset ?_
    fun z hz => ⟨(z 0, spacePart z), ⟨abs_le.1 hz.1, hz.2⟩, timeCons_spacePart z⟩
  exact (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs
    continuous_const).inter (hC.isClosed.preimage timeSpaceCLM.continuous.snd)

/-- A square integrable section that does not depend on the time far out, and is not zero there,
has a weight that decays at some time. -/
theorem exists_weight_neg {T : Set ℝ} (hT : MeasurableSet T) (hV : volume T = ⊤)
    {D : Set (Coord 3)} (hD : IsOpen D) {v : Coord 4 → F}
    (hv : ContinuousOn v {z | z 0 ∈ T ∧ spacePart z ∈ D}) {w : Coord 3 → F}
    (h : ∀ t ∈ T, ∀ y ∈ D, v (timeCons t y) = w y) {x : Coord 3} (hx : x ∈ D) (hx0 : w x ≠ 0)
    (hl : ∀ C ⊆ D, IsCompact C → ∫⁻ z in {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ C},
      ‖Real.exp (ε * z 0) • v z‖ₑ ^ 2 < ⊤) : ∃ t ∈ T, ε * t < 0 := by
  by_contra! hε
  obtain ⟨t₀, h₀⟩ : T.Nonempty := nonempty_iff_ne_empty.2 fun h => by simp [h] at hV
  have hcons : Continuous (timeCons t₀) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      cases k using Fin.cases <;> simp <;> fun_prop)
  have hw : ContinuousOn w D := (hv.comp hcons.continuousOn fun y hy =>
    ⟨h₀, by rwa [spacePart_timeCons]⟩).congr fun y hy => (h _ h₀ y hy).symm
  obtain ⟨c, hc, hb⟩ : ∃ c > 0, ∀ᶠ y in 𝓝 x, y ∈ D ∧ c ≤ ‖w y‖ :=
    ⟨‖w x‖ / 2, half_pos (norm_pos_iff.2 hx0), (hD.eventually_mem hx).and
      (((hw.continuousAt (hD.mem_nhds hx)).norm.eventually_const_le
        (half_lt_self (norm_pos_iff.2 hx0))))⟩
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hb
  have hC : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
  refine (hl _ (fun y hy => (hb hy).1) hC).not_ge ?_
  have hm := hT.prod hC.measurableSet
  have hV' : volume {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ Metric.closedBall x r} = ⊤ := by
    refine (measurePreserving_timeSpace.measure_preimage hm.nullMeasurableSet).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, hV, ENNReal.top_mul]
    exact (Metric.measure_closedBall_pos volume _ hr).ne'
  calc (⊤ : ENNReal) = ∫⁻ _ in {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ Metric.closedBall x r},
        ENNReal.ofReal c ^ 2 := by
        rw [setLIntegral_const, hV', ENNReal.mul_top]
        exact pow_ne_zero 2 (ENNReal.ofReal_pos.2 hc).ne'
    _ ≤ _ := setLIntegral_mono' (measurePreserving_timeSpace.measurable hm) fun z hz => by
        have h1 := hb hz.2
        rw [← ofReal_norm, ← timeCons_spacePart z, h _ hz.1 _ h1.1, norm_smul, Real.norm_eq_abs,
          Real.abs_exp]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h1.2.trans
          (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (hε _ hz.1))))) 2

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {g : BifoldMetric A} {S : Set M} {S' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W} {k : ℕ}
  {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)}
  (hE : CobordismData.IsEndPair collar collar')
include hE

omit [NormedSpace ℝ F] in
/-- A section with compact support vanishes far out on the two ends. -/
theorem IsCompactlySupported.exists_time {v : A.Index → Coord 4 → F} (hv : IsCompactlySupported v) :
    ∃ r : ℝ, (∀ i, ∀ z ∈ A.domain (e.index i), r ≤ |z 0| → v (e.index i) z = 0) ∧
      ∀ i, ∀ z ∈ A.domain (e'.index i), r ≤ |z 0| → v (e'.index i) z = 0 := by
  obtain ⟨K, hK, h⟩ := hv
  obtain ⟨n, hn⟩ := (eventually_endCut_eq_one hE e.injOn e'.injOn hK).exists
  have hn0 : (0 : ℝ) < n + 2 := by positivity
  refine ⟨2 * (n + 2), fun i z hz hr => h _ z hz fun hzK => ?_,
    fun i z hz hr => h _ z hz fun hzK => ?_⟩
  · have h1 := e.chart_eq hz
    have h2 := hn _ hzK
    rw [h1.2, endCut_left hE e.injOn h1.1, timeCut_eq_zero] at h2
    · exact zero_ne_one h2
    · rwa [abs_div, abs_of_pos hn0, le_div_iff₀ hn0]
  · have h1 := e'.chart_eq hz
    have h2 := hn _ hzK
    rw [h1.2, endCut_right hE e'.injOn h1.1, timeCut_eq_zero] at h2
    · exact zero_ne_one h2
    · rwa [abs_div, abs_of_pos hn0, le_div_iff₀ hn0]

variable {φ : ℕ → A.Index → Coord 4 → F} {u : A.Index → Coord 4 → F}
  (hφ : ∀ n i, ContDiffOn ℝ ∞ (φ n i) (A.domain i)) (hs : ∀ n, IsCompactlySupported (φ n))
  (h : TendsToIn e e' ε k φ u)
include hφ hs h

/-- A limit of sections with compact support is square integrable with the weight over the half
cylinders on the compact parts of the charts of the two ends. -/
theorem lintegral_lt_top_of_tendsToIn :
    (∀ i, ∀ C ⊆ A₃.domain i, IsCompact C →
      ∫⁻ z in {z : Coord 4 | z 0 ≤ -2 ∧ spacePart z ∈ C},
        ‖Real.exp (ε * z 0) • u (e.index i) z‖ₑ ^ 2 < ⊤) ∧
    ∀ i, ∀ C ⊆ A₃'.domain i, IsCompact C →
      ∫⁻ z in {z : Coord 4 | 2 ≤ z 0 ∧ spacePart z ∈ C},
        ‖Real.exp (ε * z 0) • u (e'.index i) z‖ₑ ^ 2 < ⊤ := by
  have hc {T : Set ℝ} (hT : IsClosed T) {C : Set (Coord 3)} (hC : IsCompact C) :
      IsClosed {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ C} :=
    (hT.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      (hC.isClosed.preimage timeSpaceCLM.continuous.snd)
  refine ⟨fun i C hCA hC => ?_, fun i C hCA hC => ?_⟩
  · have h1 := halfCylinder_subset e (Iic_subset_Iio.2 (by norm_num : (-2 : ℝ) < -1)) hCA
    refine lintegral_lt_top_of_tendsto (A.isOpen_domain _) (hc isClosed_Iic hC) h1
      (fun n => hφ n _) (fun n => ?_) (h.1 _) (h.2.2.1 i C hCA hC)
    obtain ⟨r, hr, -⟩ := (hs n).exists_time hE (e := e) (e' := e')
    exact ⟨_, isCompact_boundedTime r hC, fun z hz hzK => hr i z (h1 hz)
      (not_le.1 fun hle => hzK ⟨hle, hz.2⟩).le⟩
  · have h1 := halfCylinder_subset e' (Ici_subset_Ioi.2 (by norm_num : (1 : ℝ) < 2)) hCA
    refine lintegral_lt_top_of_tendsto (A.isOpen_domain _) (hc isClosed_Ici hC) h1
      (fun n => hφ n _) (fun n => ?_) (h.1 _) (h.2.2.2 i C hCA hC)
    obtain ⟨r, -, hr⟩ := (hs n).exists_time hE (e := e) (e' := e')
    exact ⟨_, isCompact_boundedTime r hC, fun z hz hzK => hr i z (h1 hz)
      (not_le.1 fun hle => hzK ⟨hle, hz.2⟩).le⟩

omit hE hs in
/-- A limit of smooth sections in `L²₄` is continuous. -/
theorem continuousOn_of_tendsToIn [CompleteSpace F] (hk : 4 ≤ k) (i : A.Index) :
    ContinuousOn (u i) (A.domain i) := by
  refine ((tendstoLocallyUniformlyOn_iff_forall_isCompact (A.isOpen_domain i)).2 fun C hCA hC =>
    (SobolevLimits.uniformCauchySeqOn (A.isOpen_domain i) hC hCA (fun n => hφ n i)
      fun C hCA hC => ?_).tendstoUniformlyOn_of_tendsto fun z _ => h.1 i z).continuousOn
        (Frequently.of_forall fun n => (hφ n i).continuousOn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2.1 i C hCA hC)
    (fun _ => zero_le) fun n => Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- A limit of sections with compact support that does not depend on the time far out on an end, and
is not zero there, has a positive weight if this is the first end and a negative one if it is the
second. -/
theorem weight_of_tendsToIn [CompleteSpace F] (hk : 4 ≤ k) {r : ℝ} {w : Coord 3 → F} :
    (∀ i, (∀ t ≤ r, ∀ y ∈ A₃.domain i, u (e.index i) (timeCons t y) = w y) →
      (∃ y ∈ A₃.domain i, w y ≠ 0) → 0 < ε) ∧
    ∀ i, (∀ t ≥ r, ∀ y ∈ A₃'.domain i, u (e'.index i) (timeCons t y) = w y) →
      (∃ y ∈ A₃'.domain i, w y ≠ 0) → ε < 0 := by
  have hl := lintegral_lt_top_of_tendsToIn hE hφ hs h
  have hu := continuousOn_of_tendsToIn hφ h hk
  constructor
  · rintro i h1 ⟨x, hx, hx0⟩
    have h2 : Iic (min r (-2)) ⊆ Iio (-1) := Iic_subset_Iio.2 (by simp)
    obtain ⟨t, ht, h3⟩ := exists_weight_neg measurableSet_Iic Real.volume_Iic (A₃.isOpen_domain i)
      ((hu (e.index i)).mono (halfCylinder_subset e h2 subset_rfl))
      (fun t ht => h1 t (ht.trans (min_le_left _ _))) hx hx0 fun C hCA hC =>
        (lintegral_mono_set (show {z : Coord 4 | z 0 ∈ Iic (min r (-2)) ∧ spacePart z ∈ C} ⊆
          {z | z 0 ≤ -2 ∧ spacePart z ∈ C} from fun z hz =>
            ⟨hz.1.trans (min_le_right _ _), hz.2⟩)).trans_lt (hl.1 i C hCA hC)
    exact pos_of_mul_neg_left h3 ((mem_Iic.1 ht).trans ((min_le_right _ _).trans (by norm_num)))
  · rintro i h1 ⟨x, hx, hx0⟩
    have h2 : Ici (max r 2) ⊆ Ioi 1 := Ici_subset_Ioi.2 (by simp)
    obtain ⟨t, ht, h3⟩ := exists_weight_neg measurableSet_Ici Real.volume_Ici (A₃'.isOpen_domain i)
      ((hu (e'.index i)).mono (halfCylinder_subset e' h2 subset_rfl))
      (fun t ht => h1 t ((le_max_left _ _).trans ht)) hx hx0 fun C hCA hC =>
        (lintegral_mono_set (show {z : Coord 4 | z 0 ∈ Ici (max r 2) ∧ spacePart z ∈ C} ⊆
          {z | 2 ≤ z 0 ∧ spacePart z ∈ C} from fun z hz =>
            ⟨(le_max_right _ _).trans hz.1, hz.2⟩)).trans_lt (hl.2 i C hCA hC)
    exact neg_of_mul_neg_left h3 ((by norm_num : (0 : ℝ) ≤ 2).trans
      ((le_max_right _ _).trans (mem_Ici.1 ht)))

omit hE hφ hs h

section Cobordism

variable {L L' : TwistedLink} {ψ : AddSubgroup (signClasses L.Y)}
  {ψ' : AddSubgroup (signClasses L'.Y)} {V : Type} [TopologicalSpace V]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V] [T2Space V] [IsManifold (𝓡 4) ∞ V]
  {a : TwistedFloerData L ψ} {b : TwistedFloerData L' ψ'} {left : ℝ × L.Y → V}
  {right : ℝ × L'.Y → V} {Z₄ w₄ : Set V} {ψ₄ : AddSubgroup (signClasses V)}
  (X : CobordismData a b left right Z₄ w₄ ψ₄) (c : MarkedConnection X.atlas univ w₄) {r : ℝ}

/-- **A variation that does not depend on the time** far out on an end, and is not zero there, has a
positive weight if this is the first end and a negative one if it is the second. -/
theorem CobordismData.weight_of_mem_variations {u : FrameOneForm X.atlas}
    (hu : u ∈ X.variations c ε) {w : Coord 3 → Fin 4 → End3} :
    (∀ i, (∀ t ≤ r, ∀ y ∈ a.atlas.domain i, u (X.leftEnd.index i) (timeCons t y) = w y) →
      (∃ y ∈ a.atlas.domain i, w y ≠ 0) → 0 < ε) ∧
    ∀ i, (∀ t ≥ r, ∀ y ∈ b.atlas.domain i, u (X.rightEnd.index i) (timeCons t y) = w y) →
      (∃ y ∈ b.atlas.domain i, w y ≠ 0) → ε < 0 := by
  obtain ⟨φ, hφ, h⟩ := hu
  exact weight_of_tendsToIn X.isEndPair (fun n => contDiffOn_of_isOneForm (hφ n).1)
    (fun n => (hφ n).2) h (by norm_num)

/-- **A value that does not depend on the time** far out on an end: the same signs. -/
theorem CobordismData.weight_of_mem_values {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas}
    (hv : v ∈ X.values c ε) {w : Coord 3 → End3 × (Fin 4 → Fin 4 → End3)} :
    (∀ i, (∀ t ≤ r, ∀ y ∈ a.atlas.domain i,
        valueAt v (X.leftEnd.index i) (timeCons t y) = w y) →
      (∃ y ∈ a.atlas.domain i, w y ≠ 0) → 0 < ε) ∧
    ∀ i, (∀ t ≥ r, ∀ y ∈ b.atlas.domain i,
        valueAt v (X.rightEnd.index i) (timeCons t y) = w y) →
      (∃ y ∈ b.atlas.domain i, w y ≠ 0) → ε < 0 := by
  obtain ⟨φ, hφ, h⟩ := hv
  exact weight_of_tendsToIn X.isEndPair (fun n => contDiffOn_valueAt (hφ n).1 (hφ n).2.1)
    (fun n => (hφ n).2.2.2) h le_rfl

end Cobordism

end FarTopology.Excision

end
