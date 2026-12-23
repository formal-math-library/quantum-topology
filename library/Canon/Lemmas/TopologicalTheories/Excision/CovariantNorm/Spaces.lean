/-
The weighted spaces of a cobordism as completions in a norm with covariant derivatives.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Ends

/-!
# Weighted Sobolev spaces and covariant derivatives

The spaces `exp (-ε t) L²_k` of a bifold with two cylindrical ends are defined with the partial
derivatives in the charts.  For a connection with limits on the ends they are the completions in the
norm `∑ ∫ |∇^l (exp (ε t) u)|²`, which is taken with the connection and the metric over the whole
bifold off its singular set.

## Main results

* `FarTopology.Excision.CovariantNorm.tendsto_normSq_iff`: the norms over the parts of the charts.
* `FarTopology.Excision.CovariantNorm.tendsToIn_oneForm_iff`: convergence of 1-forms.
* `FarTopology.Excision.CovariantNorm.mem_weightedValues_iff`: the space of the values.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory InstantonWeb

noncomputable section

namespace FarTopology.Excision.CovariantNorm

/-- Sizes which are bounded by multiples of sizes which tend to zero. -/
theorem tendsto_zero_of_le_mul {κ : Type*} {f : Filter κ} {u v : κ → ℝ≥0∞} {C : NNReal}
    (h : ∀ n, u n ≤ C * v n) (hv : Tendsto v f (𝓝 0)) : Tendsto u f (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hv (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) h

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}
  {g : BifoldMetric A} {K w : Set M} {K' w' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' K'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}
  (e : CylindricalEnd g g₃ collar (Iio (-1))) (e' : CylindricalEnd g g₃' collar' (Ioi 1))

/-- The parts of the charts over which the norms of the weighted spaces are taken: compact parts and
half cylinders over the compact parts of the charts of the two ends. -/
inductive IsPart : A.Index → Set (Coord 4) → Prop
  | compact {i C} : C ⊆ A.domain i → IsCompact C → IsPart i C
  | left {i C} : C ⊆ A₃.domain i → IsCompact C →
      IsPart (e.index i) {z | z 0 ∈ Iic (-2) ∧ spacePart z ∈ C}
  | right {i C} : C ⊆ A₃'.domain i → IsCompact C →
      IsPart (e'.index i) {z | z 0 ∈ Ici 2 ∧ spacePart z ∈ C}

variable {e e'} {α : MarkedConnection A₃ univ w} {β : MarkedConnection A₃' univ w'}
  {c : MarkedConnection A univ w₄} {i : A.Index} {D : Set (Coord 4)}

/-- The geometry of the parts is bounded. -/
theorem IsPart.isTame (hc : Supplements.IsBetween e e' α β c) (h : IsPart e e' i D) :
    IsTame g c.form i D := by
  cases h with
  | compact h hC => exact isTame_of_isCompact g c.isConnection hC h
  | left h hC =>
    exact isTame_halfCylinder e hc.1 isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) isClosed_Iic hC h
  | right h hC =>
    exact isTame_halfCylinder e' hc.2 isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) isClosed_Ici hC h

/-- Finitely many compact parts of charts cover a compact set. -/
theorem exists_cover_of_isCompact {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {R : Set X} (B : BifoldAtlas n I X R) {Z : Set X} (hZ : IsCompact Z) :
    ∃ s : Set (B.Index × Set (Coord n)), s.Finite ∧
      (∀ q ∈ s, q.2 ⊆ B.domain q.1 ∧ IsCompact q.2) ∧ ∀ x ∈ Z, ∃ q ∈ s, x ∈ B.chart q.1 '' q.2 := by
  have h (x : X) : ∃ q : B.Index × Set (Coord n), (q.2 ⊆ B.domain q.1 ∧ IsCompact q.2) ∧
      B.chart q.1 '' q.2 ∈ 𝓝 x := by
    obtain ⟨i, z, hz, rfl⟩ := B.exists_chart x
    obtain ⟨C, hC, hzC, hCi⟩ := exists_compact_subset (B.isOpen_domain i) hz
    exact ⟨(i, C), ⟨hCi, hC⟩, mem_of_superset ((B.isOpen_image i _ isOpen_interior
      (interior_subset.trans hCi)).mem_nhds (mem_image_of_mem _ hzC)) (image_mono interior_subset)⟩
  choose q hq hqx using h
  obtain ⟨t, -, ht⟩ := hZ.elim_nhds_subcover (fun x => B.chart (q x).1 '' (q x).2) fun x _ => hqx x
  refine ⟨q '' t, t.finite_toSet.image q, ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact hq x
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨_, mem_image_of_mem q hy, hxy⟩

variable (e e') in
/-- **Finitely many parts cover** the bifold. -/
theorem exists_cover [CompactSpace M] [CompactSpace M']
    (hE : CobordismData.IsEndPair collar collar') :
    ∃ s : Set (A.Index × Set (Coord 4)), s.Finite ∧ (∀ q ∈ s, IsPart e e' q.1 q.2) ∧
      ∀ x, ∃ q ∈ s, x ∈ A.chart q.1 '' q.2 := by
  obtain ⟨s, hs, h1, h2⟩ := exists_cover_of_isCompact A hE.2.1
  obtain ⟨t, ht, h3, h4⟩ := exists_cover_of_isCompact A₃ isCompact_univ
  obtain ⟨t', ht', h5, h6⟩ := exists_cover_of_isCompact A₃' isCompact_univ
  refine ⟨s ∪ ((fun q => (e.index q.1, {z | z 0 ∈ Iic (-2) ∧ spacePart z ∈ q.2})) '' t ∪
    (fun q => (e'.index q.1, {z | z 0 ∈ Ici 2 ∧ spacePart z ∈ q.2})) '' t'),
      hs.union ((ht.image _).union (ht'.image _)), ?_, fun x => ?_⟩
  · rintro q (hq | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact .compact (h1 q hq).1 (h1 q hq).2
    · exact .left (h3 q hq).1 (h3 q hq).2
    · exact .right (h5 q hq).1 (h5 q hq).2
  · by_cases hx : x ∈ (collar '' (Iio (-2) ×ˢ univ) ∪ collar' '' (Ioi 2 ×ˢ univ))ᶜ
    · obtain ⟨q, hq, hxq⟩ := h2 x hx
      exact ⟨q, .inl hq, hxq⟩
    obtain ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩ | ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩ := not_not.1 hx
    · obtain ⟨q, hq, z, hz, rfl⟩ := h4 y (mem_univ y)
      refine ⟨_, .inr (.inl (mem_image_of_mem _ hq)), timeCons r z,
        ⟨(mem_Iio.1 hr).le, (spacePart_timeCons r z).symm ▸ hz⟩, ?_⟩
      exact e.chart_index q.1 r ((mem_Iio.1 hr).trans (by norm_num)) z ((h3 q hq).1 hz)
    · obtain ⟨q, hq, z, hz, rfl⟩ := h6 y (mem_univ y)
      refine ⟨_, .inr (.inr (mem_image_of_mem _ hq)), timeCons r z,
        ⟨(mem_Ioi.1 hr).le, (spacePart_timeCons r z).symm ▸ hz⟩, ?_⟩
      exact e'.chart_index q.1 r (lt_trans (by norm_num) (mem_Ioi.1 hr)) z ((h5 q hq).1 hz)

/-- The parts lie in the domains. -/
theorem IsPart.subset (h : IsPart e e' i D) : D ⊆ A.domain i := by
  cases h with
  | compact h hC => exact h
  | left h hC => exact halfCylinder_subset e (Iic_subset_Iio.2 (by norm_num)) h
  | right h hC => exact halfCylinder_subset e' (Ici_subset_Ioi.2 (by norm_num)) h

variable (e e') in
include e e' in
/-- Open covers of the bifold have countable subcovers. -/
theorem lindelofSpace [CompactSpace M] [CompactSpace M']
    (hE : CobordismData.IsEndPair collar collar') : LindelofSpace W := by
  obtain ⟨s, hs, h1, h2⟩ := exists_cover e e' hE
  have h3 : (univ : Set W) = ⋃ q ∈ s, A.chart q.1 '' q.2 :=
    (eq_univ_of_forall fun x => mem_iUnion₂.2 (by simpa using h2 x)).symm
  refine ⟨h3 ▸ hs.isLindelof_biUnion fun q hq => ?_⟩
  exact (HereditarilyLindelofSpace.isLindelof q.2).image_of_continuousOn
    ((A.continuousOn_chart q.1).mono (h1 q hq).subset)

section Norms

variable [CompactSpace M] [CompactSpace M'] [T2Space W] [IsManifold (𝓡 4) ∞ W] [MeasurableSpace W]
  [BorelSpace W] (hE : CobordismData.IsEndPair collar collar') (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (hc : Supplements.IsBetween e e' α β c)
include hE ho hA hc

/-- **The norms over the parts of the charts** tend to zero if and only if the integrals of the
lengths of the covariant derivatives do. -/
theorem tendsto_normSq_iff {κ : Type*} {f : Filter κ} {p : ℕ}
    {b : κ → A.Index → Coord 4 → (Fin p → Fin 4) → End3} (hb : ∀ n, IsTensor c.bundle (b n))
    (k : ℕ) :
    (∀ i D, IsPart e e' i D →
      Tendsto (fun n => normSq 0 k D fun z => chartTensor (b n) i z.ofLp) f (𝓝 0)) ↔
    Tendsto (fun n => ∑ l ∈ Finset.range (k + 1),
      ∫⁻ x in Sᶜ, covDerivLengthSq g c.form l (b n) x ∂riemannianVolume g) f (𝓝 0) := by
  have := lindelofSpace e e' hE
  constructor
  · intro h
    obtain ⟨s, hs, h1, h2⟩ := exists_cover e e' hE
    have := hs.fintype
    have h3 : (Sᶜ : Set W) ⊆ ⋃ q : s, A.chart q.1.1 '' q.1.2 ∩ Sᶜ := fun x hx => by
      obtain ⟨q, hq, hxq⟩ := h2 x
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hxq, hx⟩
    rw [← Finset.sum_const_zero (s := Finset.range (k + 1)) (M := ℝ≥0∞)]
    refine tendsto_finsetSum _ fun l hl => ?_
    have h4 : Tendsto (fun n => ∑ q : s, ∫⁻ x in A.chart q.1.1 '' q.1.2 ∩ Sᶜ,
        covDerivLengthSq g c.form l (b n) x ∂riemannianVolume g) f (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset s)) (M := ℝ≥0∞)]
      refine tendsto_finsetSum _ fun q _ => ?_
      have hq := h1 q.1 q.2
      obtain ⟨C, hC⟩ := (hq.isTame hc).exists_lintegral_le c.isConnection ho hA p l
      exact tendsto_zero_of_le_mul (fun n => (hC _ (hb n)).trans (mul_le_mul_right
        (normSq_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) _ _) _)) (h _ _ hq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => (lintegral_mono_set h3).trans ((lintegral_iUnion_le _ _).trans_eq ?_)
    rw [tsum_fintype]
  · intro h i D hD
    obtain ⟨C, hC⟩ := (hD.isTame hc).exists_normSq_le_lintegral c.isConnection ho hA p k
    exact tendsto_zero_of_le_mul (fun n => hC _ (hb n)) h

end Norms

section Weight

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Products with smooth functions over compact parts of charts. -/
theorem exists_normSq_smul_le {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : IsCompact C)
    {w : Coord 4 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (k : ℕ) : ∃ K : NNReal,
      ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω →
        normSq 0 k C (fun z => w z • v z) ≤ K * normSq 0 k C v := by
  have h1 : ContDiffOn ℝ ∞ (fun z => w z • ContinuousLinearMap.id ℝ F) Ω := hw.smul contDiffOn_const
  obtain ⟨K, hK⟩ := exists_normSq_apply_le hΩ h hC.measurableSet 0 k h1
    fun j _ => exists_bound_of_isCompact hΩ h hC h1 j
  exact ⟨K, fun v hv => hK v hv⟩

/-- The weight by the coordinate of time and the weight by a function which agrees with it. -/
theorem normSq_eq_of_time {Ω H : Set (Coord 4)} (hΩ : IsOpen Ω) (hH : MeasurableSet H)
    (h : H ⊆ Ω) {O : Set ℝ} (hO : IsOpen O) {r : ℝ} (hr : ∀ z ∈ H, z 0 ≠ r → z 0 ∈ O)
    {τ : Coord 4 → ℝ} (hτ : ∀ z ∈ Ω, z 0 ∈ O → τ z = z 0) (ε : ℝ) (k : ℕ) (v : Coord 4 → F) :
    normSq ε k H v = normSq 0 k H fun z => Real.exp (ε * τ z) • v z := by
  rw [normSq, SobolevLimits.normSq_zero]
  refine Finset.sum_congr rfl fun j _ => setLIntegral_congr_fun_ae hH ?_
  have h1 : ∀ᵐ z : Coord 4, z 0 ≠ r := measure_eq_zero_iff_ae_notMem.1 (volume_setOf_apply_eq 0 r)
  filter_upwards [h1] with z hz hzH
  have h2 : (fun y : Coord 4 => Real.exp (ε * y 0) • v y) =ᶠ[𝓝 z]
      fun y => Real.exp (ε * τ y) • v y := by
    filter_upwards [hΩ.mem_nhds (h hzH), (hO.preimage (EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 4)).continuous).mem_nhds (hr z hzH hz)] with y hy hy'
    rw [hτ y hy hy']
  rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds]

variable {τ : W → ℝ} (hτ : ∀ i, ContDiffOn ℝ ∞ (fun z => τ (A.chart i z)) (A.domain i))
  (hl : ∀ t ≤ -2, ∀ y, τ (collar (t, y)) = t) (hr : ∀ t ≥ 2, ∀ y, τ (collar' (t, y)) = t)
include hτ hl hr

/-- **The norms with the weight** are the norms of the sections which are multiplied with it. -/
theorem tendsto_weight_iff {κ : Type*} {f : Filter κ} {ψ : κ → A.Index → Coord 4 → F}
    (hψ : ∀ n i, ContDiffOn ℝ ∞ (ψ n i) (A.domain i)) (ε : ℝ) (k : ℕ) :
    ((∀ i, ∀ C ⊆ A.domain i, IsCompact C →
        Tendsto (fun n => normSq 0 k C (ψ n i)) f (𝓝 0)) ∧
      (∀ i, ∀ C ⊆ A₃.domain i, IsCompact C → Tendsto (fun n =>
        normSq ε k {z | z 0 ≤ -2 ∧ spacePart z ∈ C} (ψ n (e.index i))) f (𝓝 0)) ∧
      ∀ i, ∀ C ⊆ A₃'.domain i, IsCompact C → Tendsto (fun n =>
        normSq ε k {z | 2 ≤ z 0 ∧ spacePart z ∈ C} (ψ n (e'.index i))) f (𝓝 0)) ↔
    ∀ i D, IsPart e e' i D → Tendsto (fun n => normSq 0 k D fun z =>
      Real.exp (ε * τ (A.chart i z)) • ψ n i z) f (𝓝 0) := by
  have hw (η : ℝ) (i : A.Index) :
      ContDiffOn ℝ ∞ (fun z => Real.exp (η * τ (A.chart i z))) (A.domain i) :=
    (contDiffOn_const.mul (hτ i)).exp
  have hm (η : ℝ) {i : A.Index} {C : Set (Coord 4)} (h : C ⊆ A.domain i) (hC : IsCompact C) :=
    exists_normSq_smul_le (F := F) (A.isOpen_domain i) h hC (hw η i) k
  have hL {i : A₃.Index} {C : Set (Coord 3)} (h : C ⊆ A₃.domain i) (hC : IsCompact C) :=
    normSq_eq_of_time (F := F) (A.isOpen_domain (e.index i))
      (measurableSet_halfCylinder isClosed_Iic hC)
      (halfCylinder_subset e (Iic_subset_Iio.2 (by norm_num : (-2 : ℝ) < -1)) h) isOpen_Iio
      (r := -2) (fun z hz h => lt_of_le_of_ne hz.1 h) (τ := fun z => τ (A.chart (e.index i) z))
      (fun z hz ht => by rw [(e.chart_eq hz).2, hl _ (le_of_lt ht)]) ε k
  have hR {i : A₃'.Index} {C : Set (Coord 3)} (h : C ⊆ A₃'.domain i) (hC : IsCompact C) :=
    normSq_eq_of_time (F := F) (A.isOpen_domain (e'.index i))
      (measurableSet_halfCylinder isClosed_Ici hC)
      (halfCylinder_subset e' (Ici_subset_Ioi.2 (by norm_num : (1 : ℝ) < 2)) h) isOpen_Ioi
      (r := 2) (fun z hz h => lt_of_le_of_ne hz.1 (Ne.symm h))
      (τ := fun z => τ (A.chart (e'.index i) z))
      (fun z hz ht => by rw [(e'.chart_eq hz).2, hr _ (le_of_lt ht)]) ε k
  constructor
  · rintro ⟨h1, h2, h3⟩ i D hD
    cases hD with
    | compact h hC =>
      obtain ⟨K, hK⟩ := hm ε h hC
      exact tendsto_zero_of_le_mul (fun n => hK _ (hψ n _)) (h1 _ _ h hC)
    | left h hC => exact (h2 _ _ h hC).congr fun n => hL h hC _
    | right h hC => exact (h3 _ _ h hC).congr fun n => hR h hC _
  · refine fun h => ⟨fun i C hC hCc => ?_, fun i C hC hCc => ?_, fun i C hC hCc => ?_⟩
    · obtain ⟨K, hK⟩ := hm (-ε) hC hCc
      refine tendsto_zero_of_le_mul (C := K) (fun n => ?_) (h _ _ (.compact hC hCc))
      refine (congrArg (normSq 0 k C) (funext fun z => ?_)).trans_le
        (hK _ ((hw ε i).smul (hψ n i)))
      rw [smul_smul, ← Real.exp_add]
      simp
    · exact (h _ _ (.left hC hCc)).congr fun n => (hL hC hCc _).symm
    · exact (h _ _ (.right hC hCc)).congr fun n => (hR hC hCc _).symm

end Weight

section Comparison

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The parts are measurable. -/
theorem IsPart.measurableSet (h : IsPart e e' i D) : MeasurableSet D := by
  cases h with
  | compact h hC => exact hC.measurableSet
  | left h hC => exact measurableSet_halfCylinder isClosed_Iic hC
  | right h hC => exact measurableSet_halfCylinder isClosed_Ici hC

/-- The images of small sections under a linear map are small. -/
theorem IsPart.tendsto_comp (h : IsPart e e' i D) (L : F →L[ℝ] G) {κ : Type*} {f : Filter κ}
    {v : κ → Coord 4 → F} (hv : ∀ n, ContDiffOn ℝ ∞ (v n) (A.domain i)) {k : ℕ}
    (h0 : Tendsto (fun n => normSq 0 k D (v n)) f (𝓝 0)) :
    Tendsto (fun n => normSq 0 k D fun z => L (v n z)) f (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_normSq_comp_le (A.isOpen_domain i) h.subset h.measurableSet L k
  exact tendsto_zero_of_le_mul (fun n => hC _ (hv n)) h0

end Comparison

/-- Sums of small sections are small. -/
theorem IsPart.tendsto_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsPart e e' i D) {κ : Type*} {f : Filter κ} {u v : κ → Coord 4 → F}
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (A.domain i)) (hv : ∀ n, ContDiffOn ℝ ∞ (v n) (A.domain i))
    {k : ℕ} (h1 : Tendsto (fun n => normSq 0 k D (u n)) f (𝓝 0))
    (h2 : Tendsto (fun n => normSq 0 k D (v n)) f (𝓝 0)) :
    Tendsto (fun n => normSq 0 k D (u n + v n)) f (𝓝 0) :=
  tendsto_zero_of_le_mul (C := 4) (fun n => normSq_add_le (A.isOpen_domain i) h.subset
    h.measurableSet 0 k (hu n) (hv n)) (by simpa using h1.add h2)

/-- The components of a 1-form as a tensor. -/
def oneFormCLM : (Fin 4 → End3) →L[ℝ] Tensor 1 :=
  ContinuousLinearMap.pi fun idx => FourTorus.toTriple.comp (ContinuousLinearMap.proj (idx 0))

/-- A tensor of degree one as a 1-form. -/
def toOneFormCLM : Tensor 1 →L[ℝ] Fin 4 → End3 :=
  ContinuousLinearMap.pi fun μ => FourTorus.ofTriple.comp (ContinuousLinearMap.proj fun _ => μ)

/-- The components of the section in a pair as a tensor. -/
def zeroFormCLM : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] Tensor 0 :=
  ContinuousLinearMap.pi fun _ => FourTorus.toTriple.comp (ContinuousLinearMap.fst ℝ _ _)

/-- A tensor of degree zero as the section in a pair. -/
def toZeroFormCLM : Tensor 0 →L[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
  (ContinuousLinearMap.inl ℝ _ _).comp (FourTorus.ofTriple.comp (ContinuousLinearMap.proj ![]))

/-- The components of the 2-form in a pair as a tensor. -/
def twoFormCLM : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] Tensor 2 :=
  ContinuousLinearMap.pi fun idx => FourTorus.toTriple.comp
    ((ContinuousLinearMap.proj (φ := fun _ : Fin 4 => End3) (idx 1)).comp
      ((ContinuousLinearMap.proj (φ := fun _ : Fin 4 => Fin 4 → End3) (idx 0)).comp
        (ContinuousLinearMap.snd ℝ End3 (Fin 4 → Fin 4 → End3))))

/-- A tensor of degree two as the 2-form in a pair. -/
def toTwoFormCLM : Tensor 2 →L[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi
    fun ν => FourTorus.ofTriple.comp (ContinuousLinearMap.proj ![μ, ν]))

section Differences

variable {P : BifoldBundle A}

set_option maxSynthPendingDepth 3 in
theorem isZeroForm_sub {a b : FrameZeroForm A} (ha : P.IsZeroForm a) (hb : P.IsZeroForm b) :
    P.IsZeroForm (a - b) := by
  have h := isZeroForm_add_smul ha hb (-1)
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

set_option maxSynthPendingDepth 3 in
theorem isOneForm_sub {a b : FrameOneForm A} (ha : P.IsOneForm a) (hb : P.IsOneForm b) :
    P.IsOneForm (a - b) := by
  have h := GaugeAnalysis.isOneForm_add ha (GaugeAnalysis.isOneForm_smul (-1) hb)
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

set_option maxSynthPendingDepth 3 in
theorem isTwoForm_sub {a b : FrameTwoForm A} (ha : P.IsTwoForm a) (hb : P.IsTwoForm b) :
    P.IsTwoForm (a - b) := by
  have h := isTwoForm_add_smul ha hb (-1)
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

end Differences

section Spaces

variable [CompactSpace M] [CompactSpace M'] [T2Space W] [IsManifold (𝓡 4) ∞ W] [MeasurableSpace W]
  [BorelSpace W] (hE : CobordismData.IsEndPair collar collar') (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (hc : Supplements.IsBetween e e' α β c)
  {τ : W → ℝ} (hτ : ∀ i, ContDiffOn ℝ ∞ (fun z => τ (A.chart i z)) (A.domain i))
  (hl : ∀ t ≤ -2, ∀ y, τ (collar (t, y)) = t) (hr : ∀ t ≥ 2, ∀ y, τ (collar' (t, y)) = t)
include hE ho hA hc hτ hl hr

/-- **Convergence of 1-forms** in `exp (-ε t) L²_k`: at every point, and as a Cauchy sequence in the
norm with covariant derivatives. -/
theorem tendsToIn_oneForm_iff {ε : ℝ} {k : ℕ} {φ : ℕ → FrameOneForm A} {u : FrameOneForm A}
    (hφ : ∀ n, c.bundle.IsOneForm (φ n)) :
    TendsToIn e e' ε k φ u ↔ (∀ i z, Tendsto (fun n => φ n i z) atTop (𝓝 (u i z))) ∧
      Tendsto (fun n : ℕ × ℕ => ∑ l ∈ Finset.range (k + 1), ∫⁻ x in Sᶜ, covDerivLengthSq g c.form l
        (fun i z (idx : Fin 1 → Fin 4) =>
          Real.exp (ε * τ (A.chart i z)) • (φ n.1 i z (idx 0) - φ n.2 i z (idx 0))) x
        ∂riemannianVolume g) atTop (𝓝 0) := by
  refine and_congr_right fun _ => ?_
  have hd (n : ℕ × ℕ) : c.bundle.IsOneForm (φ n.1 - φ n.2) := isOneForm_sub (hφ n.1) (hφ n.2)
  have hw (n : ℕ × ℕ) : c.bundle.IsOneForm fun i z =>
      Real.exp (ε * τ (A.chart i z)) • (φ n.1 - φ n.2) i z :=
    isOneForm_smul (f := fun x => Real.exp (ε * τ x))
      (fun i => (contDiffOn_const.mul (hτ i)).exp) (hd n)
  have hb (n : ℕ × ℕ) := isTensor_oneForm (hw n)
  refine Iff.trans ?_ (tendsto_normSq_iff hE ho hA hc (f := atTop) hb k)
  refine (tendsto_weight_iff hτ hl hr (f := atTop) (ψ := fun n : ℕ × ℕ => φ n.1 - φ n.2)
    (fun n i => contDiffOn_of_isOneForm (hd n) i) ε k).trans ?_
  refine forall₃_congr fun i D hD => ⟨fun h => ?_, fun h => ?_⟩
  · exact hD.tendsto_comp oneFormCLM (fun n => contDiffOn_of_isOneForm (hw n) i) h
  · have h1 := hD.tendsto_comp toOneFormCLM (fun n => contDiffOn_ofLp (D := chartDomain A i)
      (contDiffOn_chartTensor (hb n) i)) h
    refine h1.congr fun n => congrArg (normSq 0 k D) (funext fun z => funext fun μ => ?_)
    exact FourTorus.ofTriple_toTriple ((hw n).2.2.1 i z μ)

theorem mem_weightedValues_iff {ε : ℝ} {v : FrameZeroForm A × FrameTwoForm A} :
    v ∈ weightedValues e e' c.bundle ε ↔ ∃ φ : ℕ → FrameZeroForm A × FrameTwoForm A,
      (∀ n, c.bundle.IsZeroForm (φ n).1 ∧ c.bundle.IsTwoForm (φ n).2 ∧
        (∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g (φ n).2 i z μ ν = (φ n).2 i z μ ν) ∧
        IsCompactlySupported (valueAt (φ n))) ∧
      (∀ i z, Tendsto (fun n => valueAt (φ n) i z) atTop (𝓝 (valueAt v i z))) ∧
      Tendsto (fun n : ℕ × ℕ => ∑ l ∈ Finset.range 5, (∫⁻ x in Sᶜ, covDerivLengthSq g c.form l
          (fun i z (_ : Fin 0 → Fin 4) =>
            Real.exp (ε * τ (A.chart i z)) • ((φ n.1).1 i z - (φ n.2).1 i z)) x
          ∂riemannianVolume g + ∫⁻ x in Sᶜ, covDerivLengthSq g c.form l
          (fun i z (idx : Fin 2 → Fin 4) => Real.exp (ε * τ (A.chart i z)) •
            ((φ n.1).2 i z (idx 0) (idx 1) - (φ n.2).2 i z (idx 0) (idx 1))) x
          ∂riemannianVolume g)) atTop (𝓝 0) := by
  refine exists_congr fun φ => and_congr_right fun hφ => and_congr_right fun _ => ?_
  have hd (n : ℕ × ℕ) : c.bundle.IsZeroForm ((φ n.1).1 - (φ n.2).1) :=
    isZeroForm_sub (hφ n.1).1 (hφ n.2).1
  have hd' (n : ℕ × ℕ) : c.bundle.IsTwoForm ((φ n.1).2 - (φ n.2).2) :=
    isTwoForm_sub (hφ n.1).2.1 (hφ n.2).2.1
  have he (i : A.Index) : ContDiffOn ℝ ∞ (fun z => Real.exp (ε * τ (A.chart i z))) (A.domain i) :=
    (contDiffOn_const.mul (hτ i)).exp
  have hw (n : ℕ × ℕ) : c.bundle.IsZeroForm fun i z =>
      Real.exp (ε * τ (A.chart i z)) • ((φ n.1).1 - (φ n.2).1) i z :=
    isZeroForm_smul (f := fun x => Real.exp (ε * τ x)) he (hd n)
  have hw' (n : ℕ × ℕ) : c.bundle.IsTwoForm fun i z =>
      Real.exp (ε * τ (A.chart i z)) • ((φ n.1).2 - (φ n.2).2) i z :=
    isTwoForm_smul (f := fun x => Real.exp (ε * τ x)) he (hd' n)
  have hb (n : ℕ × ℕ) := isTensor_zeroForm (hw n)
  have hb' (n : ℕ × ℕ) := isTensor_twoForm (hw' n)
  have hs (n : ℕ × ℕ) (i : A.Index) :
      ContDiffOn ℝ ∞ ((valueAt (φ n.1) - valueAt (φ n.2)) i) (A.domain i) :=
    contDiffOn_valueAt (b := ((φ n.1).1 - (φ n.2).1, (φ n.1).2 - (φ n.2).2)) (hd n) (hd' n) i
  refine (tendsto_weight_iff hτ hl hr (f := atTop)
    (ψ := fun n : ℕ × ℕ => valueAt (φ n.1) - valueAt (φ n.2)) hs ε 4).trans ?_
  have h0 := tendsto_normSq_iff hE ho hA hc (f := atTop) hb 4
  have h2 := tendsto_normSq_iff hE ho hA hc (f := atTop) hb' 4
  simp only [Finset.sum_add_distrib]
  refine ⟨fun h => ?_, fun h i D hD => ?_⟩
  · have h3 := h0.1 fun i D hD => hD.tendsto_comp zeroFormCLM (fun n => (he i).smul (hs n i))
      (h i D hD)
    have h4 := h2.1 fun i D hD => hD.tendsto_comp twoFormCLM (fun n => (he i).smul (hs n i))
      (h i D hD)
    simpa using h3.add h4
  · have h3 := h0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun _ => le_self_add) i D hD
    have h4 := h2.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun _ => le_add_self) i D hD
    have h5 (n : ℕ × ℕ) := contDiffOn_ofLp (D := chartDomain A i) (contDiffOn_chartTensor (hb n) i)
    have h6 (n : ℕ × ℕ) := contDiffOn_ofLp (D := chartDomain A i) (contDiffOn_chartTensor (hb' n) i)
    refine (hD.tendsto_add (fun n => toZeroFormCLM.contDiff.comp_contDiffOn (h5 n))
      (fun n => toTwoFormCLM.contDiff.comp_contDiffOn (h6 n)) (hD.tendsto_comp toZeroFormCLM h5 h3)
        (hD.tendsto_comp toTwoFormCLM h6 h4)).congr fun n => congrArg (normSq 0 4 D)
          (funext fun z => ?_)
    refine Prod.ext ((add_zero _).trans (FourTorus.ofTriple_toTriple ((hw n).2.2.1 i z))) ?_
    funext μ ν
    exact (zero_add _).trans (FourTorus.ofTriple_toTriple ((hw' n).2.2.1 i z μ ν))

end Spaces

end FarTopology.Excision.CovariantNorm
