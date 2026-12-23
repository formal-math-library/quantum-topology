/-
Sections of a Sobolev class over a cobordism and linear equations of the first order.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevParallel
import Canon.Lemmas.TopologicalTheories.Excision.WeightedEnds

/-!
# Parallel sections over a cobordism

A bounded section `q` over a cobordism with cylindrical ends solves a linear equation
`dq = (b + w) q`, where `b` is smooth and bounded with its derivatives and `w` lies in `L²_k`, with
`k ≥ 3`.  Then the product `w q` lies in `L²_k` too.

## Main definition

* `FarTopology.Excision.IsNormFamily`: the sets in the charts over which norms are taken.

## Main results

* `FarTopology.Excision.isNormFamily_isPart`: the parts of the charts.
* `FarTopology.Excision.IsNormFamily.exists_tendsto_apply`: products with a solution.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Filter Metric MeasureTheory InstantonWeb DiracSystem

noncomputable section

namespace FarTopology.Excision

open CovariantNorm

/-- A smooth function whose support meets a set in a compact part of it has finite norms. -/
theorem normSq_lt_top_of_isCompact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω H K : Set (Coord 4)} (hΩ : IsOpen Ω) (hH : MeasurableSet H) (h : H ⊆ Ω)
    (hK : IsCompact (H ∩ K)) {v : Coord 4 → F} (hv : ContDiffOn ℝ ∞ v Ω)
    (h0 : ∀ z ∈ H, z ∉ K → v =ᶠ[𝓝 z] 0) (k : ℕ) : normSq 0 k H v < ⊤ := by
  rw [SobolevLimits.normSq_zero]
  refine ENNReal.sum_lt_top.2 fun j _ => ?_
  obtain ⟨c, hc⟩ := exists_bound_of_isCompact hΩ (inter_subset_left.trans h) hK hv j
  calc _ ≤ ∫⁻ z in H, (H ∩ K).indicator (fun _ => ENNReal.ofReal c ^ 2) z :=
        setLIntegral_mono' hH fun z hz => by
          by_cases hzK : z ∈ K
          · rw [indicator_of_mem (show z ∈ H ∩ K from ⟨hz, hzK⟩), ← ofReal_norm]
            exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hc z ⟨hz, hzK⟩)) 2
          · simp [((h0 z hz hzK).iteratedFDeriv ℝ j).self_of_nhds]
    _ ≤ ∫⁻ z, (H ∩ K).indicator (fun _ => ENNReal.ofReal c ^ 2) z := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c ^ 2 * volume (H ∩ K) := lintegral_indicator_const hK.measurableSet _
    _ < ⊤ := ENNReal.mul_lt_top (by finiteness) hK.measure_lt_top

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W} {A : BifoldAtlas 4 (𝓡 4) W S}
  {g : BifoldMetric A} {K : Set M} {K' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' K'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}
  {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)}

/-- The points near a half cylinder lie in a larger one or have bounded time. -/
theorem exists_ball_subset_halfCylinder {U : Set (Coord 3)} (hU : IsOpen U) {C : Set (Coord 3)}
    (hC : IsCompact C) (h : C ⊆ U) : ∃ r > 0, ∃ C' ⊆ U, IsCompact C' ∧
      ∀ z : Coord 4, spacePart z ∈ C → ∀ y ∈ ball z r, |y 0 - z 0| < 1 / 2 ∧ spacePart y ∈ C' := by
  obtain ⟨C', hC', hCC', hCU⟩ := exists_compact_between hC hU h
  obtain ⟨δ, hδ, hδC⟩ := hC.exists_thickening_subset_open isOpen_interior hCC'
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), C', hCU, hC', fun z hz y hy => ?_⟩
  have h1 : ‖timeSpaceCLM (y - z)‖ < min δ (1 / 2) :=
    ((timeSpaceCLM.le_of_opNorm_le norm_timeSpaceCLM_le _).trans_eq (one_mul _)).trans_lt
      (mem_ball_iff_norm.1 hy)
  rw [map_sub] at h1
  refine ⟨(norm_fst_le _).trans_lt (h1.trans_le (min_le_right _ _)),
    interior_subset (hδC (ball_subset_thickening hz δ ?_))⟩
  exact mem_ball_iff_norm.2 ((norm_snd_le _).trans_lt (h1.trans_le (min_le_left _ _)))

/-- The balls of a fixed radius around the points of a part lie in the union of two parts. -/
theorem CovariantNorm.IsPart.exists_ball_subset {i : A.Index} {D : Set (Coord 4)}
    (h : IsPart e e' i D) :
    ∃ r > 0, ∃ D₁ D₂, IsPart e e' i D₁ ∧ IsPart e e' i D₂ ∧ ∀ z ∈ D, ball z r ⊆ D₁ ∪ D₂ := by
  have hc : Continuous fun z : Coord 4 => z 0 := by fun_prop
  cases h with
  | compact h hC =>
    obtain ⟨C', hC', hCC', hCU⟩ := exists_compact_between hC (A.isOpen_domain i) h
    obtain ⟨δ, hδ, hδC⟩ := hC.exists_thickening_subset_open isOpen_interior hCC'
    refine ⟨δ, hδ, C', C', .compact hCU hC', .compact hCU hC', fun z hz => ?_⟩
    exact (ball_subset_thickening hz δ).trans
      (hδC.trans (interior_subset.trans subset_union_left))
  | @left i C h hC =>
    obtain ⟨r, hr, C', hC', hC'c, h1⟩ := exists_ball_subset_halfCylinder (A₃.isOpen_domain i) hC h
    refine ⟨r, hr, _, {z | |z 0| ≤ 2 ∧ spacePart z ∈ C'} ∩ {z | z 0 ≤ -3 / 2}, .left hC' hC'c,
      .compact (fun z hz => ?_) ((isCompact_boundedTime 2 hC'c).inter_right
        (isClosed_le hc continuous_const)), fun z hz y hy => ?_⟩
    · rw [e.domain_index]
      exact ⟨mem_Iio.2 (by linarith [hz.2.out]), hC' hz.1.2⟩
    · obtain ⟨h2, h3⟩ := h1 z hz.2 y hy
      have h4 := mem_Iic.1 hz.1
      by_cases h5 : y 0 ≤ -2
      · exact .inl ⟨h5, h3⟩
      · exact .inr ⟨⟨abs_le.2 ⟨by linarith, by linarith [(abs_lt.1 h2).2]⟩, h3⟩,
          show y 0 ≤ -3 / 2 by linarith [(abs_lt.1 h2).2]⟩
  | @right i C h hC =>
    obtain ⟨r, hr, C', hC', hC'c, h1⟩ := exists_ball_subset_halfCylinder (A₃'.isOpen_domain i) hC h
    refine ⟨r, hr, _, {z | |z 0| ≤ 2 ∧ spacePart z ∈ C'} ∩ {z | 3 / 2 ≤ z 0}, .right hC' hC'c,
      .compact (fun z hz => ?_) ((isCompact_boundedTime 2 hC'c).inter_right
        (isClosed_le continuous_const hc)), fun z hz y hy => ?_⟩
    · rw [e'.domain_index]
      exact ⟨mem_Ioi.2 (by linarith [hz.2.out]), hC' hz.1.2⟩
    · obtain ⟨h2, h3⟩ := h1 z hz.2 y hy
      have h4 := mem_Ici.1 hz.1
      by_cases h5 : 2 ≤ y 0
      · exact .inl ⟨h5, h3⟩
      · exact .inr ⟨⟨abs_le.2 ⟨by linarith [(abs_lt.1 h2).1], by linarith⟩, h3⟩,
          show 3 / 2 ≤ y 0 by linarith [(abs_lt.1 h2).1]⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {i : A.Index}
  {D : Set (Coord 4)}

/-- Smooth sections with compact support have finite norms over the parts. -/
theorem CovariantNorm.IsPart.normSq_lt_top (hE : CobordismData.IsEndPair collar collar')
    (hD : IsPart e e' i D) {v : A.Index → Coord 4 → F} (hv : ContDiffOn ℝ ∞ (v i) (A.domain i))
    (hc : IsCompactlySupported v) : normSq 0 k D (v i) < ⊤ := by
  have hp : Continuous fun z : Coord 4 => z 0 := by fun_prop
  obtain ⟨r, h1, h2⟩ := hc.exists_time (e := e) (e' := e') hE
  have h0 {j : A.Index} (hr : ∀ z ∈ A.domain j, r ≤ |z 0| → v j z = 0) {z : Coord 4}
      (hz : z ∈ A.domain j) (h : ¬|z 0| ≤ r) : v j =ᶠ[𝓝 z] 0 := by
    filter_upwards [(A.isOpen_domain j).mem_nhds hz, (isOpen_lt continuous_const hp.abs).mem_nhds
      (not_le.1 h)] with y hy hy' using hr y hy hy'.le
  have hK {T : Set ℝ} (hT : IsClosed T) {C : Set (Coord 3)} (hC : IsCompact C) :
      IsCompact ({z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ C} ∩ {z | |z 0| ≤ r}) := by
    convert (isCompact_boundedTime r hC).inter_right (hT.preimage hp) using 1
    ext z
    exact ⟨fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩⟩
  have hm := hD.measurableSet
  have hs := hD.subset
  cases hD with
  | compact h hC =>
    exact normSq_lt_top_of_isCompact (A.isOpen_domain i) hm hs (K := univ)
      (by rwa [inter_univ]) hv (fun z _ hz => (hz trivial).elim) k
  | left h hC =>
    exact normSq_lt_top_of_isCompact (A.isOpen_domain _) hm hs (hK isClosed_Iic hC) hv
      (fun z hz hzr => h0 (h1 _) (hs hz) hzr) k
  | right h hC =>
    exact normSq_lt_top_of_isCompact (A.isOpen_domain _) hm hs (hK isClosed_Ici hC) hv
      (fun z hz hzr => h0 (h2 _) (hs hz) hzr) k

/-- Cauchy sequences are bounded. -/
theorem exists_normSq_le_of_tendsto {Ω D : Set (Coord 4)} (hΩ : IsOpen Ω) (h : D ⊆ Ω)
    (hD : MeasurableSet D) {v : ℕ → Coord 4 → F} (hv : ∀ n, ContDiffOn ℝ ∞ (v n) Ω)
    (h0 : ∀ n, normSq 0 k D (v n) < ⊤)
    (hc : Tendsto (fun n : ℕ × ℕ => normSq 0 k D (v n.1 - v n.2)) atTop (𝓝 0)) :
    ∃ C : ℝ≥0, ∀ n, normSq 0 k D (v n) ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 (hc.eventually_lt_const one_pos)
  have h1 : 4 * (1 + normSq 0 k D (v N)) + ∑ n ∈ Finset.range N, normSq 0 k D (v n) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨by finiteness [h0 N], ENNReal.sum_lt_top.2 fun n _ => h0 n⟩
  refine ⟨(4 * (1 + normSq 0 k D (v N)) + ∑ n ∈ Finset.range N, normSq 0 k D (v n)).toNNReal,
    fun n => ?_⟩
  rw [ENNReal.coe_toNNReal h1.ne]
  rcases lt_or_ge n N with hn | hn
  · exact (Finset.single_le_sum (f := fun n => normSq 0 k D (v n)) (fun _ _ => zero_le)
      (Finset.mem_range.2 hn)).trans le_add_self
  · refine le_trans ?_ le_self_add
    rw [← sub_add_cancel (v n) (v N)]
    refine (normSq_add_le hΩ h hD 0 k ((hv n).sub (hv N)) (hv N)).trans ?_
    gcongr
    exact (hN n hn N le_rfl).le

/-- The norm over a union. -/
theorem normSq_union_le (k : ℕ) (D D' : Set (Coord 4)) (v : Coord 4 → F) :
    normSq 0 k (D ∪ D') v ≤ normSq 0 k D v + normSq 0 k D' v := by
  simp only [SobolevLimits.normSq_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => lintegral_union_le _ _ _

variable (e e') in
/-- Convergence in `L²_k` by the parts of the charts. -/
theorem tendsToIn_iff {v : ℕ → A.Index → Coord 4 → F} {u : A.Index → Coord 4 → F} :
    TendsToIn e e' 0 k v u ↔ (∀ i z, Tendsto (fun n => v n i z) atTop (𝓝 (u i z))) ∧
      ∀ i D, IsPart e e' i D →
        Tendsto (fun n : ℕ × ℕ => normSq 0 k D (v n.1 i - v n.2 i)) atTop (𝓝 0) := by
  refine and_congr_right fun _ => ⟨fun h i D hD => ?_, fun h => ⟨fun i C hC hCc => h i C
    (.compact hC hCc), fun i C hC hCc => h _ _ (.left hC hCc), fun i C hC hCc => h _ _
      (.right hC hCc)⟩⟩
  cases hD with
  | compact hC hCc => exact h.1 i _ hC hCc
  | left hC hCc => exact h.2.1 _ _ hC hCc
  | right hC hCc => exact h.2.2 _ _ hC hCc

/-- The images of a convergent sequence under a linear map converge. -/
theorem TendsToIn.comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {v : ℕ → A.Index → Coord 4 → F} {u : A.Index → Coord 4 → F}
    (hv : ∀ n i, ContDiffOn ℝ ∞ (v n i) (A.domain i)) (h : TendsToIn e e' 0 k v u) :
    TendsToIn e e' 0 k (fun n i z => L (v n i z)) fun i z => L (u i z) := by
  refine (tendsToIn_iff e e').2 ⟨fun i z => (L.continuous.tendsto _).comp (h.1 i z),
    fun i D hD => ?_⟩
  have h1 := hD.tendsto_comp L (v := fun n : ℕ × ℕ => v n.1 i - v n.2 i)
    (fun n => (hv n.1 i).sub (hv n.2 i)) (((tendsToIn_iff e e').1 h).2 i D hD)
  simpa only [Pi.sub_apply, map_sub] using! h1

/-- Functions with bounded derivatives are bounded over the balls of a fixed radius. -/
theorem exists_normSq_ball_le {a : Coord 4 → F}
    (h : ∀ j, ∃ c : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j a z‖ ≤ c) (k : ℕ) (r : ℝ) :
    ∃ C : ℝ≥0, ∀ x, ball x r ⊆ D → normSq 0 k (ball x r) a ≤ C := by
  choose c hc using h
  refine ⟨(∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (c j) ^ 2 *
    volume (ball (0 : Coord 4) r)).toNNReal, fun x hx => ?_⟩
  have h0 : volume (ball (0 : Coord 4) r) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.coe_toNNReal (ENNReal.sum_lt_top.2 fun j _ => by finiteness).ne,
    SobolevLimits.normSq_zero]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Measure.addHaar_ball_center volume x, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
  rw [← ofReal_norm]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hc j z (hx hz))) 2

/-- Solutions over a ball, moved to the origin. -/
theorem isSobolevParallel_ball {Ω : Set (Coord 4)} {x : Coord 4} {r : ℝ}
    (hx : ball x r ⊆ Ω) {q : Coord 4 → F} {p : Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F}
    {P : ℕ → Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F} {K : ℝ≥0} (hq : ContDiffOn ℝ 1 q Ω)
    (hq1 : ∀ z ∈ Ω, ‖q z‖ ≤ 1) (hd : ∀ z ∈ Ω, fderiv ℝ q z = p z (q z))
    (hP : ∀ m, ContDiffOn ℝ ∞ (P m) Ω) (hK : ∀ m, normSq 0 k (ball x r) (P m) ≤ K)
    (h : ∀ z ∈ Ω, Tendsto (fun m => P m z) atTop (𝓝 (p z))) :
    IsSobolevParallel k K (ball 0 r) (fun y => q (x + y)) (fun y => p (x + y))
      fun m y => P m (x + y) := by
  have h6 : MapsTo (x + ·) (ball 0 r) Ω := fun y hy => hx (by simpa using hy)
  have h7 : ContDiff ℝ ∞ (x + ·) := contDiff_const.add contDiff_id
  exact ⟨hq.comp (h7.of_le (by simp)).contDiffOn h6, fun y hy => hq1 _ (h6 hy),
    fun y hy => (fderiv_comp_add_left x).trans (hd _ (h6 hy)),
      fun m => (hP m).comp h7.contDiffOn h6, fun m => normSq_ball k x r (P m) ▸ hK m,
        fun y hy => h _ (h6 hy)⟩

/-- A family of sets in the open sets `Ω i` over which the norms of class `L²_k` are taken: the
balls of a fixed radius around the points of each of them lie in the union of two others. -/
structure IsNormFamily {ι : Type*} (Ω : ι → Set (Coord 4)) (𝒮 : ι → Set (Coord 4) → Prop) :
    Prop where
  isOpen (i : ι) : IsOpen (Ω i)
  measurableSet {i : ι} {D : Set (Coord 4)} : 𝒮 i D → MeasurableSet D
  subset {i : ι} {D : Set (Coord 4)} : 𝒮 i D → D ⊆ Ω i
  exists_ball_subset {i : ι} {D : Set (Coord 4)} : 𝒮 i D →
    ∃ r > 0, ∃ D₁ D₂, 𝒮 i D₁ ∧ 𝒮 i D₂ ∧ ∀ z ∈ D, ball z r ⊆ D₁ ∪ D₂

variable (e e') in
/-- The parts of the charts are such a family. -/
theorem isNormFamily_isPart : IsNormFamily A.domain (IsPart e e') where
  isOpen := A.isOpen_domain
  measurableSet h := h.measurableSet
  subset h := h.subset
  exists_ball_subset h := h.exists_ball_subset

/-- **Products with a parallel section**: if `q` is bounded by one and solves `dq = (b + w) q`, with
`b` bounded together with its derivatives and `w` in `L²_k`, then `w q` lies in `L²_k`. -/
theorem IsNormFamily.exists_tendsto_apply [FiniteDimensional ℝ F] {ι : Type*}
    {Ω : ι → Set (Coord 4)} {𝒮 : ι → Set (Coord 4) → Prop} (h𝒮 : IsNormFamily Ω 𝒮) (hk : 3 ≤ k)
    {q : ι → Coord 4 → F} (hq : ∀ i, ContDiffOn ℝ 1 (q i) (Ω i)) (hq1 : ∀ i, ∀ z ∈ Ω i, ‖q i z‖ ≤ 1)
    {b w : ι → Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F} (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (Ω i))
    (hbD : ∀ i D, 𝒮 i D → ∀ j, ∃ c : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (b i) z‖ ≤ c)
    (hd : ∀ i, ∀ z ∈ Ω i, fderiv ℝ (q i) z = (b i z + w i z) (q i z))
    {v : ℕ → ι → Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F} (hv : ∀ n i, ContDiffOn ℝ ∞ (v n i) (Ω i))
    (hv0 : ∀ n i, ∀ z ∉ Ω i, v n i z = 0) (hvD : ∀ n i D, 𝒮 i D → normSq 0 k D (v n i) < ⊤)
    (h : ∀ i z, Tendsto (fun n => v n i z) atTop (𝓝 (w i z)))
    (h' : ∀ i D, 𝒮 i D →
      Tendsto (fun n : ℕ × ℕ => normSq 0 k D (v n.1 i - v n.2 i)) atTop (𝓝 0)) :
    ∃ p : ℕ → ι → Coord 4 → F, (∀ n i, ContDiff ℝ ∞ (p n i)) ∧
      (∀ i z, Tendsto (fun n => v n i z (p n i z)) atTop (𝓝 (w i z (q i z)))) ∧
      ∀ i D, 𝒮 i D → Tendsto (fun n : ℕ × ℕ => normSq 0 k D ((fun z => v n.1 i z (p n.1 i z)) -
        fun z => v n.2 i z (p n.2 i z))) atTop (𝓝 0) := by
  set Q : ι → Coord 4 → F := fun i => (Ω i).indicator (q i)
  have hQ1 (i : ι) : EqOn (Q i) (q i) (Ω i) := fun z hz => indicator_of_mem hz _
  have hQ2 (i : ι) : ContDiffOn ℝ 1 (Q i) (Ω i) := (hq i).congr (hQ1 i)
  have hQ (i : ι) : LocallyIntegrable (Q i) := by
    refine (memLp_top_of_bound ((aestronglyMeasurable_indicator_iff
      (h𝒮.isOpen i).measurableSet).2 ((hq i).continuousOn.aestronglyMeasurable
        (h𝒮.isOpen i).measurableSet)) 1 (ae_of_all _ fun z => ?_)).locallyIntegrable le_top
    by_cases hz : z ∈ Ω i
    · exact (congrArg norm (hQ1 i hz)).trans_le (hq1 i z hz)
    · simp [indicator_of_notMem hz]
  refine ⟨fun n i => mollify volume (1 / (n + 1)) (Q i), fun n i =>
    contDiff_mollify (by positivity) (hQ i), fun i z => ?_, fun i D hD => ?_⟩
  · by_cases hz : z ∈ Ω i
    · have h1 := tendsto_mollify (hQ i) ((hQ2 i).continuousOn.continuousAt
        ((h𝒮.isOpen i).mem_nhds hz))
      rw [hQ1 i hz] at h1
      exact (isBoundedBilinearMap_apply.continuous.tendsto (w i z, q i z)).comp
        ((h i z).prodMk_nhds h1)
    · have h1 : w i z = 0 := tendsto_nhds_unique (h i z) (by simp only [hv0 _ i z hz,
        tendsto_const_nhds])
      simp [h1, hv0 _ i z hz]
  · obtain ⟨R, hR, D₁, D₂, h1, h2, h3⟩ := h𝒮.exists_ball_subset hD
    have hs : D₁ ∪ D₂ ⊆ Ω i := union_subset (h𝒮.subset h1) (h𝒮.subset h2)
    have hm : MeasurableSet (D₁ ∪ D₂) := (h𝒮.measurableSet h1).union (h𝒮.measurableSet h2)
    have h4 : Tendsto (fun n : ℕ × ℕ => normSq 0 k (D₁ ∪ D₂) (v n.1 i - v n.2 i)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (h' i D₁ h1).add (h' i D₂ h2))
          (fun _ => zero_le) fun n => normSq_union_le k D₁ D₂ _
    obtain ⟨K', hK'⟩ := exists_normSq_le_of_tendsto (h𝒮.isOpen i) hs hm (fun n => hv n i)
      (fun n => (normSq_union_le k D₁ D₂ _).trans_lt (ENNReal.add_lt_top.2
        ⟨hvD n i D₁ h1, hvD n i D₂ h2⟩)) h4
    obtain ⟨B, hB⟩ := exists_normSq_ball_le (D := D₁ ∪ D₂) (a := b i) (fun j => by
      obtain ⟨c₁, hc₁⟩ := hbD i D₁ h1 j
      obtain ⟨c₂, hc₂⟩ := hbD i D₂ h2 j
      exact ⟨max c₁ c₂, fun z hz => hz.elim (fun hz => (hc₁ z hz).trans (le_max_left _ _))
        fun hz => (hc₂ z hz).trans (le_max_right _ _)⟩) k (3 * (R / 4))
    refine tendsto_normSq_apply_mollify (v := fun n => v n i) hk (r := R / 4) (by positivity)
      (K := 4 * (B + K')) (h𝒮.isOpen i) hs (h𝒮.measurableSet hD) hm (hQ i) (fun z hz x hx => ?_)
        (fun n => hv n i) hK' h4
    have h5 : ball x (3 * (R / 4)) ⊆ D₁ ∪ D₂ :=
      (ball_subset_ball' (by linarith [mem_ball.1 hx])).trans (h3 z hz)
    refine ⟨(ball_subset_ball (by linarith)).trans h5, _, _, isSobolevParallel_ball (h5.trans hs)
      (hQ2 i) (fun z hz => ?_) (fun z hz => ?_) (fun m => (hb i).add (hv m i)) (fun m => ?_)
        fun z _ => tendsto_const_nhds.add (h i z)⟩
    · rw [hQ1 i hz]
      exact hq1 i z hz
    · rw [hQ1 i hz, ((hQ1 i).eventuallyEq_of_mem ((h𝒮.isOpen i).mem_nhds hz)).fderiv_eq]
      exact hd i z hz
    · refine (normSq_add_le (h𝒮.isOpen i) (h5.trans hs) measurableSet_ball 0 k (hb i)
        (hv m i)).trans ?_
      push_cast
      gcongr
      exacts [hB x h5, (Finset.sum_le_sum fun j _ => lintegral_mono_set h5).trans (hK' m)]

end FarTopology.Excision
