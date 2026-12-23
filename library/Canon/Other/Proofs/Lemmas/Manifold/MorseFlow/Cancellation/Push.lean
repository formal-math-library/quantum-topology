import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.PushField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence

/-!
# Pushing a branch away

In a chart about the closure of a branch from a source `p` to a saddle `q` of index one the field
is pushed down the axis in a thin tube until it has no zero there. An orbit that meets the tube
stays in it for a bounded time, and backwards it leaves through the end beyond the saddle and goes
to the other source `p'` without returning. So the new flow has linear zeros and branches to
extrema, and `p` and `q` are no longer zeros.

## Main results

* `CancellingChart.exists_crossing`: the pushed field, whose orbits cross the tube once;
* `CancellingChart.exists_cancel`: the flow with `p` and `q` cancelled.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A function with positive derivative is eventually smaller just before. -/
theorem eventually_nhdsLT_lt_of_hasDerivAt {g : ℝ → ℝ} {a g' : ℝ} (h : HasDerivAt g g' a)
    (hg : 0 < g') : ∀ᶠ r in 𝓝[<] a, g r < g a := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono a fun _ hx => ne_of_lt hx)).eventually (eventually_gt_nhds hg),
    self_mem_nhdsWithin] with r hr hra
  rw [slope_def_field, div_pos_iff] at hr
  rcases hr with hr | hr <;> linarith [mem_Iio.1 hra, hr.1, hr.2]

namespace CancellingChart

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q p' : M.carrier}

/-- A field equal to the given one off the thin tube, without zero in the tube, whose orbits
through the tube come from the other source and finally leave it. -/
theorem exists_crossing (P : CancellingChart H p q p') (hq : q ∈ H.zeros 1)
    (hp' : p' ∈ H.zeros 0) (hne : p ≠ p') :
    ∃ δ X' ψ, 0 < δ ∧ δ ≤ P.radius ∧ IsFlowOf ψ X' ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧
      (∀ x ∉ P.region δ, X' x = H.field x) ∧ (∀ x ∈ P.region δ, X' x ≠ 0) ∧
      (∀ x t, ψ t x ∈ P.region δ → Tendsto (fun r => ψ r x) atBot (𝓝 p')) ∧
      ∀ x, ∃ t₀, ∀ t, t₀ ≤ t → ψ t x ∉ P.region δ := by
  obtain ⟨δ, hδ, hδη, hfr, hend'⟩ := P.exists_size hq hp' hne
  obtain ⟨w, K₀, L, κ, hwc, hK₀c, hK₀, hK₀0, hw0, hperpw, hL, hκ, hκ'⟩ :=
    P.exists_axialPush hδ hδη
  set e := P.chart
  set η := P.radius
  have hη := P.radius_pos
  set v := chartVelocity e H.field
  set K := P.core δ
  have hKtube : K ⊆ cancellingTube η := P.core_subset_tube hδη
  have hKt : K ⊆ e.target := P.core_subset_target hδη
  set Z := chartPush e w
  set X' := fun x => H.field x + Z x
  have hX' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) M.carrier) :=
    H.contMDiff_field.add_section (contMDiff_chartPush P.mem_atlas hwc (hK₀.trans hKt) hK₀c hw0)
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hX'
  set KM := P.region δ
  have hKM : IsCompact KM := P.isCompact_region hδη
  have hmemK : ∀ {x}, x ∈ KM → x ∈ e.source ∧ e x ∈ K := fun h => (P.mem_region_iff hδη).1 h
  have hKmem : ∀ {x}, x ∈ e.source → e x ∈ K → x ∈ KM := fun {x} hx h =>
    ⟨e x, h, e.left_inv hx⟩
  have hout : ∀ {x}, x ∉ KM → X' x = H.field x := fun {x} hx => by
    simp only [X', Z]
    rw [chartPush_eq_zero hw0 (fun ⟨y, hy, hyx⟩ => hx ⟨y, hK₀ hy, hyx⟩), add_zero]
  have hvel : ∀ y ∈ K, chartVelocity e X' y = v y + w y := fun y hy => by
    have hs := e.map_target (hKt hy)
    have hd : differential (𝓡 3) (𝓡 3) e (e.symm y) (Z (e.symm y)) = w y :=
      (differential_chartPush (e := e) P.mem_atlas w hs).trans (congrArg w (e.right_inv (hKt hy)))
    simp only [v, chartVelocity, X', map_add, hd]
  have hzero : ∀ x ∈ KM, X' x ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩ h0
    have h1 : v y + w y = 0 := by rw [← hvel y hy, chartVelocity, h0, map_zero]
    have h2 := hκ' y hy
    rw [← hperpw] at h2
    simp [h1, perp] at h2
    linarith
  obtain ⟨T, hT, hleave⟩ := P.exists_leave_time hδη hδ hψ hL hκ fun y hy => by
    rw [hvel y hy, hperpw]
    exact hκ' y hy
  -- once out backwards, an orbit goes to the other source
  have hback : ∀ y ∈ KM, ∀ s < 0, ψ s y ∉ KM →
      Tendsto (fun t => ψ t y) atBot (𝓝 p') ∧ ∀ r ≤ s, ψ r y ∉ KM := by
    intro y hy s hs hsy
    have hcy : Continuous fun r => ψ r y :=
      hψ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨r₀, ⟨hr₀, hr₀K⟩, hleast⟩ :=
      (isCompact_Icc.inter_right (hKM.isClosed.preimage hcy) (s := Icc s 0)).exists_isLeast
        ⟨0, right_mem_Icc.2 hs.le, by change ψ 0 y ∈ KM; rwa [hψ.map_zero]⟩
    have hsr : s < r₀ := lt_of_le_of_ne hr₀.1 fun h => hsy (h ▸ hr₀K)
    obtain ⟨hzs, hzK⟩ := hmemK hr₀K
    have hc := hψ.hasDerivAt_chart P.mem_atlas hzs
    have hcc : ∀ {g : Space → ℝ}, Continuous g → ContinuousAt (fun r => g (e (ψ r y))) r₀ :=
      fun hg => hg.continuousAt.comp hc.continuousAt
    rw [hvel _ hzK] at hc
    have hwd : ∀ᶠ r in 𝓝[<] r₀, ‖perp (e (ψ r y))‖ ≤ δ := by
      rcases hzK.2.lt_or_eq with h | h
      · exact nhdsWithin_le_nhds
          (((hcc continuous_perp.norm).eventually_lt continuousAt_const h).mono fun r hr => hr.le)
      · have h2 := (hasDerivAt_perp hc).norm_sq
        rw [hperpw] at h2
        refine (eventually_nhdsLT_lt_of_hasDerivAt h2 (mul_pos two_pos (P.inner_pos _ (hKtube hzK)
          fun h' => by rw [h', norm_zero] at h; linarith))).mono fun r hr => ?_
        rw [h] at hr
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 hr.le
    have htd : ∀ᶠ r in 𝓝[<] r₀, -(η / 2) ≤ e (ψ r y) 0 := by
      rcases hzK.1.1.lt_or_eq with h | h
      · exact nhdsWithin_le_nhds ((continuousAt_const.eventually_lt
          (hcc (g := fun z => z 0) (by fun_prop)) h).mono fun r hr => hr.le)
      · have hneg : v (e (ψ r₀ y)) 0 < 0 := hfr _ hzK h.symm
        have hw : w (e (ψ r₀ y)) = 0 := hw0 _ fun h' => by linarith [(hK₀0 _ h').1]
        rw [hw, add_zero] at hc
        refine (eventually_nhdsLT_lt_of_hasDerivAt (g := fun r => -(e (ψ r y) 0))
          ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt r₀ hc).neg
          (by simpa using hneg)).mono fun r hr => ?_
        linarith
    have hend : e (ψ r₀ y) 0 = 4 + η / 2 := by
      refine le_antisymm hzK.1.2 (not_lt.1 fun h => ?_)
      have hup : ∀ᶠ r in 𝓝[<] r₀, e (ψ r y) 0 ≤ 4 + η / 2 :=
        nhdsWithin_le_nhds (((hcc (g := fun z => z 0) (by fun_prop)).eventually_lt
          continuousAt_const h).mono fun r hr => hr.le)
      have hsrc : ∀ᶠ r in 𝓝[<] r₀, ψ r y ∈ e.source :=
        nhdsWithin_le_nhds (hcy.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hzs))
      obtain ⟨r, ⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hr5⟩ :=
        ((((htd.and hup).and hwd).and hsrc).and (Ioo_mem_nhdsLT hsr)).exists
      have := hleast ⟨⟨hr5.1.le, hr5.2.le.trans hr₀.2⟩, hKmem hr4 ⟨⟨hr1, hr2⟩, hr3⟩⟩
      linarith [hr5.2]
    set z := ψ r₀ y
    set u := e z
    obtain ⟨hzlim, hflow⟩ := hend' z hr₀K hend
    have hz0 : X' z = H.field z := by
      simp only [X', Z]
      rw [chartPush_eq_zero hw0 (x := z) ?_, add_zero]
      rintro ⟨y', hy', hyz⟩
      rw [show u = y' by simp [u, ← hyz, e.right_inv (hK₀.trans hKt hy')]] at hend
      linarith [(hK₀0 _ hy').2]
    have hagree : ∀ r ≤ 0, ψ r z = H.flow r z := by
      intro r hr
      have hopen : ∀ᶠ r' in 𝓝 (0 : ℝ), H.flow r' z ∈ (e.symm '' K₀)ᶜ := by
        refine (H.isFlow.contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
          ((hK₀c.image_of_continuousOn
            (e.continuousOn_symm.mono (hK₀.trans hKt))).isClosed.isOpen_compl.mem_nhds ?_)
        change H.flow 0 z ∈ (e.symm '' K₀)ᶜ
        rw [H.isFlow.map_zero]
        rintro ⟨y', hy', hyz⟩
        rw [show u = y' by simp [u, ← hyz, e.right_inv (hK₀.trans hKt hy')]] at hend
        linarith [(hK₀0 _ hy').2]
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hopen
      refine H.isFlow.eqOn_of_forall_eq hψ hX' (a := r - 1) (b := ε) ⟨by linarith, hε⟩
        (fun t ht => ?_) ⟨by linarith, by linarith⟩
      simp only [X', Z]
      rw [chartPush_eq_zero hw0 (x := H.flow t z) ?_, add_zero]
      intro hmem
      rcases lt_or_ge t 0 with h | h
      · exact hflow t h (image_mono hK₀ hmem)
      · exact hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h]; exact ht.2) hmem
    have hshift : ∀ t, ψ t y = ψ (t - r₀) z := fun t => by
      change _ = ψ (t - r₀) (ψ r₀ y)
      rw [← hψ.map_add, sub_add_cancel]
    refine ⟨?_, fun r hr hrK => ?_⟩
    · refine ((hzlim.comp (tendsto_atBot_add_const_right atBot (-r₀) tendsto_id))).congr' ?_
      filter_upwards [eventually_le_atBot r₀] with t ht
      rw [hshift t, hagree _ (by linarith)]
      simp [sub_eq_add_neg]
    · rw [hshift r, hagree _ (by linarith)] at hrK
      exact hflow _ (by linarith) hrK
  have hexit : ∀ y ∈ KM, ∃ s < 0, ψ s y ∉ KM := by
    intro y hy
    obtain ⟨r, hr, hrK⟩ := hleave (ψ (-T) y)
    rw [← hψ.map_add] at hrK
    refine ⟨r + -T, lt_of_le_of_ne (by linarith [hr.2]) fun h => hrK ?_, hrK⟩
    rw [h, hψ.map_zero]
    exact hy
  have hpast : ∀ x t, ψ t x ∈ KM → Tendsto (fun r => ψ r x) atBot (𝓝 p') := by
    intro x t ht
    obtain ⟨s, hs, hsK⟩ := hexit _ ht
    refine ((hback _ ht s hs hsK).1.comp
      (tendsto_atBot_add_const_right atBot (-t) tendsto_id)).congr fun r => ?_
    change ψ (r + -t) (ψ t x) = ψ r x
    rw [← hψ.map_add, neg_add_cancel_right]
  have hfuture : ∀ x, ∃ t₀, ∀ t, t₀ ≤ t → ψ t x ∉ KM := by
    intro x
    by_cases h : ∃ t, ψ t x ∈ KM
    · obtain ⟨t₀, ht₀⟩ := h
      obtain ⟨r, hr, hrK⟩ := hleave (ψ t₀ x)
      rw [← hψ.map_add] at hrK
      refine ⟨r + t₀, fun t ht hK => ?_⟩
      have hlt : r + t₀ < t := lt_of_le_of_ne ht fun h => hrK (h ▸ hK)
      have := (hback _ hK (r + t₀ - t) (by linarith) (by
        rwa [← hψ.map_add, sub_add_cancel])).2 (t₀ - t) (by linarith [hr.1])
      rw [← hψ.map_add, sub_add_cancel] at this
      exact this ht₀
    · exact ⟨0, fun t _ => fun h' => h ⟨t, h'⟩⟩
  exact ⟨δ, X', ψ, hδ, hδη, hψ, hX', fun x hx => hout hx, hzero, hpast, hfuture⟩

open Classical in
/-- A source and a saddle of index one joined by a branch cancel when the other branch into the
saddle comes from another source, and the field changes only in the tube. -/
theorem exists_cancel (P : CancellingChart H p q p') (hp : p ∈ H.zeros 0) (hq : q ∈ H.zeros 1)
    (hp' : p' ∈ H.zeros 0) (hne : p ≠ p') (hH : H.HasBranchesToExtrema) :
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧
      EqOn H'.field H.field (P.chart.symm '' cancellingTube P.radius)ᶜ ∧
      H'.zeros 0 = (H.zeros 0).erase p ∧
      H'.zeros 1 = (H.zeros 1).erase q ∧ ∀ i, 2 ≤ i → H'.zeros i = H.zeros i := by
  obtain ⟨δ, X', ψ, hδ, hδη, hψ, hX', hout', hzero, hpast, hfuture⟩ :=
    P.exists_crossing hq hp' hne
  set KM := P.region δ
  have hout : ∀ {x}, x ∉ KM → X' x = H.field x := fun {x} hx => hout' x hx
  have hKM : IsCompact KM := P.isCompact_region hδη
  have hnever : ∀ x, (∀ t, ψ t x ∉ KM) → ∀ t, H.flow t x = ψ t x := fun x h t =>
    hψ.eq_of_forall_eq H.isFlow H.contMDiff_field (fun t => (hout (h t)).symm) t
  have hzpq : ∀ x, H.field x = 0 → x ∈ KM → x = p ∨ x = q := by
    rintro _ h0 ⟨y, hy, rfl⟩
    exact P.eq_or_eq_of_field_eq_zero (P.core_subset_tube hδη hy) h0
  obtain ⟨hpK, hqK⟩ := P.region_mem_nhds hδ hδη
  have hrest : ∀ {z : M.carrier}, H.field z = 0 → z ≠ p → z ≠ q → z ∉ KM := fun {z} h0 hzp hzq hK =>
    (hzpq z h0 hK).elim hzp hzq
  have hforward : ∀ x, ∃ z, X' z = 0 ∧ Tendsto (fun t => ψ t x) atTop (𝓝 z) := by
    intro x
    obtain ⟨t₀, ht₀⟩ := hfuture x
    set x' := ψ (t₀ + 1) x
    have hagree : ∀ t, 0 ≤ t → H.flow t x' = ψ t x' := fun t ht =>
      hψ.eqOn_of_forall_eq H.isFlow H.contMDiff_field (a := -1) (b := t + 1)
        ⟨by norm_num, by linarith⟩ (fun r hr => by
          refine (hout ?_).symm
          change ψ r (ψ (t₀ + 1) x) ∉ KM
          rw [← hψ.map_add]
          exact ht₀ _ (by linarith [hr.1])) ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hlim⟩ := H.exists_tendsto_atTop x'
    have hlim' : Tendsto (fun t => ψ t x') atTop (𝓝 z) :=
      hlim.congr' ((eventually_ge_atTop 0).mono hagree)
    have hxlim : Tendsto (fun t => ψ t x) atTop (𝓝 z) :=
      (hlim'.comp (tendsto_atTop_add_const_right atTop (-(t₀ + 1)) tendsto_id)).congr fun r => by
        change ψ (r + -(t₀ + 1)) (ψ (t₀ + 1) x) = ψ r x
        rw [← hψ.map_add, neg_add_cancel_right]
    have hnK : KM ∉ 𝓝 z := fun hzK => by
      obtain ⟨t, ht, ht'⟩ := ((hxlim.eventually_mem hzK).and (eventually_ge_atTop t₀)).exists
      exact ht₀ t ht' ht
    refine ⟨z, (hout fun hzK => (hzpq z hz hzK).elim (fun h => hnK (h ▸ hpK))
      fun h => hnK (h ▸ hqK)).trans hz, hxlim⟩
  have hold : ∀ x, (∀ t, ψ t x ∉ KM) → ∀ z, Tendsto (fun t => H.flow t x) atBot (𝓝 z) →
      z ≠ p ∧ z ≠ q := by
    intro x h z hz
    have key : ∀ {a : M.carrier}, KM ∈ 𝓝 a → z ≠ a := fun {a} ha hza => by
      obtain ⟨t, ht⟩ := (hz.eventually_mem (hza ▸ ha)).exists
      exact h t (hnever x h t ▸ ht)
    exact ⟨key hpK, key hqK⟩
  have hp'K : p' ∉ KM := hrest ((H.isLinearZero _ _ hp').field_eq_zero) hne.symm
    fun h => LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one hp' (h ▸ hq) rfl
  have hbackward : ∀ x, ∃ z, X' z = 0 ∧ Tendsto (fun t => ψ t x) atBot (𝓝 z) := by
    intro x
    by_cases h : ∃ t, ψ t x ∈ KM
    · exact ⟨p', (hout hp'K).trans ((H.isLinearZero _ _ hp').field_eq_zero),
        hpast x _ h.choose_spec⟩
    · push Not at h
      obtain ⟨z, hz, hlim⟩ := H.exists_tendsto_atBot x
      obtain ⟨h1, h2⟩ := hold x h z hlim
      exact ⟨z, (hout (hrest hz h1 h2)).trans hz, hlim.congr (hnever x h)⟩
  have hzeros : ∀ {i : ℕ} {z : M.carrier}, z ∈ H.zeros i → (i = 0 → z ≠ p) → (i = 1 → z ≠ q) →
      z ∉ KM := by
    intro i z hz h0 h1
    have hzp : z ≠ p := by
      rintro rfl
      rcases i with _ | _ | i
      · exact h0 rfl rfl
      · exact LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one hp hz rfl
      · exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one (Nat.le_add_left 2 i) hp hz
    have hzq : z ≠ q := by
      rintro rfl
      rcases i with _ | _ | i
      · exact LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one hz hq rfl
      · exact h1 rfl rfl
      · exact LinearZeroFlow.notMem_zeros_of_le_one le_rfl (Nat.le_add_left 2 i) hq hz
    exact hrest ((H.isLinearZero _ _ hz).field_eq_zero) hzp hzq
  let zeros' : ℕ → Finset M.carrier := fun i =>
    if i = 0 then (H.zeros 0).erase p else if i = 1 then (H.zeros 1).erase q else H.zeros i
  have hmem' : ∀ {i z}, z ∈ zeros' i ↔ z ∈ H.zeros i ∧ (i = 0 → z ≠ p) ∧ (i = 1 → z ≠ q) := by
    intro i z
    simp only [zeros']
    split_ifs with h0 h1
    · subst h0; simp [and_comm]
    · subst h1; simp [and_comm]
    · simp [h0, h1]
  let H' : LinearZeroFlow M :=
    { field := X'
      flow := ψ
      zeros := zeros'
      isFlow := hψ
      contMDiff_field := hX'
      isLinearZero := fun i z hz => by
        obtain ⟨h, h0, h1⟩ := hmem'.1 hz
        exact (H.isLinearZero i z h).congr (eventually_of_mem
          (hKM.isClosed.isOpen_compl.mem_nhds (hzeros h h0 h1)) fun x hx => hout hx)
      exists_mem_zeros := fun x hx => by
        have hxK : x ∉ KM := fun h => hzero x h hx
        obtain ⟨i, hi⟩ := H.exists_mem_zeros x ((hout hxK).symm.trans hx)
        exact ⟨i, hmem'.2 ⟨hi, fun _ h => hxK (h ▸ mem_of_mem_nhds hpK),
          fun _ h => hxK (h ▸ mem_of_mem_nhds hqK)⟩⟩
      exists_tendsto_atBot := hbackward
      exists_tendsto_atTop := hforward }
  refine ⟨H', ⟨fun x q₁ hq₁ hx hlim => ?_, fun x q₂ hq₂ hx hlim => ?_⟩,
    fun x hx => hout fun hK => hx (image_mono (P.core_subset_tube hδη) hK), by simp [H', zeros'],
    by simp [H', zeros'], fun i hi => by
      simp only [H', zeros', if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega)]⟩
  · by_cases h : ∃ t, ψ t x ∈ KM
    · exact ⟨p', hmem'.2 ⟨hp', fun _ => hne.symm, by omega⟩, hpast x _ h.choose_spec⟩
    · push Not at h
      obtain ⟨z, hz, hz'⟩ := hH.1 x q₁ (hmem'.1 hq₁).1 hx
        (hlim.congr fun t => (hnever x h t).symm)
      exact ⟨z, hmem'.2 ⟨hz, fun _ => (hold x h z hz').1, by omega⟩, hz'.congr (hnever x h)⟩
  · obtain ⟨hq₂', -, -⟩ := hmem'.1 hq₂
    have h : ∀ t, ψ t x ∉ KM := fun t ht => by
      have := tendsto_nhds_unique hlim (hpast x t ht)
      exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one le_rfl hp' (this ▸ hq₂')
    obtain ⟨z, hz, hz'⟩ := hH.2 x q₂ hq₂' hx (hlim.congr fun t => (hnever x h t).symm)
    exact ⟨z, hmem'.2 ⟨hz, by omega, by omega⟩, hz'.congr (hnever x h)⟩

end CancellingChart

end Canon
