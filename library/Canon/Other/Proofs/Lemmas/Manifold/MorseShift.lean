import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Family

/-!
# Critical values along a moving family

In a smooth family of functions, a non-degenerate critical point moves at most linearly in the
parameter, so its critical value moves, to first order, by the derivative in the parameter. On a
compact set all critical values near a given one then pass to the side given by that derivative.

## Main results

* `Canon.eventually_criticalValue_lt`: the critical values near `c` fall below `c` as the
  parameter grows.
* `Canon.eventually_ne_criticalValue`: a regular value stays regular.
* `Canon.exists_regular_band`: for a small parameter the band above some level below `c` is regular.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A critical point of a slice near a non-degenerate one of the slice at zero has, for a positive
parameter, a smaller value, if the value falls with the parameter there. -/
theorem eventually_slice_critical_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : ℝ × E → ℝ} {p₀ : E} (hG : ContDiffAt ℝ 2 G (0, p₀))
    (h1 : fderiv ℝ (fun y => G (0, y)) p₀ = 0)
    (h2 : Injective (fderiv ℝ (fderiv ℝ fun y => G (0, y)) p₀))
    (ha : deriv (fun t => G (t, p₀)) 0 < 0) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), p₀), 0 < q.1 → fderiv ℝ (fun y => G (q.1, y)) q.2 = 0 →
      G q < G (0, p₀) := by
  set q₀ : ℝ × E := (0, p₀)
  set D1 : ℝ × E → E →L[ℝ] ℝ := fun q => (fderiv ℝ G q).comp (.inr ℝ ℝ E)
  have hev : ∀ᶠ q in 𝓝 q₀, fderiv ℝ (fun y => G (q.1, y)) q.2 = D1 q :=
    (hG.eventually (by simp)).mono fun q hq => (HasFDerivAt.comp (g := G) q.2
      (hq.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right
        (𝕜 := ℝ) q.1 q.2)).fderiv
  have hD1 : ContDiffAt ℝ 1 D1 q₀ :=
    (hG.fderiv_right (m := 1) le_rfl).clm_comp contDiffAt_const
  obtain ⟨C, s, hs, hLip⟩ := hD1.exists_lipschitzOnWith
  -- the critical set of the slice at zero is approached linearly
  set φ : E → E →L[ℝ] ℝ := fderiv ℝ fun y => G (0, y)
  have hslice : ContDiffAt ℝ 2 (fun y => G (0, y)) p₀ :=
    hG.comp p₀ (contDiffAt_const.prodMk contDiffAt_id)
  have hφ : HasFDerivAt φ (fderiv ℝ φ p₀) p₀ :=
    ((hslice.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨κ, hκ, hanti⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ φ p₀).toLinearMap
    (LinearMap.ker_eq_bot.2 h2)
  have hκ' : 0 < (κ : ℝ) := NNReal.coe_pos.2 hκ
  have hanti' : ∀ v, ‖v‖ ≤ κ * ‖fderiv ℝ φ p₀ v‖ := fun v => by
    simpa using hanti.le_mul_dist v 0
  -- the first order term in the parameter
  have hA : HasFDerivAt G (fderiv ℝ G q₀) q₀ := (hG.differentiableAt (by simp)).hasFDerivAt
  have hA0 : ∀ v, fderiv ℝ G q₀ (0, v) = 0 := fun v => by
    have := DFunLike.congr_fun (hev.self_of_nhds.symm.trans h1) v
    simpa [D1] using this
  have hA1 : fderiv ℝ G q₀ (1, 0) = deriv (fun t => G (t, p₀)) 0 := by
    have h : HasDerivAt (fun t : ℝ => (t, p₀)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p₀)
    exact (hA.comp_hasDerivAt (0 : ℝ) h).deriv.symm
  set a := deriv (fun t => G (t, p₀)) 0
  set B : ℝ := 1 + 2 * κ * C
  have hB : 0 < B := by positivity
  have hsmall := hA.isLittleO.def (show 0 < -a / (2 * B) by have := neg_pos.2 ha; positivity)
  have hφs := ((continuous_snd.tendsto' q₀ p₀ rfl).eventually
    (hφ.isLittleO.def (show 0 < 1 / (2 * (κ : ℝ)) by positivity)))
  have hback : Tendsto (fun q : ℝ × E => ((0 : ℝ), q.2)) (𝓝 q₀) (𝓝 q₀) :=
    (Continuous.tendsto' (by fun_prop) q₀ q₀ rfl)
  filter_upwards [hev, hback.eventually hev, hsmall, hφs, hs, hback.eventually hs]
    with q hq hq' hAq hφq hqs hqs' ht hcrit
  have hlip : ‖φ q.2‖ ≤ C * q.1 := by
    have h := hLip.dist_le_mul _ hqs' _ hqs
    rw [show D1 (0, q.2) = φ q.2 from hq'.symm, show D1 q = 0 from hq.symm.trans hcrit,
      dist_zero_right, Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos ht, max_eq_left ht.le] at h
    exact h
  have hmove : ‖q.2 - p₀‖ ≤ 2 * κ * C * q.1 := by
    rw [h1, sub_zero] at hφq
    have h := hanti' (q.2 - p₀)
    have h' : ‖fderiv ℝ φ p₀ (q.2 - p₀)‖ ≤ ‖φ q.2‖ + 1 / (2 * κ) * ‖q.2 - p₀‖ := by
      have := norm_le_norm_add_norm_sub (φ q.2) (fderiv ℝ φ p₀ (q.2 - p₀))
      linarith
    have h'' := (mul_le_mul_of_nonneg_left h' hκ'.le)
    have e : (κ : ℝ) * (1 / (2 * κ) * ‖q.2 - p₀‖) = ‖q.2 - p₀‖ / 2 := by field_simp
    have e' := mul_le_mul_of_nonneg_left hlip hκ'.le
    nlinarith
  have hnorm : ‖q - q₀‖ ≤ B * q.1 := by
    refine (norm_prod_le_iff.2 ⟨?_, ?_⟩)
    · simp only [Prod.fst_sub, q₀, sub_zero, Real.norm_eq_abs, abs_of_pos ht]
      nlinarith [show (0 : ℝ) ≤ 2 * κ * C from by positivity]
    · simp only [Prod.snd_sub, q₀, B]
      nlinarith
  have hlin : fderiv ℝ G q₀ (q - q₀) = q.1 * a := by
    have : q - q₀ = q.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), q.2 - p₀) := by
      ext <;> simp [q₀]
    rw [this, map_add, map_smul, hA0, hA1, add_zero, smul_eq_mul]
  rw [hlin, Real.norm_eq_abs] at hAq
  have h := (abs_le.1 (hAq.trans (mul_le_mul_of_nonneg_left hnorm
    (div_nonneg (neg_nonneg.2 ha.le) (by positivity))))).2
  have e : -a / (2 * B) * (B * q.1) = -a / 2 * q.1 := by field_simp
  nlinarith [mul_neg_of_neg_of_pos ha ht]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {F : ℝ → M → ℝ}

/-- Critical points of nearby members near a non-degenerate critical point of the member at zero
have smaller values, if the parameter is positive and the value falls with it there. -/
theorem eventually_criticalValue_lt_at (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {x : M} (hx : IsNondegenerateCriticalPoint I (F 0) x) (ha : deriv (fun t => F t x) 0 < 0) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x), 0 < z.1 → IsCriticalPoint I (F z.1) z.2 → F z.1 z.2 < F 0 x := by
  set c := extChartAt I x
  have hxI := hx.1
  have hU : IsOpen ((univ : Set ℝ) ×ˢ interior c.target) := isOpen_univ.prod isOpen_interior
  set G : ℝ × E → ℝ := fun q => F q.1 (c.symm q.2)
  have hG : ContDiffAt ℝ 2 G (0, c x) := by
    have h : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞ (fun q : ℝ × E ↦ (q.1, c.symm q.2))
        ((univ : Set ℝ) ×ˢ interior c.target) :=
      (contDiff_fst.contMDiff.contMDiffOn).prodMk
        ((contMDiffOn_extChartAt_symm x).comp contDiff_snd.contMDiff.contMDiffOn
          fun q hq ↦ (interior_subset (s := c.target) hq.2 : q.2 ∈ c.target))
    exact (((contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn h))).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffAt (hU.mem_nhds
        ⟨mem_univ _, mem_interior_iff_mem_nhds.2
          (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hxI))⟩)
  have hcx : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have hev := eventually_slice_critical_lt hG
    ((isCriticalPoint_iff_fderiv_eq_zero hxI
      ((contMDiff_member hF 0).mdifferentiableAt (by simp))).1 hx.2.2.1)
    ((injective_iff_map_eq_zero _).2 fun u hu ↦ hx.2.2.2 u fun v ↦ by
      simpa [chartHessian, G, c, comp_def] using DFunLike.congr_fun hu v)
    (by simpa [G, hcx] using ha)
  have he : chartAt H x ∈ IsManifold.maximalAtlas I ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas H x)
  have hc : Tendsto (fun z : ℝ × M ↦ (z.1, c z.2)) (𝓝 (0, x)) (𝓝 (0, c x)) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := c) (x := ((0 : ℝ), x))
      (continuousAt_extChartAt x) continuousAt_snd)
  filter_upwards [hc.eventually hev,
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) x),
    continuousAt_snd.eventually ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hxI)]
    with z hz hs hi ht hcrit
  have := hz ht ((isCriticalPoint_iff_fderiv_extend_eq_zero he (extChartAt_source I x ▸ hs) hi
    ((contMDiff_member hF z.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).1 hcrit)
  simpa [G, hcx, c.left_inv hs] using this

/-- If on a compact set of interior points the member at zero has in the band of half width `ε`
about `c` only non-degenerate critical points of value `c`, at which the value falls with the
parameter, then for small positive parameters all critical values in the band are below `c`. -/
theorem eventually_criticalValue_lt (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {C : Set M} (hC : IsCompact C) (hCI : C ⊆ I.interior M) {c ε : ℝ}
    (h : ∀ y ∈ C, IsCriticalPoint I (F 0) y → |F 0 y - c| ≤ ε →
      F 0 y = c ∧ IsNondegenerateCriticalPoint I (F 0) y ∧ deriv (fun t => F t y) 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ C, IsCriticalPoint I (F t) y → |F t y - c| ≤ ε → F t y < c := by
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ C,
      0 < t → IsCriticalPoint I (F t) y → |F t y - c| ≤ ε → F t y < c := by
    refine hC.eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hc : IsCriticalPoint I (F 0) y
    swap
    · exact (eventually_not_isCriticalPoint hF (hCI hy) hc).mono fun z hz _ h' => absurd h' hz
    by_cases hb : |F 0 y - c| ≤ ε
    · obtain ⟨hv, hnd, hd⟩ := h y hy hc hb
      exact (eventually_criticalValue_lt_at hF hnd hd).mono fun z hz ht hc' _ =>
        hv ▸ hz ht hc'
    · have : ∀ᶠ z in 𝓝 ((0 : ℝ), y), ε < |F z.1 z.2 - c| :=
        (((hF.continuous.sub continuous_const).abs.tendsto ((0 : ℝ), y)).eventually
          (Ioi_mem_nhds (not_le.1 hb)))
      exact this.mono fun z hz _ _ h' => absurd h' (not_le.2 hz)
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0 y hy
  exact ht y hy h0

omit [FiniteDimensional ℝ E] in
/-- A value that is regular on a compact set of interior points stays regular there. -/
theorem eventually_ne_criticalValue (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {C : Set M} (hC : IsCompact C) (hCI : C ⊆ I.interior M) {r : ℝ}
    (h : ∀ y ∈ C, IsCriticalPoint I (F 0) y → F 0 y ≠ r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ C, IsCriticalPoint I (F t) y → F t y ≠ r := by
  refine hC.eventually_forall_of_forall_eventually fun y hy => ?_
  by_cases hc : IsCriticalPoint I (F 0) y
  · exact ((hF.continuous.tendsto ((0 : ℝ), y)).eventually_ne (h y hy hc)).mono fun z hz _ => hz
  · exact (eventually_not_isCriticalPoint hF (hCI hy) hc).mono fun z hz h' => absurd h' hz

/-- Under the hypotheses of `eventually_criticalValue_lt`, the ends of the band are regular for all
parameters up to some `η > 0`, as small as wanted, and for `η` all levels from some level below `c`
to the upper end are regular. -/
theorem exists_regular_band [T2Space M] (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {C : Set M} (hC : IsCompact C) (hCI : C ⊆ I.interior M) {c ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ C, IsCriticalPoint I (F 0) y → |F 0 y - c| ≤ ε →
      F 0 y = c ∧ IsNondegenerateCriticalPoint I (F 0) y ∧ deriv (fun t => F t y) 0 < 0)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η ∈ Ioc 0 η₀, (∀ t ∈ Icc 0 η, ∀ y ∈ C, IsCriticalPoint I (F t) y →
        F t y ≠ c - ε ∧ F t y ≠ c + ε) ∧
      ∃ r ∈ Ioo (c - ε) c, ∀ y ∈ C, IsCriticalPoint I (F η) y → F η y ∉ Icc r (c + ε) := by
  have hend : ∀ e, |e - c| = ε → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ C, IsCriticalPoint I (F t) y →
      F t y ≠ e := fun e he => eventually_ne_criticalValue hF hC hCI fun y hy hc heq => by
    have hv := (h y hy hc (by rw [heq, he])).1
    rw [← heq, hv, sub_self, abs_zero] at he
    exact hε.ne he
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff.1 ((hend (c - ε) (by simp [abs_of_pos hε])).and
    (hend (c + ε) (by simp [abs_of_pos hε])))
  obtain ⟨η, hη, hη0, hηδ'⟩ := ((eventually_criticalValue_lt hF hC hCI h).and
    (Ioo_mem_nhdsGT (lt_min hδ hη₀))).exists
  obtain ⟨hηδ, hηη₀⟩ := lt_min_iff.1 hηδ'
  refine ⟨η, ⟨hη0, hηη₀.le⟩, fun t ht y hy hc => ?_, ?_⟩
  · have := hδe (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    exact ⟨this.1 y hy hc, this.2 y hy hc⟩
  set K : Set M := {y ∈ C | IsCriticalPoint I (F η) y ∧ |F η y - c| ≤ ε}
  have hηc : Continuous (F η) := (contMDiff_member hF η).continuous
  have hK : IsCompact K := by
    refine hC.of_isClosed_subset ?_ fun y hy => hy.1
    have hA : IsClosed {y | y ∈ C ∧ |F η y - c| ≤ ε} :=
      hC.isClosed.inter (isClosed_le (hηc.sub continuous_const).abs continuous_const)
    refine closure_subset_iff_isClosed.1 fun y hy => ?_
    obtain ⟨hyC, hyb⟩ := hA.closure_subset_iff.2 (fun z (hz : z ∈ K) => ⟨hz.1, hz.2.2⟩) hy
    refine ⟨hyC, by_contra fun hne => ?_, hyb⟩
    obtain ⟨V, hV, hVy⟩ := Filter.eventually_iff_exists_mem.1
      (((continuous_const.prodMk continuous_id
      : Continuous fun z : M => (η, z)).tendsto y).eventually
        (eventually_not_isCriticalPoint hF (hCI hyC) hne))
    obtain ⟨z, hzV, hzK⟩ := mem_closure_iff_nhds.1 hy V hV
    exact hVy z hzV hzK.2.1
  have hlt : ∀ v ∈ F η '' K, v < c := by
    rintro _ ⟨y, hy, rfl⟩
    exact hη y hy.1 hy.2.1 hy.2.2
  obtain ⟨r, hr, hrK⟩ : ∃ r ∈ Ioo (c - ε) c, ∀ v ∈ F η '' K, v < r := by
    rcases (F η '' K).eq_empty_or_nonempty with he | hne
    · exact ⟨c - ε / 2, ⟨by linarith, by linarith⟩, fun v hv => by simp [he] at hv⟩
    · obtain ⟨v₀, hv₀, hmax⟩ := (hK.image hηc).exists_isGreatest hne
      obtain ⟨r, hr₁, hr₂⟩ := exists_between (max_lt (hlt v₀ hv₀) (sub_lt_self c hε))
      exact ⟨r, ⟨(le_max_right _ _).trans_lt hr₁, hr₂⟩,
        fun v hv => (hmax hv).trans_lt ((le_max_left _ _).trans_lt hr₁)⟩
  refine ⟨r, hr, fun y hy hc hv => (hrK _ ⟨y, ⟨hy, hc, ?_⟩, rfl⟩).not_ge hv.1⟩
  exact abs_le.2 ⟨by linarith [hv.1, hr.1], by linarith [hv.2]⟩

end Canon

end
