/-
The cusps of a punctured surface of finite area.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinate
import Canon.Lemmas.Teichmuller.Penner.CuspEndLift
import Canon.Surface.Punctured
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# The cusps of a punctured surface of finite area

Each puncture of a punctured surface with a complete hyperbolic structure of finite area has a
cusp coordinate: a punctured disc about it lifts to a map of the plane, and one turn of this disc
is a parabolic element of the group.

* `Teichmuller.IsUniformization.exists_isEndLift`: the lift of a punctured disc, and
  `Teichmuller.IsUniformization.exists_isEndLift_of_chart` of a given one.
* `Teichmuller.IsEndLift.exists_isCuspChart`: the coordinate it gives.
* `Teichmuller.IsUniformization.exists_isCuspChart`: a coordinate at each puncture.
-/

open UpperHalfPlane Topology MeasureTheory Set Filter
open scoped MatrixGroups

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)}
  {p : ℍ → S} {ι : S → Sbar} {v : Sbar}

/-- The completion of a punctured surface is a Hausdorff space. -/
theorem t2Space_of_isPuncturedSurface {g n : ℕ} (hι : Surface.IsPuncturedSurface ι g n) :
    T2Space Sbar := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := hι.1
  exact T2Space.of_injective_continuous e.injective e.continuous

/-- Every point of the completion of a punctured surface has plane neighbourhoods. -/
theorem exists_chart_of_isPuncturedSurface {g n : ℕ} (hι : Surface.IsPuncturedSurface ι g n)
    {x : Sbar} {U : Set Sbar} (hU : U ∈ 𝓝 x) :
    ∃ E : ℂ → Sbar, IsOpenEmbedding E ∧ E 0 = x ∧ range E ⊆ U := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hι.1
  have hempty : ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard g)))ᶜ = univ := by
    rw [Finset.card_eq_zero.1 hP]
    simp
  let e' : Sbar ≃ₜ Surface.standard g :=
    e.trans ((Homeomorph.setCongr hempty).trans (Homeomorph.Set.univ _))
  have hpl : Surface.IsPlanarAt (e' x) := Surface.StandardModel.exists_chart g (e' x)
  obtain ⟨φ, hφ, hφ0, hφU⟩ := hpl.exists_isOpenEmbedding_complex (U := e'.symm ⁻¹' U)
    (e'.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e'.symm_apply_apply]))
  refine ⟨e'.symm ∘ φ, e'.symm.isOpenEmbedding.comp hφ, ?_, ?_⟩
  · rw [Function.comp_apply, hφ0, e'.symm_apply_apply]
  · rintro _ ⟨z, rfl⟩
    exact hφU (mem_range_self z)

/-- A given punctured disc at a puncture lifts to the upper half-plane through a given point over
it. -/
theorem IsUniformization.exists_isEndLift_of_chart (hp : IsUniformization Δ p)
    (hι : IsOpenEmbedding ι) (hv : v ∉ range ι) {E : ℂ → Sbar} (hE : IsOpenEmbedding E)
    (hE0 : E 0 = v) (hmem : ∀ z : ℂ, E (Complex.exp z) ∈ range ι) {z₀ : ℂ} {u₀ : ℍ}
    (h₀ : ι (p u₀) = E (Complex.exp z₀)) :
    ∃ (γ : SL(2, ℝ)) (Φ : ℂ → ℍ), IsEndLift Δ p ι v E γ Φ ∧ Φ z₀ = u₀ := by
  choose ρ hρ using hmem
  have hρc : Continuous ρ := by
    rw [hι.isInducing.continuous_iff]
    simpa only [Function.comp_def, hρ] using hE.continuous.comp Complex.continuous_exp
  have hρo : IsOpenMap ρ := by
    intro U hU
    have : ρ '' U = ι ⁻¹' ((fun z => E (Complex.exp z)) '' U) := by
      ext x
      refine ⟨?_, fun ⟨z, hz, e⟩ => ⟨z, hz, hι.injective ((hρ z).trans e)⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hρ z).symm⟩
    rw [this]
    exact ((hE.isOpenMap.comp Complex.isOpenMap_exp) U hU).preimage hι.continuous
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hu₀ : p u₀ = ρ z₀ := hι.injective (h₀.trans (hρ z₀).symm)
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨ρ, hρc⟩ z₀ u₀ hu₀
  have hΦz : ∀ z, p (Φ z) = ρ z := fun z => congrFun hΦ z
  have hper : ∀ z : ℂ, ρ (z + 2 * Real.pi * Complex.I) = ρ z := fun z =>
    hι.injective (by rw [hρ, hρ, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  obtain ⟨γ, hγ, hγu⟩ := (hp.2.2.2 (Φ 0) (Φ (0 + 2 * Real.pi * Complex.I))).1
    (by rw [hΦz, hΦz, hper])
  have hturn : (fun z : ℂ => Φ (z + 2 * Real.pi * Complex.I)) = fun z => γ • Φ z :=
    cov.eq_of_comp_eq (by fun_prop) ((continuous_const_smul γ).comp Φ.continuous)
      (funext fun z => by simp [hΦz, hper, hp.apply_smul hγ]) 0 hγu.symm
  have hΦo : IsOpenMap Φ := by
    refine isOpenMap_iff_nhds_le.2 fun z => ?_
    obtain ⟨W, hW, hzW, hinj⟩ := hp.2.2.1.isLocallyInjective (Φ z)
    intro T hT
    have hT' : Φ ⁻¹' T ∩ Φ ⁻¹' W ∈ 𝓝 z :=
      inter_mem (mem_map.1 hT) (Φ.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hzW))
    have hn : W ∩ p ⁻¹' (ρ '' (Φ ⁻¹' T ∩ Φ ⁻¹' W)) ∈ 𝓝 (Φ z) := by
      refine inter_mem (hW.mem_nhds hzW) (hp.2.1.continuous.continuousAt.preimage_mem_nhds ?_)
      rw [hΦz]
      exact hρo.image_mem_nhds hT'
    refine mem_of_superset hn ?_
    rintro u ⟨huW, x, ⟨hxT, hxW⟩, hx⟩
    rwa [← hinj hxW huW ((hΦz x).trans hx)]
  exact ⟨γ, Φ, ⟨hp, hι.continuous, hv, hE, hE0, hγ, Φ.continuous, hΦo,
    fun z => congrFun hturn z, fun z => by rw [hΦz, hρ]⟩, hΦ0⟩

/-- A punctured disc at a puncture lifts to the upper half-plane. -/
theorem IsUniformization.exists_isEndLift (hp : IsUniformization Δ p) {g n : ℕ}
    (hι : Surface.IsPuncturedSurface ι g n) (hv : v ∉ range ι) :
    ∃ (E : ℂ → Sbar) (γ : SL(2, ℝ)) (Φ : ℂ → ℍ), IsEndLift Δ p ι v E γ Φ := by
  have := t2Space_of_isPuncturedSurface hι
  -- a disc that contains no other puncture
  obtain ⟨E, hE, hE0, hEU⟩ := exists_chart_of_isPuncturedSurface hι (x := v)
    ((hι.2.2.1.sdiff (t := {v})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
  have hmem : ∀ z : ℂ, E (Complex.exp z) ∈ range ι := by
    intro z
    by_contra h
    refine hEU (mem_range_self _) ⟨h, fun h' => Complex.exp_ne_zero z ?_⟩
    exact hE.injective (h'.trans hE0.symm)
  obtain ⟨w₀, hw₀⟩ := hmem 0
  obtain ⟨u₀, hu₀⟩ := hp.2.1.surjective w₀
  obtain ⟨γ, Φ, L, -⟩ := hp.exists_isEndLift_of_chart hι.2.1 hv hE hE0 hmem
    (z₀ := 0) (u₀ := u₀) (by rw [hu₀, hw₀])
  exact ⟨E, γ, Φ, L⟩

/-- The lift of a punctured disc gives a cusp coordinate, for a surface of finite area, in which
one turn of the disc is a translation by one, forwards or backwards, and the lift goes to
infinity towards the puncture. -/
theorem IsEndLift.exists_isCuspChart_turn_tendsto [T2Space Sbar] {E : ℂ → Sbar} {γ : SL(2, ℝ)}
    {Φ : ℂ → ℍ} {D : Set ℍ} (L : IsEndLift Δ p ι v E γ Φ) (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) :
    ∃ c : SL(2, ℝ), IsCuspChart Δ (ι ∘ p) v c ∧
      (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ w : ℍ, γ • c • w = c • trans e • w) ∧
      Tendsto (fun z => c⁻¹ • Φ z) (comap Complex.re atBot) atImInfty := by
  obtain ⟨c₀, t, ht, hc₀, hball, hhigh⟩ := L.exists_horoball hD hDsurj hDfin
  set s := Real.log |t| / 2
  have hexp : Real.exp (2 * s) = |t| := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (abs_pos.2 ht)]
  have hdil : ∀ (b : ℝ) (w : ℍ), dil s • trans b • w = trans (|t| * b) • dil s • w := by
    intro b w
    apply UpperHalfPlane.ext
    rw [dil_smul_coe, trans_smul_coe, trans_smul_coe, dil_smul_coe, hexp]
    push_cast
    ring
  have hhigh' : ∀ (Y : ℝ) (z : ℂ), Y * |t| < (c₀⁻¹ • Φ z).im →
      Y < ((c₀ * dil s)⁻¹ • Φ z).im := fun Y z h1 => by
    rw [← smul_inv_smul (dil s) (c₀⁻¹ • Φ z), dil_smul_im, hexp, ← mul_smul,
      ← mul_inv_rev, mul_comm |t|] at h1
    exact lt_of_mul_lt_mul_right h1 (abs_nonneg t)
  refine ⟨c₀ * dil s, ⟨?_, ?_, ?_, ?_⟩, ?_, atImInfty_basis.tendsto_right_iff.2 fun Y _ => ?_⟩
  · -- one turn, in one of the two directions
    rcases le_or_gt 0 t with h | h
    · refine ⟨γ, L.mem, fun w => ?_⟩
      rw [mul_smul, mul_smul, hc₀, hdil, abs_of_nonneg h, mul_one]
    · refine ⟨γ⁻¹, Δ.inv_mem L.mem, fun w => ?_⟩
      rw [mul_smul, mul_smul, inv_smul_eq_iff, hc₀, hdil, abs_of_neg h, mul_one, ← mul_smul
        (trans t), ← trans_add, add_neg_cancel, trans_zero, one_smul]
  · obtain ⟨Y, hY⟩ := hball 0
    refine ⟨max Y 0 / |t| + 1, by positivity, fun δ hδ w w' hw hw' e => ?_⟩
    have hi : ∀ x : ℍ, max Y 0 / |t| + 1 < x.im → Y < (dil s • x).im := fun x hx => by
      have h1 : max Y 0 / |t| < x.im := by linarith
      rw [div_lt_iff₀ (abs_pos.2 ht)] at h1
      rw [dil_smul_im, hexp]
      linarith [le_max_left Y 0]
    have hu' : c₀ • dil s • w' ∈ range Φ := image_subset_range _ _ (hY _ (hi w' hw'))
    rw [mul_smul, mul_smul] at e
    obtain ⟨m, hm⟩ := L.exists_zpow_smul_eq (hY _ (hi w hw)) hu'
      ((L.uniformization.2.2.2 _ _).2 ⟨δ, hδ, e⟩)
    have hall := L.uniformization.smul_eq_smul hδ (Δ.zpow_mem L.mem m) (e.trans hm)
    rcases le_or_gt 0 t with h | h
    · refine ⟨m, fun u => ?_⟩
      rw [mul_smul, mul_smul, hall, zpow_smul_of_smul hc₀, trans_zpow, hdil, abs_of_nonneg h,
        mul_comm t]
    · refine ⟨-m, fun u => ?_⟩
      rw [mul_smul, mul_smul, hall, zpow_smul_of_smul hc₀, trans_zpow, hdil, abs_of_neg h,
        Int.cast_neg, neg_mul_neg, mul_comm t]
  · refine tendsto_def.2 fun N hN => (atImInfty_mem _).2 ?_
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
      (L.isOpenEmbedding_chart.continuous.continuousAt.preimage_mem_nhds
        (by rwa [L.chart_zero] : N ∈ 𝓝 (E 0)))
    obtain ⟨Y, hY⟩ := hball (Real.log ε)
    refine ⟨max Y 0 / |t| + 1, fun w hw => ?_⟩
    obtain ⟨z, hz, e⟩ := hY (dil s • w) (by
      have h1 : max Y 0 / |t| < w.im := by linarith
      rw [div_lt_iff₀ (abs_pos.2 ht)] at h1
      rw [dil_smul_im, hexp]
      linarith [le_max_left Y 0])
    show ι (p ((c₀ * dil s) • w)) ∈ N
    rw [mul_smul, ← e, L.proj_apply]
    refine hεN ?_
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_log hε]
    exact Real.exp_lt_exp.2 hz
  · intro Y
    obtain ⟨b, hb⟩ := hhigh (Y * |t|)
    have hB : E '' Metric.ball 0 (Real.exp b) ∈ 𝓝 v := by
      rw [← L.chart_zero]
      exact L.isOpenEmbedding_chart.isOpenMap.image_mem_nhds
        (Metric.ball_mem_nhds 0 (Real.exp_pos b))
    refine mem_nhdsWithin_iff_eventually.2 (mem_of_superset hB ?_)
    rintro _ ⟨w, hw, rfl⟩ hne
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hne L.chart_zero
    have hre : (Complex.log w).re < b := by
      rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw0), ← mem_ball_zero_iff]
      exact hw
    refine ⟨Φ (Complex.log w), ?_, ?_⟩
    · exact hhigh' Y _ (hb _ hre)
    · rw [Function.comp_apply, L.proj_apply, Complex.exp_log hw0]
  · rcases le_or_gt 0 t with h | h
    · exact ⟨1, Or.inl rfl, fun w => by
        rw [mul_smul, mul_smul, hc₀, hdil, abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, Or.inr rfl, fun w => by
        rw [mul_smul, mul_smul, hc₀, hdil, abs_of_neg h, neg_mul_neg, mul_one]⟩
  · obtain ⟨b, hb⟩ := hhigh (Y * |t|)
    filter_upwards [preimage_mem_comap (Iio_mem_atBot b)] with z hz
    exact (hhigh' Y z (hb z hz)).le

/-- The lift of a punctured disc gives a cusp coordinate, for a surface of finite area, in which
one turn of the disc is a translation by one, forwards or backwards. -/
theorem IsEndLift.exists_isCuspChart_turn [T2Space Sbar] {E : ℂ → Sbar} {γ : SL(2, ℝ)}
    {Φ : ℂ → ℍ} {D : Set ℍ} (L : IsEndLift Δ p ι v E γ Φ) (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) :
    ∃ c : SL(2, ℝ), IsCuspChart Δ (ι ∘ p) v c ∧
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ w : ℍ, γ • c • w = c • trans e • w :=
  let ⟨c, hc, he, _⟩ := L.exists_isCuspChart_turn_tendsto hD hDsurj hDfin
  ⟨c, hc, he⟩

/-- The lift of a punctured disc gives a cusp coordinate, for a surface of finite area. -/
theorem IsEndLift.exists_isCuspChart [T2Space Sbar] {E : ℂ → Sbar} {γ : SL(2, ℝ)}
    {Φ : ℂ → ℍ} {D : Set ℍ} (L : IsEndLift Δ p ι v E γ Φ) (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) :
    ∃ c : SL(2, ℝ), IsCuspChart Δ (ι ∘ p) v c :=
  let ⟨c, hc, _⟩ := L.exists_isCuspChart_turn hD hDsurj hDfin
  ⟨c, hc⟩

/-- **Cusps.** Every puncture of a punctured surface of finite area has a cusp coordinate. -/
theorem IsUniformization.exists_isCuspChart (hp : IsUniformization Δ p) {g n : ℕ}
    (hι : Surface.IsPuncturedSurface ι g n) {D : Set ℍ} (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) (hv : v ∉ range ι) :
    ∃ c : SL(2, ℝ), IsCuspChart Δ (ι ∘ p) v c := by
  have := t2Space_of_isPuncturedSurface hι
  obtain ⟨E, γ, Φ, L⟩ := hp.exists_isEndLift hι hv
  exact L.exists_isCuspChart hD hDsurj hDfin

omit [TopologicalSpace S] [TopologicalSpace Sbar] in
/-- The projection of a uniformised punctured surface misses the punctures. -/
theorem comp_ne_of_notMem_range (hv : v ∉ range ι) (u : ℍ) : (ι ∘ p) u ≠ v :=
  fun h => hv ⟨p u, h⟩

omit [TopologicalSpace Sbar] in
/-- Points with one image in the completion lie in one orbit. -/
theorem IsUniformization.exists_smul_of_comp_eq (hp : IsUniformization Δ p)
    (hι : Function.Injective ι) (u u' : ℍ) (h : (ι ∘ p) u = (ι ∘ p) u') :
    ∃ γ ∈ Δ, γ • u = u' :=
  (hp.2.2.2 u u').1 (hι h)

omit [TopologicalSpace Sbar] in
/-- The projection to the completion is invariant under the group. -/
theorem IsUniformization.comp_smul (hp : IsUniformization Δ p) {γ : SL(2, ℝ)} (hγ : γ ∈ Δ)
    (u : ℍ) : (ι ∘ p) (γ • u) = (ι ∘ p) u :=
  congrArg ι (hp.apply_smul hγ u)

end Teichmuller
