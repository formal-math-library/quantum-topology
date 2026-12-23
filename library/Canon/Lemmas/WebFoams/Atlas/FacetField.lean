/-
Charts along facets and their functions: singular points, points near by.
-/
import Canon.Lemmas.WebFoams.Atlas.Square

/-!
# Functions of charts along facets

The singular points of a bifold are those about which no chart is injective.  So the charts of a
bifold determine its singular set, and a function that belongs to a chart along a facet vanishes to
second order along the singular set and belongs to the chart at all singular points near by.

## Main results

* `WebFoams.SameChart.mem_iff`: charts that agree up to coordinates have the same singular points.
* `WebFoams.IsAdaptedAt.isFacetFunctionAt`: the function of a chart is one along the facet.
* `WebFoams.IsAdaptedAt.eventually`: it belongs to the chart at the singular points near by.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb StatementNotions.ConicalBifold

noncomputable section

namespace WebFoams

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' : Set M} {J J' : Finset (Fin n)} {D D' : Set (Coord n)}
  {f g : Coord n → M} {x y : Coord n}

/-- A chart is continuous and open. -/
theorem IsBifoldChart.map_nhds_eq (h : IsBifoldChart I S J D f) (hx : x ∈ D) :
    map f (𝓝 x) = 𝓝 (f x) := by
  refine le_antisymm (h.continuousOn.continuousAt (h.isOpen_domain.mem_nhds hx)) fun s hs => ?_
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1
    (inter_mem (mem_map.1 hs) (h.isOpen_domain.mem_nhds hx))
  exact mem_of_superset ((h.isOpen_image U hUo fun _ h => (hU h).2).mem_nhds
    (mem_image_of_mem f hxU)) (image_subset_iff.2 fun _ h => (hU h).1)

/-- The singular points are those about which the chart is not injective. -/
theorem IsBifoldChart.notMem_iff (h : IsBifoldChart I S J D f) (hx : x ∈ D) :
    f x ∉ S ↔ ∃ U ∈ 𝓝 x, InjOn f U := by
  rw [h.mem_iff x hx, not_not]
  constructor
  · intro hf
    obtain ⟨Φ, hxΦ, hΦ⟩ := h.isLocalDiffeomorphAt x hx hf
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.injOn.congr hΦ.symm⟩
  · rintro ⟨U, hU, hinj⟩ s hs hsx
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hc : Tendsto (signAct s) (𝓝 x) (𝓝 x) := by
      have := (GaugeAnalysis.contDiff_signAct s).continuous.tendsto x
      rwa [hsx] at this
    have he : ∀ᶠ y in 𝓝 x, y k = 0 := by
      filter_upwards [hU, hc.eventually hU, h.isOpen_domain.mem_nhds hx] with y hy hsy hyD
      have := hinj hsy hy ((h.eq_iff y hyD _ (h.stable_domain s hs hyD)).2 ⟨s, hs, rfl⟩).symm
      have := congrArg (fun y : Coord n => y k) this
      simp [signAct, (Int.units_eq_one_or (s k)).resolve_left hk] at this
      linarith
    have ht : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single k (1 : ℝ)) (𝓝[≠] 0) (𝓝 x) := by
      have hc : Continuous fun t : ℝ => x + t • EuclideanSpace.single k (1 : ℝ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    obtain ⟨t, ht0, ht⟩ := ((ht.eventually he).and self_mem_nhdsWithin).exists
    have hx0 : x k = 0 := he.self_of_nhds
    simp [hx0] at ht0
    exact ht ht0

omit [TopologicalSpace M] in
/-- Injectivity near a point does not depend on the coordinates. -/
theorem SameChart.exists_injOn (h : SameChart f g x y) (hg : ∃ U ∈ 𝓝 y, InjOn g U) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨U, hU, hinj⟩ := hg
  obtain ⟨φ, hφ, rfl, he⟩ := h
  have hc := hφ.contMDiffAt.continuousAt
  obtain ⟨Φ, hx, hΦ⟩ := hφ
  refine ⟨{r | g (φ r) = f r} ∩ (φ ⁻¹' U ∩ Φ.source),
    inter_mem he (inter_mem (hc hU) (Φ.open_source.mem_nhds hx)), fun r hr s hs e => ?_⟩
  have hr1 : g (φ r) = f r := hr.1
  have hs1 : g (φ s) = f s := hs.1
  exact (Φ.injOn.congr hΦ.symm) hr.2.2 hs.2.2
    (hinj hr.2.1 hs.2.1 (hr1.trans (e.trans hs1.symm)))

/-- **Charts that agree up to coordinates** have the same singular points. -/
theorem SameChart.mem_iff (h : SameChart f g x y) (hf : IsBifoldChart I S J D f)
    (hg : IsBifoldChart I S' J' D' g) (hx : x ∈ D) (hy : y ∈ D') : f x ∈ S ↔ g y ∈ S' :=
  not_iff_not.1 <| (hf.notMem_iff hx).trans <|
    Iff.trans ⟨h.symm.exists_injOn, h.exists_injOn⟩ (hg.notMem_iff hy).symm

end

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S K : Set M} {J : Finset (Fin (n + 2))} {D : Set (Coord (n + 2))}
  {f : Coord (n + 2) → M} {x : Coord (n + 2)} {Q : M → ℝ}

theorem planeSq_add {y : Coord (n + 2)} (h0 : y 0 = 0) (h1 : y 1 = 0) (v : Coord (n + 2)) :
    planeSq (y + v) = planeSq v := by
  simp [planeSq, h0, h1]

theorem contDiff_planeSq : ContDiff ℝ ∞ (planeSq : Coord (n + 2) → ℝ) :=
  have c : ∀ k : Fin (n + 2), ContDiff ℝ ∞ fun x : Coord (n + 2) => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin (n + 2) => ℝ) (i := k)
  ((c 0).pow 2).add ((c 1).pow 2)

/-- If a chart squares a plane, then its singular points are those of the axis. -/
theorem SameChart.eventually_mem_iff {ψ : Coord (n + 2) → M} (h : SameChart (ψ ∘ square) f 0 x)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0) (hf : IsBifoldChart I S J D f)
    (hx : x ∈ D) : ∀ᶠ u in 𝓝 0, ψ u ∈ S ↔ u 0 = 0 ∧ u 1 = 0 := by
  obtain ⟨Φ, h0, hΦ⟩ := id hψ
  have hS : ∀ᶠ u in 𝓝 0, ψ u ∈ ψ '' {v ∈ Φ.source | v 0 = 0 ∧ v 1 = 0} ↔ u 0 = 0 ∧ u 1 = 0 := by
    filter_upwards [Φ.open_source.mem_nhds h0] with u hu
    refine ⟨?_, fun h => mem_image_of_mem ψ ⟨hu, h⟩⟩
    rintro ⟨v, ⟨hv, hv0⟩, e⟩
    rwa [← (Φ.injOn.congr hΦ.symm) hv hu e]
  obtain ⟨r, hr, hc⟩ := exists_isConicalChart_square hψ hS
  obtain ⟨φ, hφ, rfl, he⟩ := h.eventually
  have hv : ∀ᶠ v in 𝓝 0, ψ (square v) ∈ S ↔ square v 0 = 0 ∧ square v 1 = 0 := by
    have hsq := contDiff_square.continuous.tendsto (0 : Coord (n + 2))
    rw [square_origin] at hsq
    filter_upwards [he, hφ.eventually (hf.isOpen_domain.mem_nhds hx), ball_mem_nhds 0 hr,
      hsq.eventually hS] with v h₁ h₂ h₃ h₄
    have e : ψ (square v) = f (φ v) := h₁.apply_eq
    rw [← h₄]
    exact (by rw [e] : ψ (square v) ∈ S ↔ f (φ v) ∈ S).trans
      (h₁.mem_iff hc.toIsBifoldChart hf h₃ h₂).symm
  have := isOpenMap_square.nhds_le (0 : Coord (n + 2))
  rw [square_origin] at this
  exact this hv

/-- **The function of a chart** vanishes to second order along the singular set. -/
theorem IsAdaptedAt.isFacetFunctionAt (h : IsAdaptedAt I Q f x) (hf : IsBifoldChart I S J D f)
    (hx : x ∈ D) : IsFacetFunctionAt n I S Q (f x) := by
  obtain ⟨φ, ψ, P, hφ, rfl, hψ, hP, hP0, he, hQ⟩ := h
  have hs : SameChart (ψ ∘ square) f 0 (φ 0) := ⟨φ, hφ, rfl, he⟩
  refine ⟨ψ, hψ, by simpa [square_origin] using hs.apply_eq, hs.eventually_mem_iff hψ hf hx, ?_, ?_,
    P 0 / 2, half_pos hP0, ?_⟩
  · filter_upwards [hQ.eventually_nhds, hP] with v h₁ h₂
    exact (contDiff_planeSq.contDiffAt.mul h₂).congr_of_eventuallyEq h₁
  · filter_upwards [hQ] with v hv h₀ h₁
    rw [hv, planeSq_eq_zero_iff.2 ⟨h₀, h₁⟩, zero_mul]
  · filter_upwards [hQ, hP.self_of_nhds.continuousAt.tendsto.eventually
      (lt_mem_nhds (half_lt_self hP0))] with v h₁ h₂
    rw [h₁, mul_comm]
    exact mul_le_mul_of_nonneg_left h₂.le (planeSq_nonneg v)

/-- **The function belongs to the chart** at the singular points near by. -/
theorem IsAdaptedAt.eventually (h : IsAdaptedAt I Q f x) (hf : IsBifoldChart I S J D f)
    (hx : x ∈ D) : ∀ᶠ y in 𝓝 x, f y ∈ S → IsAdaptedAt I Q f y := by
  obtain ⟨φ, ψ, P, hφ, rfl, hψ, hP, hP0, he, hQ⟩ := h
  have hs : SameChart (ψ ∘ square) f 0 (φ 0) := ⟨φ, hφ, rfl, he⟩
  have hsq := contDiff_square.continuous.tendsto (0 : Coord (n + 2))
  rw [square_origin] at hsq
  rw [← hφ.map_nhds_eq', eventually_map]
  filter_upwards [eventually_isLocalDiffeomorphAt hφ, eventually_isLocalDiffeomorphAt hψ,
    hP.eventually_nhds, hP.self_of_nhds.continuousAt.tendsto.eventually (lt_mem_nhds hP0),
    he.eventually_nhds, hQ.eventually_nhds, hsq.eventually (hs.eventually_mem_iff hψ hf hx)]
    with v h₁ h₂ h₃ h₄ h₅ h₆ h₇ hvS
  rw [h₅.self_of_nhds, h₇, ← planeSq_eq_zero_iff, planeSq_square, sq_eq_zero_iff,
    planeSq_eq_zero_iff] at hvS
  obtain ⟨hv0, hv1⟩ := hvS
  have ht : Tendsto (fun w => v + w) (𝓝 0) (𝓝 v) := by
    have : Continuous fun w : Coord (n + 2) => v + w := by fun_prop
    simpa using this.tendsto 0
  refine ⟨fun w => φ (v + w), fun w => ψ (v + w), fun w => P (v + w),
    (isLocalDiffeomorphAt_add v 0).comp _ _ (by rwa [add_zero]), congrArg φ (add_zero v),
    (isLocalDiffeomorphAt_add v 0).comp _ _ (by rwa [add_zero]), ?_,
    by simpa using h₄, ?_, ?_⟩
  · filter_upwards [ht.eventually h₃] with w hw
    exact hw.comp w (contDiffAt_const.add contDiffAt_id)
  · filter_upwards [ht.eventually h₅] with w hw
    rw [hw, square_add hv0 hv1]
  · filter_upwards [ht.eventually h₆] with w hw
    rw [hw, planeSq_add hv0 hv1]

end WebFoams
