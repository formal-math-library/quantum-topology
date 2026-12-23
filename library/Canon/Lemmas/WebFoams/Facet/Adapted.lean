/-
Functions that belong to a bifold along a facet: coordinates of the facet, and the points near by.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.WebFoams.Atlas.Square
import Canon.Lemmas.WebFoams.Atlas.Stabilizer

/-!
# Functions that belong to a bifold along a facet

A chart of a bifold is injective near its free points and near no other ones.  So if a chart squares
a plane in suitable coordinates, then the singular set is the axis of this plane, and a function
that belongs to the chart at one point of the facet belongs to it at all points of the facet near
by.

## Main results

* `WebFoams.exists_injOn_chart_iff`: where a chart is injective.
* `WebFoams.IsAdaptedAt.exists_facet_coordinates`: coordinates of a facet from a function that
  belongs to the bifold.
* `WebFoams.IsAdaptedAt.isFacetFunctionAt`: such a function vanishes to second order.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb StatementNotions.ConicalBifold

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- A chart of a bifold is injective near a point if and only if the point is free. -/
theorem exists_injOn_chart_iff {A : BifoldAtlas n I M S} {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : (∃ U ∈ 𝓝 x, InjOn (A.chart i) U) ↔ IsFree (A.axes i) x := by
  constructor
  · rintro ⟨U, hU, h⟩ s hs hsx
    have hc : Tendsto (signAct s) (𝓝 x) (𝓝 x) := by
      simpa [hsx] using (GaugeAnalysis.continuous_signAct s).tendsto x
    funext k
    have ht : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single k (1 : ℝ)) (𝓝[≠] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h0⟩ := (((ht.eventually hU).and (ht.eventually (hc hU))).and
      (ht.eventually ((A.isOpen_domain i).mem_nhds hx)) |>.and self_mem_nhdsWithin).exists
    have h4 := congrArg (fun v : Coord n => v k) (h h1 h2
      ((A.chart_eq_iff i _ h3 _ (A.stable_domain i s hs h3)).2 ⟨s, hs, rfl⟩))
    have h5 : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun v : Coord n => v k) hsx
    refine (Int.units_eq_one_or (s k)).resolve_right fun e => h0 ?_
    simp [signAct, e] at h4 h5
    simp only [mem_singleton_iff]
    linarith
  · intro h
    have h1 := eventually_exists_signAct hx
    rw [nhds_prod_eq] at h1
    obtain ⟨U, hU, h1⟩ := eventually_prod_self_iff'.1 h1
    refine ⟨U, hU, fun y hy z hz e => ?_⟩
    obtain ⟨s, hs, hsz⟩ := h1 y hy z hz e
    obtain ⟨h2, h3⟩ := mem_signGroup_of_filter hs
    have h4 : signAct s x = x := by
      ext k
      by_cases hk : x k = 0 <;> simp [signAct, hk, h3 k]
    rw [h s h2 h4] at hsz
    ext k
    simpa [signAct] using (congrArg (fun v : Coord n => v k) hsz).symm

/-- A chart of a bifold is open. -/
theorem nhds_le_map_chart {A : BifoldAtlas n I M S} {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : 𝓝 (A.chart i x) ≤ map (A.chart i) (𝓝 x) := by
  intro U hU
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hU ((A.isOpen_domain i).mem_nhds hx))
  refine mem_of_superset ((A.isOpen_image i V hVo fun y hy => (hV hy).2).mem_nhds
    (mem_image_of_mem _ hxV)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hV hy).1

/-- The square of a plane is injective near a point if and only if the point is not on the axis. -/
theorem exists_injOn_square_iff {v : Coord (n + 2)} :
    (∃ U ∈ 𝓝 v, InjOn square U) ↔ planeSq v ≠ 0 := by
  refine ⟨?_, fun h => (isLocalDiffeomorphAt_square h).exists_injOn⟩
  rintro ⟨U, hU, h⟩ hv
  obtain ⟨h0, h1⟩ := planeSq_eq_zero_iff.1 hv
  have hc (c : ℝ) : Tendsto (fun t : ℝ => v + (c * t) • EuclideanSpace.single 0 (1 : ℝ)) (𝓝[≠] 0)
      (𝓝 v) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h2, h3⟩, ht⟩ := (((hc 1).eventually hU).and ((hc (-1)).eventually hU) |>.and
    self_mem_nhdsWithin).exists
  have h4 := congrArg (fun v : Coord (n + 2) => v 0) (h h2 h3 (by
    rw [square_add h0 h1, square_add h0 h1]
    exact congrArg (v + ·) (ext_plane (by simp) (by simp) fun k => by simp)))
  simp [h0] at h4
  exact ht (by simp only [mem_singleton_iff]; linarith)

/-- Whether a map is injective near a point does not depend on coordinates. -/
theorem exists_injOn_iff_of_coordinates {f ψ : Coord n → M} {φ g : Coord n → Coord n} {v : Coord n}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ v)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ ψ (g v)) (hg : ContinuousAt g v)
    (h : ∀ᶠ w in 𝓝 v, f (φ w) = ψ (g w)) :
    (∃ U ∈ 𝓝 (φ v), InjOn f U) ↔ ∃ U ∈ 𝓝 v, InjOn g U := by
  obtain ⟨A, hA, hφA⟩ := hφ.exists_injOn
  obtain ⟨B, hB, hψB⟩ := hψ.exists_injOn
  constructor
  · rintro ⟨U, hU, hf⟩
    refine ⟨_, inter_mem (inter_mem hA h) (hφ.contMDiffAt.continuousAt hU), ?_⟩
    rintro w ⟨⟨h1, h2⟩, h3⟩ w' ⟨⟨h1', h2'⟩, h3'⟩ e
    exact hφA h1 h1' (hf h3 h3' (h2.trans ((congrArg ψ e).trans h2'.symm)))
  · rintro ⟨U, hU, hgU⟩
    refine ⟨_, hφ.map_nhds_eq' ▸ image_mem_map (inter_mem (inter_mem hU h) (hg hB)), ?_⟩
    rintro _ ⟨w, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ _ ⟨w', ⟨⟨h1', h2'⟩, h3'⟩, rfl⟩ e
    exact congrArg φ (hgU h1 h1' (hψB h3 h3' (h2.symm.trans (e.trans h2'))))

/-- **Coordinates of a facet** in which a function that belongs to the bifold is the square of the
distance from the facet up to a factor.  The function belongs to the bifold at all points of the
facet near by. -/
theorem IsAdaptedAt.exists_facet_coordinates {A : BifoldAtlas (n + 2) I M S} {i : A.Index}
    {x : Coord (n + 2)} (hx : x ∈ A.domain i) {Q : M → ℝ} (h : IsAdaptedAt I Q (A.chart i) x) :
    ∃ (ψ : Coord (n + 2) → M) (P : Coord (n + 2) → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0 ∧ ψ 0 = A.chart i x ∧
      (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ P v) ∧ 0 < P 0 ∧
      (∀ᶠ v in 𝓝 0, ψ v ∈ S ↔ v 0 = 0 ∧ v 1 = 0) ∧
      (∀ᶠ v in 𝓝 0, Q (ψ v) = planeSq v * P v) ∧
      ∀ᶠ p in 𝓝 (A.chart i x), p ∈ S → ∃ y ∈ A.domain i, A.chart i y = p ∧
        IsAdaptedAt I Q (A.chart i) y := by
  obtain ⟨φ, ψ, P, hφ, rfl, hψ, hP, hP0, hf, hQ⟩ := h
  have hsq : Tendsto (square (n := n)) (𝓝 0) (𝓝 0) :=
    contDiff_square.continuous.tendsto' 0 0 square_origin
  have hd : ∀ᶠ v in 𝓝 0, φ v ∈ A.domain i :=
    hφ.contMDiffAt.continuousAt.eventually ((A.isOpen_domain i).mem_nhds hx)
  have hS : ∀ᶠ v in 𝓝 0, A.chart i (φ v) ∈ S ↔ planeSq v = 0 := by
    filter_upwards [hd, hf.eventually_nhds, eventually_isLocalDiffeomorphAt hφ,
      hsq.eventually (eventually_isLocalDiffeomorphAt hψ)] with v h1 h2 h3 h4
    rw [A.chart_mem_iff i _ h1, ← exists_injOn_chart_iff h1,
      exists_injOn_iff_of_coordinates (I := I) h3 h4 contDiff_square.continuous.continuousAt h2,
      exists_injOn_square_iff, not_not]
  -- the chart is open at the point
  have ho : 𝓝 (A.chart i (φ 0)) ≤ map (fun v => A.chart i (φ v)) (𝓝 0) := by
    refine (nhds_le_map_chart hx).trans_eq ?_
    rw [← hφ.map_nhds_eq', map_map]
    rfl
  have h0 : ψ 0 = A.chart i (φ 0) := by simpa [square_origin] using hf.self_of_nhds.symm
  refine ⟨ψ, P, hψ, h0, hP, hP0, ?_, hQ, ?_⟩
  · obtain ⟨B, hB, hψB⟩ := hψ.exists_injOn
    have h1 := ho (image_mem_map (inter_mem (inter_mem hS hf) (hsq hB)))
    rw [← h0] at h1
    filter_upwards [hψ.contMDiffAt.continuousAt h1, hB] with w ⟨v, ⟨⟨h2, h3⟩, h4⟩, h5⟩ h6
    have h7 : square v = w := hψB h4 h6 (h3.symm.trans h5)
    rw [← h5, ← h7, ← planeSq_eq_zero_iff, planeSq_square, sq_eq_zero_iff]
    exact h2
  · have hP1 : ∀ᶠ v in 𝓝 0, 0 < P v :=
      hP.self_of_nhds.continuousAt.eventually (lt_mem_nhds hP0)
    have h1 := ho (image_mem_map (inter_mem (inter_mem hS hd) (inter_mem hf.eventually_nhds
      (inter_mem hQ.eventually_nhds (inter_mem hP.eventually_nhds (inter_mem hP1 (inter_mem
        (eventually_isLocalDiffeomorphAt hφ) (eventually_isLocalDiffeomorphAt hψ))))))))
    filter_upwards [h1] with p ⟨v, ⟨⟨h2, h3⟩, h4, h5, h6, h7, h8, h9⟩, h10⟩ hp
    obtain ⟨e0, e1⟩ := planeSq_eq_zero_iff.1 (h2.1 ((congrArg (· ∈ S) h10).mpr hp))
    have hv : Tendsto (fun w => v + w) (𝓝 0) (𝓝 v) :=
      Continuous.tendsto' (by fun_prop) _ _ (add_zero v)
    refine ⟨φ v, h3, h10, fun w => φ (v + w), fun w => ψ (v + w), fun w => P (v + w),
      (isLocalDiffeomorphAt_add v 0).comp _ _ (by rwa [add_zero]), congrArg φ (add_zero v),
      (isLocalDiffeomorphAt_add v 0).comp _ _ (by rwa [add_zero]), ?_, by simpa, ?_, ?_⟩
    · filter_upwards [hv.eventually h6] with w h
      exact h.comp w (contDiff_const.add contDiff_id).contDiffAt
    · filter_upwards [hv.eventually h4] with w h
      rw [h, square_add e0 e1]
    · filter_upwards [hv.eventually h5] with w h
      rw [h]
      simp [planeSq, e0, e1]

/-- A function that belongs to a bifold along a facet vanishes to second order, and no more, along
the singular set. -/
theorem IsAdaptedAt.isFacetFunctionAt {A : BifoldAtlas (n + 2) I M S} {i : A.Index}
    {x : Coord (n + 2)} (hx : x ∈ A.domain i) {Q : M → ℝ} (h : IsAdaptedAt I Q (A.chart i) x) :
    IsFacetFunctionAt n I S Q (A.chart i x) := by
  obtain ⟨ψ, P, hψ, h0, hP, hP0, hS, hQ, -⟩ := h.exists_facet_coordinates hx
  refine ⟨ψ, hψ, h0, hS, ?_, ?_, P 0 / 2, half_pos hP0, ?_⟩
  · filter_upwards [hP, hQ.eventually_nhds] with v h1 h2
    refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.mul ?_ h1) h2
    unfold planeSq
    fun_prop
  · filter_upwards [hQ] with v h1 h2 h3
    rw [h1, planeSq_eq_zero_iff.2 ⟨h2, h3⟩, zero_mul]
  · filter_upwards [hQ, hP.self_of_nhds.continuousAt.eventually
      (lt_mem_nhds (half_lt_self hP0))] with v h1 h2
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h2.le (planeSq_nonneg v)

end WebFoams
