import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EdgeMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.QuadrantGerm

/-!
# The quadrant of a dart in a chart in which the curves are the axes

In a positive chart in which both families are axes near a crossing, each circle through it runs
along its axis in a direction, and the direction and side of a dart along either circle give the
quadrant of the dart. So a dart named along one circle is known along the other, and darts pass
between systems which agree near a crossing.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.IsAxesAt`: such a chart;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.AxisSign`: the direction of a circle in it.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_axisSign`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.DartAt.quad_eq`;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.DartAt.dartAt_of_quad_eq`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

open Nice
open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ}

/-- The chart `c` is positive, sends `p` to the origin and has the two families as its axes
near `p`. -/
structure IsAxesAt (H : CurveSystem S m k) (o : ManifoldOrientation (𝓡 2) S)
    (c : OpenPartialHomeomorph S E2) (p : S) : Prop where
  isPositive : IsPositiveChart o c
  mem_source : p ∈ c.source
  apply_eq_zero : c p = 0
  eventually_iff : ∀ a, ∀ᶠ z in 𝓝 p, z ∈ H.circleUnion a ↔ axisMap a (c z) 1 = 0

variable {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  {c : OpenPartialHomeomorph S E2} {p : S}

/-- A crossing chart has the families as its axes. -/
theorem CrossingChart.isAxesAt (d : H.CrossingChart o p) : H.IsAxesAt o d.chart p where
  isPositive := d.isPositive
  mem_source := d.mem_source
  apply_eq_zero := d.apply_eq_zero
  eventually_iff a := by
    filter_upwards [d.chart.open_source.mem_nhds d.mem_source] with z hz
    cases a
    · rw [(axisMap_false_apply _).2, neg_eq_zero]
      exact d.beta_iff z hz
    · exact d.alpha_iff z hz

namespace CurveFrame

variable {F : H.CurveFrame o}

variable (F) in
/-- The circle `i` of family `a` passes the time `t` towards the positive half of its axis of `c`
when `ε` is true. -/
def AxisSign (a : Bool) (i : Fin m) (c : OpenPartialHomeomorph S E2) (t : ℝ) (ε : Bool) : Prop :=
  ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < sgn ε * u * axisMap a (c (F.core a i (t + u))) 0

theorem tendsto_band {a : Bool} {i : Fin m} {t : ℝ} {P : S → Prop}
    (h : ∀ᶠ z in 𝓝 (F.core a i t), P z) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ w in 𝓝[≠] (0 : ℝ), P (F.band a i (t + u, w)) := by
  have h' : ∀ᶠ q in 𝓝 (t, (0 : ℝ)), P (F.band a i q) :=
    ((F.continuous_band a i).tendsto _).eventually h
  rw [nhds_prod_eq] at h'
  have ht : Tendsto (fun u : ℝ => t + u) (𝓝[≠] 0) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add continuous_id).tendsto' 0 t
      (add_zero t))
  exact (ht.eventually h'.curry).mono fun u hu => hu.filter_mono nhdsWithin_le_nhds

variable {a : Bool} {i : Fin m} {t : ℝ}

/-- The band has near `t` the signs of the chart, with the common sign of the direction. -/
theorem exists_axisSign_band (hc : H.IsAxesAt o c (F.core a i t)) :
    ∃ ε, F.AxisSign a i c t ε ∧ ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ w in 𝓝[≠] (0 : ℝ),
      0 < sgn ε * u * axisMap a (c (F.band a i (t + u, w))) 0 ∧
        0 < sgn ε * w * axisMap a (c (F.band a i (t + u, w))) 1 := by
  have hcore : Continuous fun u : ℝ => F.core a i u :=
    (F.continuous_band a i).comp (Continuous.prodMk_left 0)
  have haxis : ∀ᶠ t' in 𝓝 t, axisMap a (c (F.core a i t')) 1 = 0 := by
    filter_upwards [(hcore.tendsto t).eventually (hc.eventually_iff a)] with t' ht'
    exact ht'.1 (F.core_mem_circleUnion a i t')
  obtain ⟨s, hs⟩ := (F.isOrientedBand a i).exists_sign hc.isPositive (axisMap a)
    (det_axisMap_pos a) hc.mem_source hc.apply_eq_zero haxis
  have hsh : Tendsto (fun u : ℝ => t + u) (𝓝[≠] 0) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add continuous_id).tendsto' 0 t
      (add_zero t))
  have hone : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u| < 1 := nhdsWithin_le_nhds
    (continuous_abs.continuousAt.eventually_mem (Iio_mem_nhds (by norm_num)))
  refine ⟨s, ?_, hs.mono fun u hu => hu.mono fun w hw => hw.2⟩
  filter_upwards [hs, hsh.eventually haxis,
    hsh.eventually ((hcore.tendsto t).eventually (c.open_source.mem_nhds hc.mem_source)),
    hone, self_mem_nhdsWithin] with u hu h1 hsrc hu1 (hu0 : u ≠ 0)
  have hlim : Tendsto (fun w : ℝ => sgn s * u * axisMap a (c (F.band a i (t + u, w))) 0) (𝓝[≠] 0)
      (𝓝 (sgn s * u * axisMap a (c (F.core a i (t + u))) 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.mul
      (((PiLp.continuous_apply 2 _ 0).comp (axisMap a).continuous).continuousAt.comp
        ((c.continuousAt hsrc).comp_of_eq
          ((F.continuous_band a i).comp (Continuous.prodMk_right _)).continuousAt rfl))).tendsto
  refine lt_of_le_of_ne (ge_of_tendsto hlim (hu.mono fun w hw => hw.2.1.le)) fun he => ?_
  have h0 : axisMap a (c (F.core a i (t + u))) 0 = 0 :=
    (mul_eq_zero.1 he.symm).resolve_left (mul_ne_zero (by cases s <;> simp) hu0)
  have hz : c (F.core a i (t + u)) = c (F.core a i t) := by
    rw [hc.apply_eq_zero]
    ext l
    cases a
    · rw [(axisMap_false_apply _).1] at h0
      rw [(axisMap_false_apply _).2, neg_eq_zero] at h1
      fin_cases l <;> simp [h0, h1]
    · simp only [axisMap, ContinuousLinearMap.id_apply] at h0 h1
      fin_cases l <;> simp [h0, h1]
  obtain ⟨-, n, hn⟩ := F.eq_of_core_eq (c.injOn hsrc hc.mem_source hz).symm
  have hn0 : (n : ℝ) = u := by linarith
  have h2 := abs_lt.1 (hn0 ▸ hu1 : |(n : ℝ)| < 1)
  have h3 : ((-1 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact h2
  rw [Int.cast_lt, Int.cast_lt] at h3
  exact hu0 (by rw [← hn0, show n = 0 by omega, Int.cast_zero])

/-- A circle has a direction in a chart with axes. -/
theorem exists_axisSign (hc : H.IsAxesAt o c (F.core a i t)) : ∃ ε, F.AxisSign a i c t ε :=
  (exists_axisSign_band hc).imp fun _ h => h.1

theorem AxisSign.unique {ε ε' : Bool} (h : F.AxisSign a i c t ε) (h' : F.AxisSign a i c t ε') :
    ε = ε' := by
  obtain ⟨u, hu, hu'⟩ := (h.and h').exists
  cases ε <;> cases ε' <;> simp at hu hu' ⊢ <;> linarith

variable {σ v ε : Bool} {d : H.Dart}

/-- A dart lies in the quadrant of the chart which its direction and side name. -/
theorem DartAt.eventually_quad (h : F.DartAt a i t σ v d) (hc : H.IsAxesAt o c (F.core a i t))
    (hε : F.AxisSign a i c t ε) :
    ∀ᶠ z in 𝓝 (F.core a i t), (dartChart F.isTransverse d.1).chart z ∈ openQuadrant d.2 →
      c z ∈ openQuadrant (quad a (ε == σ) (ε == v)) := by
  set c₀ := dartChart F.isTransverse d.1 with hc₀
  have hp₀ : F.core a i t ∈ c₀.chart.source := h.1 ▸ c₀.mem_source
  have hev : ∀ᶠ z in 𝓝 (F.core a i t), (c z 0 = 0 → c₀.chart z 0 = 0) ∧
      (c z 1 = 0 → c₀.chart z 1 = 0) := by
    filter_upwards [hc.eventually_iff false, hc.eventually_iff true,
      c₀.chart.open_source.mem_nhds hp₀] with z hb ha hz
    rw [(axisMap_false_apply _).2, neg_eq_zero] at hb
    exact ⟨fun e => (c₀.beta_iff z hz).1 (hb.2 e), fun e => (c₀.alpha_iff z hz).1 (ha.2 e)⟩
  obtain ⟨q, hq⟩ := exists_openQuadrant_eventually hp₀ hc.mem_source
    (by rw [← h.1]; exact c₀.apply_eq_zero) hev d.2
  obtain ⟨s, hs, hband⟩ := exists_axisSign_band hc
  obtain rfl := hε.unique hs
  obtain ⟨u, ⟨⟨hd, hb⟩, hqu⟩, hu⟩ := (((tendsto_sgn_mul σ).eventually
    ((h.2.and hband).and (tendsto_band hq))).and (eventually_sgn_mul_pos σ)).exists
  obtain ⟨w, ⟨⟨hd, h0, h1⟩, hqw⟩, hw⟩ := (((tendsto_sgn_mul v).eventually
    ((hd.and hb).and hqu)).and (eventually_sgn_mul_pos v)).exists
  have key : ∀ (b : Bool) (x y : ℝ), 0 < sgn ε * x * y → 0 < sgn b * x →
      0 < sgn (ε == b) * y := fun b x y h1 h2 => by
    rw [sgn_beq]
    refine pos_of_mul_pos_left (b := x * x) ?_ (mul_self_nonneg x)
    calc (0 : ℝ) < (sgn ε * x * y) * (sgn b * x) := mul_pos h1 h2
      _ = sgn ε * sgn b * y * (x * x) := by ring
  have heq : quad a (ε == σ) (ε == v) = q :=
    eq_of_mem_openQuadrant (mem_openQuadrant_quad (key σ _ _ h0 hu) (key v _ _ h1 hw))
      (hqw (hd hu hw).2)
  exact heq ▸ hq

/-- The two names of a dart along the circles through it give one quadrant of the chart. -/
theorem DartAt.quad_eq {a' σ' v' ε' : Bool} {i' : Fin m} {t' : ℝ} (h : F.DartAt a i t σ v d)
    (h' : F.DartAt a' i' t' σ' v' d) (hc : H.IsAxesAt o c p) (hp : F.core a i t = p)
    (hε : F.AxisSign a i c t ε) (hε' : F.AxisSign a' i' c t' ε') :
    quad a' (ε' == σ') (ε' == v') = quad a (ε == σ) (ε == v) := by
  subst hp
  have hp' : F.core a' i' t' = F.core a i t := h'.1.symm.trans h.1
  have h₁ := h.eventually_quad hc hε
  have h₂ := h'.eventually_quad (hp' ▸ hc) hε'
  rw [hp'] at h₂
  obtain ⟨u, ⟨hd, hu'⟩, hu⟩ := (((tendsto_sgn_mul σ).eventually
    (h.2.and (tendsto_band (h₁.and h₂)))).and (eventually_sgn_mul_pos σ)).exists
  obtain ⟨w, ⟨hd, h1, h2⟩, hw⟩ := (((tendsto_sgn_mul v).eventually
    (hd.and hu')).and (eventually_sgn_mul_pos v)).exists
  have := (hd hu hw).2
  exact eq_of_mem_openQuadrant (h2 this) (h1 this)

/-- A dart named along one circle has along the other the name with the same quadrant. -/
theorem DartAt.dartAt_of_quad_eq {a' σ' v' ε' : Bool} {i' : Fin m} {t' : ℝ}
    (h : F.DartAt a i t σ v d) (hc : H.IsAxesAt o c p) (hp : F.core a i t = p)
    (hp' : F.core a' i' t' = p) (hε : F.AxisSign a i c t ε) (hε' : F.AxisSign a' i' c t' ε')
    (hq : quad a' (ε' == σ') (ε' == v') = quad a (ε == σ) (ε == v)) :
    F.DartAt a' i' t' σ' v' d := by
  obtain ⟨j, s, τ, w, hd⟩ := F.exists_dartAt a' d
  obtain ⟨rfl, n, hn⟩ := F.eq_of_core_eq ((hd.1.symm.trans h.1).trans (hp.trans hp'.symm))
  replace hd : F.DartAt a' j t' τ w d := hn ▸ hd.add_int n
  obtain ⟨h1, h2⟩ := quad_injective _ _ _ _ _ ((h.quad_eq hd hc hp hε hε').trans hq.symm)
  rwa [beq_cancel h1, beq_cancel h2] at hd

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

end
