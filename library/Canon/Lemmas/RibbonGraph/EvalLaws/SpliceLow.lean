/-
The spliced continuations of the legs of a ribbon diagram below a height, for all small
splicing widths.
-/
import Canon.Lemmas.RibbonGraph.Tail.CutUpright

/-!
# The spliced continuations of the legs for small splicing widths

A ribbon diagram is cut along a system of tails by prolonging its ribbons along the spliced
continuations of the legs. This file locates these spliced curves with respect to a height of
the cube, for all small splicing widths at once.

* `RibbonGraphB.Diagram.TailSystem.eventually_forall_dist_splice_lt`: during the splicing the
  spliced curves and the continuations stay near the ends of the ribbons.
* `RibbonGraphB.Diagram.TailSystem.eventually_spliceFigure_height_lt`: if the coupons lie below
  a height and the tails descend, the spliced curves lie below that height.
* `RibbonGraphB.Diagram.TailSystem.eventually_mem_spliceFigure_iff`: if below a height the bands
  are vertical strips over the centre line and the rest of the squares and of the bands lies
  above that height, then below it the spliced curves are the vertical ribbons over the feet.

The last statement does not ask the tails to descend: the band may wander above the height, as
long as below it the chart is the strip.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- Where the chart of a tail is the vertical strip over the centre line that rises at unit
speed, its derivative in the second coordinate direction of the plane is the unit vertical
vector. -/
theorem fderiv_chart_snd_of_strip {m : ℝ}
    (hS : ∀ q : ℝ × ℝ, q.2 ≤ m → T.chart q = (1 / 2, T.shift + q.1, q.2 + T.depth))
    {q : ℝ × ℝ} (hq : q.2 < m) : fderiv ℝ T.chart q (0, 1) = (0, 0, 1) := by
  have hopen : IsOpen {q : ℝ × ℝ | q.2 < m} := isOpen_lt continuous_snd continuous_const
  have hev : T.chart =ᶠ[nhds q] fun q : ℝ × ℝ => ((1 / 2 : ℝ), T.shift + q.1, q.2 + T.depth) := by
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact hS q' (le_of_lt hq')
  have hd : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), T.shift + q.1, q.2 + T.depth))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    refine (hasFDerivAt_const _ _).prodMk (HasFDerivAt.prodMk ?_ ?_)
    · simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add T.shift
    · simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add_const T.depth
  rw [hev.fderiv_eq, hd.fderiv]
  simp

end Tail

namespace TailSystem

variable (τ : D.TailSystem)

/-- (SMALL) For small splicing widths the spliced arcs and the continuations stay near the ends
of the ribbons during the splicing. -/
theorem eventually_forall_dist_splice_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : D.graph.Leg, ∀ t ∈ Icc 0 (2 * δ),
      dist (τ.splice δ ℓ t) (D.legPath ℓ 0) < ε ∧ dist (τ.cont ℓ t) (D.legPath ℓ 0) < ε := by
  refine Filter.eventually_all.2 fun ℓ => ?_
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), dist (τ.cont ℓ t) (D.legPath ℓ 0) < ε := by
    have h := ((τ.contDiff_cont ℓ).continuous.tendsto 0).eventually (Metric.ball_mem_nhds _ hε)
    rw [τ.cont_zero ℓ, ← D.legPath_zero ℓ] at h
    exact h
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hc
  filter_upwards [τ.eventually_dist_splice_lt ℓ hε, Ioc_mem_nhdsGT (half_pos (half_pos hη))]
    with δ hδ hδη t ht
  refine ⟨hδ τ t ht, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2, hδη.2]

/-- (F-LOW) If the coupons of a diagram lie below the height `h` and the tails descend, then for
small splicing widths the spliced continuations of the legs lie below the height `h`. -/
theorem eventually_spliceFigure_height_lt (hm : ∀ c, (τ c).IsMonotone)
    {h : ℝ} (hh : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 < h) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : D.graph.Leg, ∀ z ∈ τ.spliceFigure δ ℓ, z.1.2.2 < h := by
  filter_upwards [τ.eventually_height_splice_lt hh, self_mem_nhdsWithin] with δ hsp hδ ℓ z hz
  exact height_lt_of_mem_spliceFigure hδ ℓ (hm _) (hh _) (hsp ℓ) hz

/-- (G-LOW) If below the height `h` the bands of the tails are vertical strips over the centre
line, and the rest of the squares and bands lies above that height, then for small splicing
widths the spliced continuations of the legs are, below the height `h`, the vertical ribbons
over the feet. -/
theorem eventually_mem_spliceFigure_iff {h : ℝ} (h1 : h ≤ 1) (hd : ∀ c, h < (τ c).depth)
    (hS : ∀ c, ∀ q : ℝ × ℝ, q.2 ≤ h - (τ c).depth →
      (τ c).chart q = (1 / 2, (τ c).shift + q.1, q.2 + (τ c).depth))
    (hU : ∀ c, ∀ q ∈ (τ c).region, h - (τ c).depth < q.2 → h < ((τ c).chart q).2.2)
    {W : Boundary C} (hW : W.pts = τ.feet) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1.2.2 < h →
      (z ∈ ⋃ ℓ, τ.spliceFigure δ ℓ ↔ z ∈ W.cylinder.1) := by
  have hsq : ∀ c, ∀ q ∈ unitSquare, h < (D.plaque c q).2.2 := by
    intro c q hq
    rw [← (τ c).chart_eq_plaque hq]
    exact hU c q (Or.inl hq) (by linarith [hq.2.1, hd c])
  have hE3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : D.graph.Leg,
      τ.legSpeed ℓ * (2 * δ) < τ.legTime ℓ - h := by
    refine Filter.eventually_all.2 fun ℓ => ?_
    have hsp := τ.legSpeed_pos ℓ
    have hpos : 0 < (τ.legTime ℓ - h) / (2 * τ.legSpeed ℓ) :=
      div_pos (by linarith [hd ℓ.coupon, τ.legTime_sub_depth_nonneg ℓ]) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    have h4 := hδ.2
    rw [lt_div_iff₀ (by linarith)] at h4
    linarith
  filter_upwards [τ.eventually_lt_height_splice hsq, hE3, self_mem_nhdsWithin]
    with δ h2 h3 hδ z hz
  have hδ0 : 0 < δ := hδ
  -- after the splicing and below the height `h`, a spliced curve is the line over the foot
  have key : ∀ (ℓ : D.graph.Leg) (t : ℝ), 2 * δ < t → τ.legTime ℓ - h < τ.legSpeed ℓ * t →
      τ.splice δ ℓ t =
          (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, τ.legTime ℓ - τ.legSpeed ℓ * t) ∧
        deriv (τ.splice δ ℓ) t = (0, 0, -τ.legSpeed ℓ) ∧ τ.spliceFrame δ ℓ t = (1, 0, 0) := by
    intro ℓ t ht2 hs
    have hy : τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t < h - (τ ℓ.coupon).depth := by
      linarith
    obtain ⟨e1, e2, e3⟩ := τ.splice_of_upright hδ0 ℓ (by linarith [hd ℓ.coupon])
      (fun q hq => by rw [hS ℓ.coupon q hq.le]; exact ⟨rfl, rfl⟩) ht2 hy
    have e4 := (τ ℓ.coupon).fderiv_chart_snd_of_strip (hS ℓ.coupon)
      (q := (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - τ.legSpeed ℓ * t)) hy
    rw [e4] at e2 e3
    refine ⟨?_, by rw [e2, mul_one], e3⟩
    rw [e1, hS ℓ.coupon _ hy.le]
    exact Prod.ext rfl (Prod.ext rfl (by simp only; ring))
  constructor
  · intro hmem
    obtain ⟨ℓ, t, ht, a, ha, b, hb, c, rfl⟩ := mem_iUnion.1 hmem
    have hz' : (τ.splice δ ℓ t).2.2 < h := hz
    have hsp := τ.legSpeed_pos ℓ
    have ht2 : 2 * δ < t := by
      by_contra hcon
      exact absurd hz' (not_lt.2 (h2 ℓ t ⟨ht.1, not_lt.1 hcon⟩).le)
    have hs : τ.legTime ℓ - h < τ.legSpeed ℓ * t := by
      by_contra hcon
      have hreg := τ.legCurve_mul_mem_region ℓ ⟨ht.1.le, ht.2⟩
      have hq : h - (τ ℓ.coupon).depth < (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 ∨
          τ.legSpeed ℓ * t = τ.legTime ℓ - h := by
        rcases le_or_gt (τ.legSpeed ℓ * t) (τ.legTime ℓ - (τ ℓ.coupon).depth) with hle | hgt
        · have hq := τ.legCurve_mem_unitSquare ℓ (mul_nonneg hsp.le ht.1.le) hle
          exact Or.inl (by linarith [hq.2.1, hd ℓ.coupon])
        · rcases eq_or_lt_of_le (not_lt.1 hcon) with heq | hlt
          · exact Or.inr heq
          · refine Or.inl ?_
            rw [τ.legCurve_of_ge ℓ hgt.le]
            simp only
            linarith
      rw [τ.splice_of_ge hδ0 ℓ ht2.le, cont] at hz'
      rcases hq with hq | hq
      · exact absurd hz' (not_lt.2 (hU _ _ hreg hq).le)
      · rw [τ.legCurve_of_ge ℓ (by linarith [hd ℓ.coupon]), hS ℓ.coupon _ (by simp only; linarith)]
          at hz'
        simp only at hz'
        linarith
    obtain ⟨e1, e2, e3⟩ := key ℓ t ht2 hs
    rw [e1] at hz'
    simp only at hz'
    rw [e1, e2, e3]
    refine ⟨τ.foot ℓ, hW ▸ mem_range_self ℓ, τ.legTime ℓ - τ.legSpeed ℓ * t,
      ⟨by linarith [(τ.legSpeed_mul_mem ℓ ⟨ht.1.le, ht.2⟩).2], by linarith⟩,
      a * τ.legSpeed ℓ, mul_pos ha hsp, b, hb, -(c * τ.legSpeed ℓ), ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [foot, Prod.smul_mk, smul_eq_mul, D.outward_upward_legEnd ℓ]
      ring
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [foot]
  · rintro ⟨a', ha', t', ht', x, hx, y, hy, w, rfl⟩
    rw [hW] at ha'
    obtain ⟨ℓ, rfl⟩ := ha'
    have hz' : t' < h := hz
    have hsp := τ.legSpeed_pos ℓ
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (τ.legTime ℓ - t') / τ.legSpeed ℓ := ⟨_, rfl⟩
    have hst : τ.legSpeed ℓ * t = τ.legTime ℓ - t' := by
      rw [ht_def, mul_div_cancel₀ _ hsp.ne']
    have hs : τ.legTime ℓ - h < τ.legSpeed ℓ * t := by
      rw [hst]
      linarith
    have ht2 : 2 * δ < t := lt_of_mul_lt_mul_left ((h3 ℓ).trans hs) hsp.le
    have htl : t ≤ τ.lead ℓ := by
      rw [lead, ht_def]
      exact div_le_div_of_nonneg_right (by linarith [ht'.1]) hsp.le
    obtain ⟨e1, e2, e3⟩ := key ℓ t ht2 hs
    refine mem_iUnion.2 ⟨ℓ, t, ⟨by linarith, htl⟩, x / τ.legSpeed ℓ, div_pos hx hsp, y, hy,
      -(w / τ.legSpeed ℓ), ?_⟩
    rw [e1, e2, e3, hst]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp))) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [foot, Prod.smul_mk, smul_eq_mul, D.outward_upward_legEnd ℓ]
      field_simp
    · refine Prod.ext (by simp [foot]) (Prod.ext (by simp [foot]) ?_)
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      field_simp
      ring

end TailSystem

end Diagram

end RibbonGraphB

end
