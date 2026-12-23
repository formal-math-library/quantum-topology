/-
The cut of a ribbon diagram along a system of tails one of whose ruled tails has been replaced:
the part of the cut that does not move, the part that does, and the meetings of the two.
-/
import Canon.Lemmas.RibbonGraph.Tail.LowCut
import Canon.Lemmas.RibbonGraph.TailIndep.RuledRows

/-!
# The cut along a system with a replaced ruled tail

Let the core and the rows of a ruled tail of a separated system of tails `τ` be replaced between
two levels `m` and `z₁` of the band (`RibbonGraphB.Diagram.Tail.rule`). The new system need not
be separated: the lower parts of the new continuations may pass through the ribbons and through
the other continuations. This file describes the ribbons cut along the new system.

A parameter of a cut ribbon is *loose* (`RibbonGraphB.Diagram.TailSystem.IsLooseAt`) if it lies
on the continuation of a leg of the replaced tail at a level between `m` and `z₁`.

* `cutPath_update_rule`, `cutFramePath_update_rule`, `cutStrand_update_rule`,
  `cutFraming_update_rule`: at the parameters that are not loose the cut ribbons and their
  framings are those of `τ`; in particular near the ends of the cut ribbons
  (`cutStrand_update_rule_eventuallyEq`, `cutFraming_update_rule_eventuallyEq`).
* `cutPath_update_rule_of_le`, `cutFramePath_update_rule_of_lt`,
  `cutStrand_update_rule_of_isLooseAt`: at the loose parameters the cut ribbons are the graphs
  `z ↦ (K' z + ξ • w' z, z)` of the new core and rows, framed by the normal vector of the ruled
  chart (`RibbonGraphB.chartNormal_ruledChart`).
* `cutPath_update_rule_inj`, `cutStrand_update_rule_inj`: two parameters at which the cut
  ribbons meet are equal, or exactly one of them is loose.
* `exists_forall_isFine_ruleFamily`: for a family of replacements the splicing widths that are
  fine can be chosen uniformly on a compact set of parameters at which the lower parts of the
  new continuations do not pass through the points where the ribbons are attached to the
  coupons.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The derivative of a ruled chart along a column. -/
theorem fderiv_ruledChart_zero_one {x₀ d : ℝ} {K w : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) (q : ℝ × ℝ) :
    fderiv ℝ (ruledChart x₀ d K w) q (0, 1) =
      atHeight (deriv K (q.2 + d) + (q.1 - x₀) • deriv w (q.2 + d)) 1 := by
  have hd : DifferentiableAt ℝ (ruledChart x₀ d K w) (q.1, q.2) :=
    (contDiff_ruledChart hK hw).differentiable (by simp) _
  refine fderiv_apply_zero_one hd ?_
  have hK1 : HasDerivAt (fun t : ℝ => K (t + d)) (deriv K (q.2 + d)) q.2 :=
    (hK.differentiable (by simp) _).hasDerivAt.comp_add_const q.2 d
  have hw1 : HasDerivAt (fun t : ℝ => w (t + d)) (deriv w (q.2 + d)) q.2 :=
    (hw.differentiable (by simp) _).hasDerivAt.comp_add_const q.2 d
  have h1 : HasDerivAt (fun t : ℝ => K (t + d) + (q.1 - x₀) • w (t + d))
      (deriv K (q.2 + d) + (q.1 - x₀) • deriv w (q.2 + d)) q.2 :=
    hK1.add (hw1.const_smul (q.1 - x₀))
  exact h1.fst.prodMk (h1.snd.prodMk ((hasDerivAt_id q.2).add_const d))

/-- The normal vector of a ruled chart: the vector product of the row and of the velocity of
the column. -/
theorem chartNormal_ruledChart {x₀ d : ℝ} {K w : ℝ → ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hw : ContDiff ℝ ∞ w) (q : ℝ × ℝ) :
    chartNormal (ruledChart x₀ d K w) q = cross3 (atHeight (w (q.2 + d)) 0)
      (atHeight (deriv K (q.2 + d) + (q.1 - x₀) • deriv w (q.2 + d)) 1) := by
  rw [chartNormal, fderiv_ruledChart_one_zero hK hw, fderiv_ruledChart_zero_one hK hw]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem} {c : Fin D.graph.coupons}

/-- The level of the band at which the continuation of a leg runs at the time `t`, once it runs
down its column: the height above the lower edge of the band. -/
def legLevel (τ : D.TailSystem) (ℓ : D.graph.Leg) (t : ℝ) : ℝ :=
  τ.legTime ℓ - τ.legSpeed ℓ * t

/-- While the level of the continuation of a leg is above the depth of the band, the
continuation is in the square of the coupon. -/
theorem legCurve_mem_unitSquare_of_lt (τ : D.TailSystem) (ℓ : D.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (ht : (τ ℓ.coupon).depth ≤ τ.legLevel ℓ t) :
    τ.legCurve ℓ (τ.legSpeed ℓ * t) ∈ unitSquare :=
  τ.legCurve_mem_unitSquare ℓ (mul_nonneg (τ.legSpeed_pos ℓ).le h0)
    (by unfold legLevel at ht; linarith)

/-- Once the level of the continuation of a leg is below the depth of the band, the
continuation runs down its column at that level. -/
theorem legCurve_of_legLevel_le (τ : D.TailSystem) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : τ.legLevel ℓ t ≤ (τ ℓ.coupon).depth) :
    τ.legCurve ℓ (τ.legSpeed ℓ * t) = (τ.legColumn ℓ, τ.legLevel ℓ t - (τ ℓ.coupon).depth) := by
  unfold legLevel at ht ⊢
  rw [τ.legCurve_of_ge ℓ (by linarith)]
  ext
  · rfl
  · simp only
    ring

/-- Two legs of one coupon with the same column are equal. -/
theorem eq_of_legColumn_eq (τ : D.TailSystem) {ℓ ℓ' : D.graph.Leg} (hc : ℓ.coupon = ℓ'.coupon)
    (h : τ.legColumn ℓ = τ.legColumn ℓ') : ℓ = ℓ' := by
  have h1 := τ.legCurve_of_ge ℓ (s := τ.legTime ℓ - (τ ℓ.coupon).depth) le_rfl
  have h2 := τ.legCurve_of_ge ℓ' (s := τ.legTime ℓ' - (τ ℓ'.coupon).depth) le_rfl
  rw [sub_self] at h1 h2
  exact (τ.legCurve_inj hc (h1.trans (by rw [h, ← h2]))).1

/-- For all small splicing widths the splices of the legs of a coupon lie above a level that is
below the depth of the band. -/
theorem eventually_le_legLevel (τ : D.TailSystem) (c : Fin D.graph.coupons) {z₁ : ℝ}
    (hz : z₁ < (τ c).depth) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : D.graph.Leg, ℓ.coupon = c → z₁ ≤ τ.legLevel ℓ (2 * δ) := by
  refine Filter.eventually_all.2 fun ℓ => ?_
  by_cases hℓ : ℓ.coupon = c
  · have hc : Continuous fun δ : ℝ => τ.legLevel ℓ (2 * δ) := by
      unfold legLevel
      exact continuous_const.sub (continuous_const.mul (continuous_const.mul continuous_id))
    have h0 : z₁ < τ.legLevel ℓ (2 * 0) := by
      have := τ.legTime_sub_depth_pos ℓ
      rw [hℓ] at this
      unfold legLevel
      linarith
    exact ((hc.continuousAt.eventually_const_lt h0).filter_mono nhdsWithin_le_nhds).mono
      fun δ hδ _ => hδ.le
  · exact Filter.Eventually.of_forall fun δ hc => absurd hc hℓ

/-! ### Replacing one tail by a tail with the same column, width and depth -/

section Update

variable (τ) {T : D.Tail c} (hcol : T.column = (τ c).column)
  (hw : T.halfWidth = (τ c).halfWidth) (hd : T.depth = (τ c).depth)

include hcol hw in
theorem legCurve_update (ℓ : D.graph.Leg) :
    TailSystem.legCurve (Function.update τ c T) ℓ = τ.legCurve ℓ :=
  legCurve_eq_of_column_eq ℓ (update_column τ hcol _) (update_halfWidth τ hw _)

include hd in
theorem legTime_update (ℓ : D.graph.Leg) :
    TailSystem.legTime (Function.update τ c T) ℓ = τ.legTime ℓ :=
  legTime_eq_of_depth_eq ℓ (update_depth τ hd _)

include hd in
theorem lead_update (ℓ : D.graph.Leg) :
    TailSystem.lead (Function.update τ c T) ℓ = τ.lead ℓ := by
  unfold lead
  rw [legTime_update τ hd, legSpeed_congr _ τ]

include hd in
theorem endLead_update (b : Fin D.graph.ribbons × Bool) :
    TailSystem.endLead (Function.update τ c T) b = τ.endLead b := by
  unfold endLead
  cases D.graph.legOf b with
  | none => rfl
  | some ℓ => exact lead_update τ hd ℓ

include hd in
theorem cutParam_update (r : Fin D.graph.ribbons) :
    TailSystem.cutParam (Function.update τ c T) r = τ.cutParam r := by
  funext s
  unfold cutParam
  rw [endLead_update τ hd, endLead_update τ hd]

include hcol hw in
/-- The continuations of the legs of the other coupons are not changed. -/
theorem cont_update_of_ne {ℓ : D.graph.Leg} (hℓ : ℓ.coupon ≠ c) :
    TailSystem.cont (Function.update τ c T) ℓ = τ.cont ℓ := by
  funext t
  unfold cont
  rw [legCurve_update τ hcol hw, legSpeed_congr _ τ, Function.update_of_ne hℓ]

include hcol hw in
theorem contFrame_update_of_ne {ℓ : D.graph.Leg} (hℓ : ℓ.coupon ≠ c) :
    TailSystem.contFrame (Function.update τ c T) ℓ = τ.contFrame ℓ := by
  funext t
  unfold contFrame
  rw [legCurve_update τ hcol hw, legSpeed_congr _ τ, Function.update_of_ne hℓ]

include hcol hw in
/-- The continuations of the legs of the coupon whose tail is replaced run along the same plane
curves in the new chart. -/
theorem cont_update_of_eq {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) (t : ℝ) :
    TailSystem.cont (Function.update τ c T) ℓ t =
      T.chart (τ.legCurve ℓ (τ.legSpeed ℓ * t)) := by
  subst hℓ
  unfold cont
  rw [legCurve_update τ hcol hw, legSpeed_congr _ τ, Function.update_self]

include hcol hw in
theorem contFrame_update_of_eq {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) (t : ℝ) :
    TailSystem.contFrame (Function.update τ c T) ℓ t =
      chartNormal T.chart (τ.legCurve ℓ (τ.legSpeed ℓ * t)) := by
  subst hℓ
  unfold contFrame
  rw [legCurve_update τ hcol hw, legSpeed_congr _ τ, Function.update_self]

end Update

/-! ### Replacing the core and the rows of a ruled tail -/

/-- The parameter `u` of the ribbon `r` of the diagram cut along a system of tails is loose for
the coupon `c` between the levels `m` and `z₁`: it lies, beyond an end of the ribbon, on the
continuation of a leg of `c`, at a level of the band between `m` and `z₁`. -/
def IsLooseAt (τ : D.TailSystem) (c : Fin D.graph.coupons) (m z₁ : ℝ)
    (r : Fin D.graph.ribbons) (u : ℝ) : Prop :=
  ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ ∃ t : ℝ, 0 ≤ t ∧ τ.legLevel ℓ t ∈ Icc m z₁ ∧
    (D.graph.legEnd ℓ).1 = r ∧
      u = level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t

/-- **The points of the cut ribbons at the parameters that are not loose.** A point of a ribbon
cut along a system of tails, at a parameter that is not loose for the coupon `c` between the
levels `m` and `z₁`, is a point of the set that the lower parts of the continuations of `c` have
to avoid, or a point of the arc of a splice, or a point of the continuation of a leg of `c`
below the level `m`. -/
theorem cutStrand_mem_staticSet_or (τ : D.TailSystem) {δ : ℝ} (hδ : 0 < δ) {m z₁ : ℝ}
    (hz₁ : z₁ ≤ (τ c).depth) {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hn : ¬τ.IsLooseAt c m z₁ r (τ.cutParam r s)) :
    τ.cutStrand δ r s ∈ τ.staticSet c z₁ ∨
      (∃ ℓ : D.graph.Leg, ∃ t ∈ Icc 0 (2 * δ), τ.cutStrand δ r s = τ.splice δ ℓ t) ∨
      ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ ∃ z ∈ Ico 0 m,
        τ.cutStrand δ r s = (τ c).chart (τ.legColumn ℓ, z - (τ c).depth) := by
  rw [cutStrand]
  rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with h01 | ⟨ℓ, hr, t, ht, hpar⟩
  · rw [τ.cutPath_eq_strand hδ r (by linarith [h01.1]) (by linarith [h01.2])]
    exact Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨r, _, h01, rfl⟩)))
  · subst hr
    rw [hpar, τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1])]
    rcases lt_or_ge t (2 * δ) with h2 | h2
    · exact Or.inr (Or.inl ⟨ℓ, t, ⟨ht.1.le, h2.le⟩, rfl⟩)
    · rw [τ.splice_of_ge hδ ℓ h2]
      have hmem : τ.legSpeed ℓ * t ∈ Icc 0 (τ.legTime ℓ) := τ.legSpeed_mul_mem ℓ ⟨ht.1.le, ht.2⟩
      have hcore : τ.legCurve ℓ (τ.legSpeed ℓ * t) ∈ τ.core ℓ.coupon :=
        mem_iUnion₂.2 ⟨ℓ, rfl, _, hmem, rfl⟩
      by_cases hc : ℓ.coupon = c
      · subst hc
        have hL : τ.legLevel ℓ t ∉ Icc m z₁ := fun hL =>
          hn ⟨ℓ, rfl, t, ht.1.le, hL, rfl, hpar⟩
        rcases lt_or_ge z₁ (τ.legLevel ℓ t) with h3 | h3
        · refine Or.inl (Or.inr ⟨_, ⟨hcore, ?_⟩, rfl⟩)
          rcases le_or_gt (τ.legLevel ℓ t) (τ ℓ.coupon).depth with h4 | h4
          · rw [τ.legCurve_of_legLevel_le ℓ h4]
            simp only [sub_add_cancel]
            exact h3.le
          · have := (τ.legCurve_mem_unitSquare_of_lt ℓ ht.1.le h4.le).2.1
            linarith
        · have h5 : τ.legLevel ℓ t < m := by
            by_contra h6
            exact hL ⟨not_lt.1 h6, h3⟩
          refine Or.inr (Or.inr ⟨ℓ, rfl, τ.legLevel ℓ t, ⟨?_, h5⟩, ?_⟩)
          · unfold legLevel
            linarith [hmem.2]
          · unfold cont
            rw [τ.legCurve_of_legLevel_le ℓ (h3.trans hz₁)]
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨ℓ.coupon, hc, _, hcore, rfl⟩)))

/-- **The splices shrink to the junctions.** For a closed set that contains none of the points
where the ribbons are attached to the coupons, the arcs of the splices of all small splicing
widths do not meet the set. -/
theorem exists_forall_splice_notMem (τ : D.TailSystem) {T : Set (ℝ × ℝ × ℝ)} (hT : IsClosed T)
    (hj : ∀ ℓ : D.graph.Leg, D.legPath ℓ 0 ∉ T) :
    ∃ δ₂ > 0, ∀ δ ∈ Ioo 0 δ₂, ∀ ℓ : D.graph.Leg, ∀ t ∈ Icc 0 (2 * δ),
      τ.splice δ ℓ t ∉ T := by
  have key : ∀ ℓ : D.graph.Leg, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (2 * δ),
      τ.splice δ ℓ t ∉ T := by
    intro ℓ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl _ (hj ℓ)
    filter_upwards [τ.eventually_dist_splice_lt ℓ hε] with δ h t ht
    exact hball (h τ t ht)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Filter.eventually_all.2 key)
  exact ⟨u, hu, fun δ hδ => hsub hδ⟩

section Rule

variable {t₁ : ℝ} {K w K' w' : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w) (hK' : ContDiff ℝ ∞ K')
  (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (τ c).depth)
  (htop : ∀ z, z₁ ≤ z → K' z = K z ∧ w' z = w z) (hm : 0 < m)
  (hfoot : ∀ z, z < m → K' z = K z ∧ w' z = w z) (hrow : ∀ z ∈ Icc 0 z₁, w' z ≠ 0)
  (hsq : ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
    K' z + ξ • w' z ∈ openSquare)

/-- Near a point of the continuation of a leg of `c` whose level is not between `m` and `z₁`,
the chart of the tail is not changed. -/
theorem rule_chart_eventuallyEq {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) {t : ℝ} (h0 : 0 ≤ t)
    (hn : τ.legLevel ℓ t ∉ Icc m z₁) :
    ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).chart
      =ᶠ[𝓝 (τ.legCurve ℓ (τ.legSpeed ℓ * t))] (τ c).chart := by
  subst hℓ
  have hlt := h.lt_zero
  have hup : ∀ q : ℝ × ℝ, z₁ < q.2 + (τ ℓ.coupon).depth →
      ((τ ℓ.coupon).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq).chart
        =ᶠ[𝓝 q] (τ ℓ.coupon).chart := by
    intro q hq
    have ho : IsOpen {q : ℝ × ℝ | z₁ < q.2 + (τ ℓ.coupon).depth} :=
      isOpen_lt continuous_const (continuous_snd.add continuous_const)
    filter_upwards [ho.mem_nhds hq] with q' hq'
    exact Tail.rule_chart_of_ge h hK' hw' hz₁ htop hm hfoot hrow hsq (le_of_lt hq')
  rcases le_or_gt (τ ℓ.coupon).depth (τ.legLevel ℓ t) with hd | hd
  · have hq := (τ.legCurve_mem_unitSquare_of_lt ℓ h0 hd).2.1
    exact hup _ (by linarith)
  · rw [τ.legCurve_of_legLevel_le ℓ hd.le]
    rcases lt_or_ge z₁ (τ.legLevel ℓ t) with h1 | h1
    · exact hup _ (by simp only; linarith)
    · have h2 : τ.legLevel ℓ t < m := by
        by_contra h2
        exact hn ⟨not_lt.1 h2, h1⟩
      have ho : IsOpen {q : ℝ × ℝ | q.2 + (τ ℓ.coupon).depth < m} :=
        isOpen_lt (continuous_snd.add continuous_const) continuous_const
      have hq : ((τ.legColumn ℓ, τ.legLevel ℓ t - (τ ℓ.coupon).depth) : ℝ × ℝ) ∈
          {q : ℝ × ℝ | q.2 + (τ ℓ.coupon).depth < m} := by
        show τ.legLevel ℓ t - (τ ℓ.coupon).depth + (τ ℓ.coupon).depth < m
        linarith
      filter_upwards [ho.mem_nhds hq] with q' hq'
      exact Tail.rule_chart_of_lt h hK' hw' hz₁ htop hm hfoot hrow hsq hq'

/-- **The continuations that do not move.** At a time at which the continuation of a leg is not
at a level between `m` and `z₁` of the replaced tail, it is not changed. -/
theorem cont_update_rule (ℓ : D.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (hn : ℓ.coupon = c → τ.legLevel ℓ t ∉ Icc m z₁) :
    TailSystem.cont
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        ℓ t = τ.cont ℓ t := by
  by_cases hℓ : ℓ.coupon = c
  · rw [cont_update_of_eq τ (T := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)
      rfl rfl hℓ,
      (rule_chart_eventuallyEq h hK' hw' hz₁ htop hm hfoot hrow hsq hℓ h0 (hn hℓ)).self_of_nhds]
    subst hℓ
    rfl
  · rw [cont_update_of_ne τ (T := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)
      rfl rfl hℓ]

/-- At a time at which the continuation of a leg is not at a level between `m` and `z₁` of the
replaced tail, its framing is not changed. -/
theorem contFrame_update_rule (ℓ : D.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (hn : ℓ.coupon = c → τ.legLevel ℓ t ∉ Icc m z₁) :
    TailSystem.contFrame
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        ℓ t = τ.contFrame ℓ t := by
  by_cases hℓ : ℓ.coupon = c
  · rw [contFrame_update_of_eq τ (T := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)
      rfl rfl hℓ, chartNormal,
      (rule_chart_eventuallyEq h hK' hw' hz₁ htop hm hfoot hrow hsq hℓ h0 (hn hℓ)).fderiv_eq]
    subst hℓ
    rfl
  · rw [contFrame_update_of_ne τ (T := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)
      rfl rfl hℓ]

/-- **The continuations that move.** In the ruled part of the replaced tail the continuation of
a leg of `c` is the graph over the height of the new core and rows. -/
theorem cont_update_rule_of_le {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) {t : ℝ}
    (hL : τ.legLevel ℓ t ≤ t₁ + (τ c).depth) :
    TailSystem.cont
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) ℓ t =
      atHeight (K' (τ.legLevel ℓ t) + (τ.legColumn ℓ - (τ c).column) • w' (τ.legLevel ℓ t))
        (τ.legLevel ℓ t) := by
  rw [cont_update_of_eq τ (T := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)
      rfl rfl hℓ]
  subst hℓ
  have hlt := h.lt_zero
  rw [τ.legCurve_of_legLevel_le ℓ (by linarith), Tail.rule_chart,
    Tail.ruleChart_of_le h (by simp only; linarith), ruledChart]
  simp only [sub_add_cancel]

/-! ### The cut ribbons at the parameters that are not loose -/

/-- At a time at which the continuation of a ribbon beyond a base is not at a level between `m`
and `z₁` of the replaced tail, it is not changed. -/
theorem endCont_update_rule (b : Fin D.graph.ribbons × Bool) {t : ℝ} (h0 : 0 ≤ t)
    (hn : ∀ ℓ : D.graph.Leg, D.graph.legEnd ℓ = b → ℓ.coupon = c → τ.legLevel ℓ t ∉ Icc m z₁) :
    TailSystem.endCont
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        b t = τ.endCont b t := by
  unfold endCont
  cases hb : D.graph.legOf b with
  | none => rfl
  | some ℓ =>
    exact cont_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq ℓ h0
      (hn ℓ (D.graph.legOf_eq_some_iff.1 hb))

theorem endFrame_update_rule (b : Fin D.graph.ribbons × Bool) {t : ℝ} (h0 : 0 ≤ t)
    (hn : ∀ ℓ : D.graph.Leg, D.graph.legEnd ℓ = b → ℓ.coupon = c → τ.legLevel ℓ t ∉ Icc m z₁) :
    TailSystem.endFrame
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        b t = τ.endFrame b t := by
  unfold endFrame
  cases hb : D.graph.legOf b with
  | none => rfl
  | some ℓ =>
    exact contFrame_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq ℓ h0
      (hn ℓ (D.graph.legOf_eq_some_iff.1 hb))

theorem cutParam_update_rule (r : Fin D.graph.ribbons) :
    TailSystem.cutParam
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        r = τ.cutParam r :=
  cutParam_update τ (T := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq) rfl r

omit h hK' hw' hz₁ htop hm hfoot hrow hsq in
/-- A time of the continuation of a leg of `c` at a level between `m` and `z₁` is a loose
parameter of the ribbon of the leg. -/
theorem isLooseAt_of_legEnd {ℓ : D.graph.Leg} {r : Fin D.graph.ribbons} {e : Bool}
    (hb : D.graph.legEnd ℓ = (r, e)) (hℓ : ℓ.coupon = c) {t : ℝ} (h0 : 0 ≤ t)
    (hL : τ.legLevel ℓ t ∈ Icc m z₁) : τ.IsLooseAt c m z₁ r (level e + outward e * t) :=
  ⟨ℓ, hℓ, t, h0, hL, by rw [hb], by rw [hb]⟩

omit h hK' hw' hz₁ htop hm hfoot hrow hsq in
/-- At a parameter that is not loose, the continuations of the legs of `c` at the two ends of
the ribbon are not at a level between `m` and `z₁`. -/
theorem legLevel_notMem_of_not_isLooseAt {r : Fin D.graph.ribbons} {u : ℝ}
    (hn : ¬τ.IsLooseAt c m z₁ r u) (e : Bool) (h0 : 0 ≤ outward e * (u - level e))
    (ℓ : D.graph.Leg) (hb : D.graph.legEnd ℓ = (r, e)) (hℓ : ℓ.coupon = c) :
    τ.legLevel ℓ (outward e * (u - level e)) ∉ Icc m z₁ := by
  intro hL
  have key := isLooseAt_of_legEnd hb hℓ h0 hL
  rw [← mul_assoc, outward_mul_self, one_mul, add_sub_cancel] at key
  exact hn key

/-- **The cut ribbons that do not move.** At the parameters that are not loose, the ribbons cut
along the system with the replaced tail are the ribbons cut along the given system. -/
theorem cutPath_update_rule {δ : ℝ} {r : Fin D.graph.ribbons} {u : ℝ}
    (hδ : 0 < δ) (hn : ¬τ.IsLooseAt c m z₁ r u) :
    TailSystem.cutPath
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ r u = τ.cutPath δ r u := by
  have key : ∀ e : Bool,
      smoothStep δ (2 * δ) (outward e * (u - level e)) •
          (TailSystem.endCont
            (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
              (r, e) (outward e * (u - level e)) - D.strand r u) =
        smoothStep δ (2 * δ) (outward e * (u - level e)) •
          (τ.endCont (r, e) (outward e * (u - level e)) - D.strand r u) := by
    intro e
    rcases le_or_gt (outward e * (u - level e)) δ with hle | hgt
    · rw [smoothStep_of_le (by linarith) hle, zero_smul, zero_smul]
    · rw [endCont_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq (r, e) (by linarith)
        (legLevel_notMem_of_not_isLooseAt hn e (by linarith))]
  have e1 := key true
  have e2 := key false
  simp only [level, outward, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul,
    sub_zero] at e1 e2
  unfold cutPath
  rw [mul_smul, mul_smul, mul_smul, mul_smul, e1, e2]
  rfl

/-- At the parameters that are not loose, the framings of the ribbons cut along the system with
the replaced tail are those of the ribbons cut along the given system. -/
theorem cutFramePath_update_rule {δ : ℝ} {r : Fin D.graph.ribbons} {u : ℝ}
    (hδ : 0 < δ) (hn : ¬τ.IsLooseAt c m z₁ r u) :
    TailSystem.cutFramePath
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ r u = τ.cutFramePath δ r u := by
  have key : ∀ e : Bool,
      smoothStep δ (2 * δ) (outward e * (u - level e)) •
          (TailSystem.endFrame
            (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
              (r, e) (outward e * (u - level e)) - D.framing r u) =
        smoothStep δ (2 * δ) (outward e * (u - level e)) •
          (τ.endFrame (r, e) (outward e * (u - level e)) - D.framing r u) := by
    intro e
    rcases le_or_gt (outward e * (u - level e)) δ with hle | hgt
    · rw [smoothStep_of_le (by linarith) hle, zero_smul, zero_smul]
    · rw [endFrame_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq (r, e) (by linarith)
        (legLevel_notMem_of_not_isLooseAt hn e (by linarith))]
  have e1 := key true
  have e2 := key false
  simp only [level, outward, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul,
    sub_zero] at e1 e2
  unfold cutFramePath
  rw [mul_smul, mul_smul, mul_smul, mul_smul, e1, e2]
  rfl

/-- At the parameters that are not loose, the ribbons cut along the system with the replaced
tail are the ribbons cut along the given system, in the parameters of the cut diagram. -/
theorem cutStrand_update_rule {δ : ℝ} {r : Fin D.graph.ribbons} {s : ℝ} (hδ : 0 < δ)
    (hn : ¬τ.IsLooseAt c m z₁ r (τ.cutParam r s)) :
    TailSystem.cutStrand
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ r s = τ.cutStrand δ r s := by
  unfold cutStrand
  rw [cutParam_update_rule, cutPath_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hn]

theorem cutFraming_update_rule {δ : ℝ} {r : Fin D.graph.ribbons} {s : ℝ} (hδ : 0 < δ)
    (hn : ¬τ.IsLooseAt c m z₁ r (τ.cutParam r s)) :
    TailSystem.cutFraming
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ r s = τ.cutFraming δ r s := by
  unfold cutFraming
  rw [cutParam_update_rule, cutFramePath_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hn]

/-! ### The cut ribbons at the loose parameters -/

/-- **The cut ribbons that move.** After the splice, in the ruled part of the replaced tail, the
ribbon cut along the continuation of a leg of `c` is the graph over the height of the new core
and rows. -/
theorem cutPath_update_rule_of_le {δ : ℝ} (hδ : 0 < δ) {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c)
    {t : ℝ} (ht : 2 * δ ≤ t) (hL : τ.legLevel ℓ t ≤ t₁ + (τ c).depth) :
    TailSystem.cutPath
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ (D.graph.legEnd ℓ).1
        (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) =
      atHeight (K' (τ.legLevel ℓ t) + (τ.legColumn ℓ - (τ c).column) • w' (τ.legLevel ℓ t))
        (τ.legLevel ℓ t) := by
  rw [TailSystem.cutPath_eq_splice _ hδ ℓ (by linarith), TailSystem.splice_of_ge _ hδ ℓ ht,
    cont_update_rule_of_le h hK' hw' hz₁ htop hm hfoot hrow hsq hℓ hL]

/-- After the splice, in the ruled part of the replaced tail, the framing of the ribbon cut
along the continuation of a leg of `c` is the normal vector of the chart ruled by the new rows
along the new core. -/
theorem cutFramePath_update_rule_of_lt {δ : ℝ} (hδ : 0 < δ) {ℓ : D.graph.Leg}
    (hℓ : ℓ.coupon = c) {t : ℝ} (ht : 2 * δ ≤ t) (hL : τ.legLevel ℓ t < t₁ + (τ c).depth) :
    TailSystem.cutFramePath
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ (D.graph.legEnd ℓ).1
        (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) =
      chartNormal (ruledChart (τ c).column (τ c).depth K' w')
        (τ.legColumn ℓ, τ.legLevel ℓ t - (τ c).depth) := by
  rw [TailSystem.cutFramePath_eq_spliceFrame _ hδ ℓ (by linarith),
    TailSystem.spliceFrame_of_ge _ hδ ℓ ht,
    contFrame_update_of_eq τ (T := (τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)
      rfl rfl hℓ]
  subst hℓ
  have hlt := h.lt_zero
  rw [τ.legCurve_of_legLevel_le ℓ (by linarith), chartNormal, chartNormal,
    ((Tail.isRuled_rule h hK' hw' hz₁ htop hm hfoot hrow hsq).chart_eventuallyEq
      (by simp only; linarith)).fderiv_eq]
  rfl

/-- At a loose parameter the ribbon cut along the system with the replaced tail passes through
a point of the graph of the new core and rows over the heights between `m` and `z₁`, with the
offset of the column of a leg of `c`. -/
theorem cutPath_update_rule_of_isLooseAt {δ : ℝ} (hδ : 0 < δ)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r : Fin D.graph.ribbons} {u : ℝ} (hu : τ.IsLooseAt c m z₁ r u) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ ∃ z ∈ Icc m z₁, TailSystem.cutPath
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) δ r u =
      atHeight (K' z + (τ.legColumn ℓ - (τ c).column) • w' z) z := by
  obtain ⟨ℓ, hℓ, t, -, hL, rfl, rfl⟩ := hu
  have ht : 2 * δ ≤ t := by
    have h3 := hδz ℓ hℓ
    unfold legLevel at h3 hL
    have h4 : τ.legSpeed ℓ * (2 * δ) ≤ τ.legSpeed ℓ * t := by linarith [hL.2]
    exact le_of_mul_le_mul_left h4 (τ.legSpeed_pos ℓ)
  exact ⟨ℓ, hℓ, _, hL, cutPath_update_rule_of_le h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hℓ ht
    (by linarith [hL.2])⟩

/-- **Where the cut ribbons meet.** Let the system of tails `τ` be separated and let the
splicing width `δ` be fine for it, with the splices above the level `z₁` of the replaced tail.
If the ribbons cut along the system with the replaced tail meet at two parameters, then the two
parameters are equal, or exactly one of them is loose. -/
theorem cutPath_update_rule_inj {δ η : ℝ} (hτ : τ.IsSeparated) (hf : τ.IsFine δ η)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r r' : Fin D.graph.ribbons} {u u' : ℝ}
    (hu : u ∈ Icc (-τ.endLead (r, false)) (1 + τ.endLead (r, true)))
    (hu' : u' ∈ Icc (-τ.endLead (r', false)) (1 + τ.endLead (r', true)))
    (he : TailSystem.cutPath
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) δ r u =
      TailSystem.cutPath
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) δ r' u') :
    (r = r' ∧ (u = u' ∨ D.graph.annular r = true ∧ |u - u'| = 1)) ∨
      (τ.IsLooseAt c m z₁ r u ∧ ¬τ.IsLooseAt c m z₁ r' u') ∨
      (¬τ.IsLooseAt c m z₁ r u ∧ τ.IsLooseAt c m z₁ r' u') := by
  have hδ := hf.pos
  by_cases h1 : τ.IsLooseAt c m z₁ r u
  · by_cases h2 : τ.IsLooseAt c m z₁ r' u'
    · -- two loose parameters: two points of the graphs of the new core and rows
      left
      obtain ⟨ℓ, hℓ, t, ht0, hL, rfl, rfl⟩ := h1
      obtain ⟨ℓ', hℓ', t', ht0', hL', rfl, rfl⟩ := h2
      have key : ∀ (ℓ₀ : D.graph.Leg) (t₀ : ℝ), ℓ₀.coupon = c → τ.legLevel ℓ₀ t₀ ∈ Icc m z₁ →
          2 * δ ≤ t₀ := by
        intro ℓ₀ t₀ hc hl
        have h3 := hδz ℓ₀ hc
        unfold legLevel at h3 hl
        have h4 : τ.legSpeed ℓ₀ * (2 * δ) ≤ τ.legSpeed ℓ₀ * t₀ := by linarith [hl.2]
        exact le_of_mul_le_mul_left h4 (τ.legSpeed_pos ℓ₀)
      rw [cutPath_update_rule_of_le h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hℓ (key ℓ t hℓ hL)
          (by linarith [hL.2]),
        cutPath_update_rule_of_le h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hℓ' (key ℓ' t' hℓ' hL')
          (by linarith [hL'.2])] at he
      obtain ⟨hv, hz⟩ := atHeight_injective he
      rw [← hz] at hv
      have hv' : (τ.legColumn ℓ - τ.legColumn ℓ') • w' (τ.legLevel ℓ t) = 0 := by
        have := add_left_cancel hv
        rw [← sub_eq_zero, ← sub_smul] at this
        simpa using this
      have hcol : τ.legColumn ℓ = τ.legColumn ℓ' := by
        rcases smul_eq_zero.1 hv' with h3 | h3
        · linarith
        · exact absurd h3 (hrow _ ⟨by linarith [hL.1], hL.2⟩)
      obtain rfl := τ.eq_of_legColumn_eq (hℓ.trans hℓ'.symm) hcol
      have htt : t = t' := by
        unfold legLevel at hz
        have h4 : τ.legSpeed ℓ * t = τ.legSpeed ℓ * t' := by linarith
        exact mul_left_cancel₀ (τ.legSpeed_pos ℓ).ne' h4
      subst htt
      exact ⟨rfl, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · by_cases h2 : τ.IsLooseAt c m z₁ r' u'
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · left
      rw [cutPath_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq hδ h1,
        cutPath_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq hδ h2] at he
      exact cutPath_inj hτ hf hu hu' he

/-- The ribbons cut along the system with the replaced tail meet at two parameters of the cut
diagram only if the two parameters are equal, or exactly one of them is loose. -/
theorem cutStrand_update_rule_inj {δ η : ℝ} (hτ : τ.IsSeparated) (hf : τ.IsFine δ η)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r r' : Fin D.graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (he : TailSystem.cutStrand
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) δ r s =
      TailSystem.cutStrand
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) δ r' s') :
    (r = r' ∧ (s = s' ∨ D.graph.annular r = true ∧ |s - s'| = 1)) ∨
      (τ.IsLooseAt c m z₁ r (τ.cutParam r s) ∧ ¬τ.IsLooseAt c m z₁ r' (τ.cutParam r' s')) ∨
      (¬τ.IsLooseAt c m z₁ r (τ.cutParam r s) ∧ τ.IsLooseAt c m z₁ r' (τ.cutParam r' s')) := by
  unfold cutStrand at he
  rw [cutParam_update_rule, cutParam_update_rule] at he
  rcases cutPath_update_rule_inj h hK' hw' hz₁ htop hm hfoot hrow hsq hτ hf hδz
    (τ.cutParam_mem r hs) (τ.cutParam_mem r' hs') he with ⟨rfl, h1⟩ | h1
  · left
    refine ⟨rfl, ?_⟩
    rcases h1 with h1 | ⟨hr, h1⟩
    · exact Or.inl (τ.cutParam_injective r h1)
    · rw [τ.cutParam_of_annular hr, τ.cutParam_of_annular hr] at h1
      exact Or.inr ⟨hr, h1⟩
  · exact Or.inr h1

/-- At a loose parameter of the cut diagram the ribbon cut along the system with the replaced
tail passes through a point of the graph of the new core and rows over the heights between `m`
and `z₁`, with the offset of the column of a leg of `c`. -/
theorem cutStrand_update_rule_of_isLooseAt {δ : ℝ} (hδ : 0 < δ)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r : Fin D.graph.ribbons} {s : ℝ} (hs : τ.IsLooseAt c m z₁ r (τ.cutParam r s)) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ ∃ z ∈ Icc m z₁, TailSystem.cutStrand
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) δ r s =
      atHeight (K' z + (τ.legColumn ℓ - (τ c).column) • w' z) z := by
  unfold cutStrand
  rw [cutParam_update_rule]
  exact cutPath_update_rule_of_isLooseAt h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hδz hs

/-- At a loose parameter of the cut diagram, the ribbon cut along the system with the replaced
tail passes through the point of the graph of the new core and rows, and the ribbon cut along
the given system through the point of the graph of the old core and rows, over the same height
between `m` and `z₁` and with the offset of the column of the same leg of `c`. -/
theorem exists_cutStrand_eq_of_isLooseAt {δ : ℝ} (hδ : 0 < δ)
    (hδz : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → z₁ ≤ τ.legLevel ℓ (2 * δ))
    {r : Fin D.graph.ribbons} {s : ℝ} (hs : τ.IsLooseAt c m z₁ r (τ.cutParam r s)) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ ∃ z ∈ Icc m z₁,
      TailSystem.cutStrand
        (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq)) δ r s =
          atHeight (K' z + (τ.legColumn ℓ - (τ c).column) • w' z) z ∧
      τ.cutStrand δ r s = atHeight (K z + (τ.legColumn ℓ - (τ c).column) • w z) z := by
  obtain ⟨ℓ, hℓ, t, -, hL, rfl, hu⟩ := hs
  have ht : 2 * δ ≤ t := by
    have h3 := hδz ℓ hℓ
    unfold legLevel at h3 hL
    have h4 : τ.legSpeed ℓ * (2 * δ) ≤ τ.legSpeed ℓ * t := by linarith [hL.2]
    exact le_of_mul_le_mul_left h4 (τ.legSpeed_pos ℓ)
  have hlt := h.lt_zero
  refine ⟨ℓ, hℓ, _, hL, ?_, ?_⟩
  · unfold cutStrand
    rw [cutParam_update_rule, hu]
    exact cutPath_update_rule_of_le h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hℓ ht
      (by linarith [hL.2])
  · unfold cutStrand
    rw [hu, τ.cutPath_eq_splice hδ ℓ (by linarith), τ.splice_of_ge hδ ℓ ht]
    subst hℓ
    unfold cont
    rw [τ.legCurve_of_legLevel_le ℓ (by linarith [hL.2]),
      h.chart_eq _ (by simp only; linarith [hL.2]), ruledChart]
    simp only [sub_add_cancel]

omit h hK' hw' hz₁ htop hfoot hrow hsq in
/-- Near the two ends of a ribbon of the cut diagram the parameters are not loose. -/
theorem eventually_not_isLooseAt (τ : D.TailSystem) (c : Fin D.graph.coupons) (z₁ : ℝ)
    (hm : 0 < m) (r : Fin D.graph.ribbons) (e : Bool) :
    ∀ᶠ s in 𝓝 (level e), ¬τ.IsLooseAt c m z₁ r (τ.cutParam r s) := by
  have hcont : Continuous (τ.cutParam r) := (τ.contDiff_cutParam r).continuous
  have hu₀ : τ.cutParam r (level e) = level e + outward e * τ.endLead (r, e) :=
    τ.cutParam_level r e
  -- the parameter is before the other end
  have hA : ∀ᶠ s in 𝓝 (level e), outward (!e) * (τ.cutParam r s - level (!e)) < 0 := by
    have hc : Continuous fun s => outward (!e) * (τ.cutParam r s - level (!e)) :=
      continuous_const.mul (hcont.sub continuous_const)
    refine hc.continuousAt.eventually_lt_const ?_
    have h0 := τ.endLead_nonneg (r, e)
    show outward (!e) * (τ.cutParam r (level e) - level (!e)) < 0
    rw [hu₀]
    cases e <;> simp only [level, outward, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false] <;> linarith
  -- beyond the end the continuation is below the level `m`
  have hB : ∀ᶠ s in 𝓝 (level e), ∀ ℓ : D.graph.Leg, D.graph.legEnd ℓ = (r, e) →
      τ.legLevel ℓ (outward e * (τ.cutParam r s - level e)) < m := by
    refine Filter.eventually_all.2 fun ℓ => ?_
    by_cases hb : D.graph.legEnd ℓ = (r, e)
    · have hc : Continuous fun s => τ.legLevel ℓ (outward e * (τ.cutParam r s - level e)) := by
        unfold legLevel
        exact continuous_const.sub (continuous_const.mul
          (continuous_const.mul (hcont.sub continuous_const)))
      refine (hc.continuousAt.eventually_lt_const ?_).mono fun s hs _ => hs
      have hL : τ.endLead (r, e) = τ.lead ℓ := by rw [← hb, τ.endLead_legEnd]
      show τ.legLevel ℓ (outward e * (τ.cutParam r (level e) - level e)) < m
      rw [hu₀, add_sub_cancel_left, ← mul_assoc, outward_mul_self, one_mul, hL, legLevel,
        τ.legSpeed_mul_lead, sub_self]
      exact hm
    · exact Filter.Eventually.of_forall fun s hb' => absurd hb' hb
  filter_upwards [hA, hB] with s hsA hsB
  rintro ⟨ℓ, -, t, ht0, hL, hr, hu⟩
  rcases Bool.eq_or_eq_not (D.graph.legEnd ℓ).2 e with he | he
  · have hb : D.graph.legEnd ℓ = (r, e) := Prod.ext hr he
    have ht : outward e * (τ.cutParam r s - level e) = t := by
      rw [hu, he, add_sub_cancel_left, ← mul_assoc, outward_mul_self, one_mul]
    have := hsB ℓ hb
    rw [ht] at this
    linarith [hL.1]
  · have ht : outward (!e) * (τ.cutParam r s - level (!e)) = t := by
      rw [hu, he, add_sub_cancel_left, ← mul_assoc, outward_mul_self, one_mul]
    linarith

/-- Near its two ends a ribbon cut along the system with the replaced tail is the ribbon cut
along the given system. -/
theorem cutStrand_update_rule_eventuallyEq {δ : ℝ} (hδ : 0 < δ) (r : Fin D.graph.ribbons)
    (e : Bool) : TailSystem.cutStrand
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ r =ᶠ[𝓝 (level e)] τ.cutStrand δ r :=
  (eventually_not_isLooseAt τ c z₁ hm r e).mono fun _ hs =>
    cutStrand_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hs

/-- Near its two ends the framing of a ribbon cut along the system with the replaced tail is
that of the ribbon cut along the given system. -/
theorem cutFraming_update_rule_eventuallyEq {δ : ℝ} (hδ : 0 < δ) (r : Fin D.graph.ribbons)
    (e : Bool) : TailSystem.cutFraming
      (Function.update τ c ((τ c).rule h K' w' hK' hw' hz₁ htop hm hfoot hrow hsq))
        δ r =ᶠ[𝓝 (level e)] τ.cutFraming δ r :=
  (eventually_not_isLooseAt τ c z₁ hm r e).mono fun _ hs =>
    cutFraming_update_rule h hK' hw' hz₁ htop hm hfoot hrow hsq hδ hs

end Rule

/-! ### Families of replacements -/

section Family

variable {t₁ : ℝ} {K w : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w) {K' w' : ℝ × ℝ → ℝ × ℝ}
  (hK' : ContDiff ℝ ∞ K') (hw' : ContDiff ℝ ∞ w') {z₁ m : ℝ} (hz₁ : z₁ < t₁ + (τ c).depth)
  (htop : ∀ p : ℝ × ℝ, z₁ ≤ p.2 → K' p = K p.2 ∧ w' p = w p.2) (hm : 0 < m)
  (hfoot : ∀ p : ℝ × ℝ, p.2 < m → K' p = K p.2 ∧ w' p = w p.2)
  (hrow : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 z₁ → w' p ≠ 0)
  (hsq : ∀ p : ℝ × ℝ, p.2 ∈ Ioc 0 z₁ → ∀ ξ ∈ Icc (-(τ c).halfWidth) (τ c).halfWidth,
    K' p + ξ • w' p ∈ openSquare)

/-- **Fine splicing widths for a family of replacements.** Let the system of tails `τ` be
separated. On a compact set of parameters of a family of replacements of the core and the rows
of a ruled tail, at which the new lower parts of the continuations do not pass through the
points where the ribbons are attached to the coupons, all splicing widths below one bound are
fine. The systems of the family need not be separated. -/
theorem exists_forall_isFine_ruleFamily (hτ : τ.IsSeparated) {Z : Set ℝ} (hZ : IsCompact Z)
    (hjun : ∀ s ∈ Z, ∀ ℓ ℓ' : D.graph.Leg, ℓ'.coupon = c → ∀ z ∈ Icc m z₁,
      atHeight (K' (s, z) + (τ.legColumn ℓ' - (τ c).column) • w' (s, z)) z ≠ D.legPath ℓ 0) :
    ∃ δ₁ > 0, ∀ s ∈ Z, ∀ δ ∈ Ioc 0 δ₁,
      ∃ η, (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s).IsFine δ η := by
  have hsm := isSmoothOn_ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq
  refine exists_forall_isFine_of_isCompact _ hZ (fun s hs ℓ ℓ' t ht => ?_)
    (fun s _ ℓ t => ((hsm.contDiffOn_cont ℓ).continuousOn.continuousAt
      (by simp : (univ : Set ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, t))))
    (fun s _ ℓ => ((hsm.contDiffOn_lead ℓ).continuousOn.continuousAt Filter.univ_mem))
  have hlead : TailSystem.lead (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s) ℓ' =
      τ.lead ℓ' := lead_update τ (by rfl) ℓ'
  rw [hlead] at ht
  by_cases hloose : ℓ'.coupon = c ∧ τ.legLevel ℓ' t ∈ Icc m z₁
  · have e := cont_update_rule_of_le h (hK'.comp (contDiff_prodMk_right s))
      (hw'.comp (contDiff_prodMk_right s)) hz₁ (fun z hz => htop (s, z) hz) hm
      (fun z hz => hfoot (s, z) hz) (fun z hz => hrow (s, z) hz) (fun z hz => hsq (s, z) hz)
      hloose.1 (t := t) (by linarith [hloose.2.2])
    rw [show TailSystem.cont (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s) ℓ' t = _ from e]
    exact hjun s hs ℓ ℓ' hloose.1 _ hloose.2
  · have e := cont_update_rule h (hK'.comp (contDiff_prodMk_right s))
      (hw'.comp (contDiff_prodMk_right s)) hz₁ (fun z hz => htop (s, z) hz) hm
      (fun z hz => hfoot (s, z) hz) (fun z hz => hrow (s, z) hz) (fun z hz => hsq (s, z) hz)
      ℓ' ht.1.le (fun hc hL => hloose ⟨hc, hL⟩)
    rw [show TailSystem.cont (ruleFamily h hK' hw' hz₁ htop hm hfoot hrow hsq s) ℓ' t = _ from e]
    exact fun he => τ.cont_ne_strand hτ ℓ' ht _ (level_mem_Icc _) (he.trans (D.legPath_zero ℓ))

end Family

end TailSystem

end Diagram

end RibbonGraphB

end
