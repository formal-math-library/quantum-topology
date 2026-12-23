/-
The points of the static set in the tubes of the charts of a sweep near an event.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepBound
import Canon.Lemmas.RibbonGraph.TailIndep.SweepChart
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCurves
import Canon.Lemmas.RibbonGraph.TailIndep.CutLoose

/-!
# The static set in the tubes of a sweep near an event

Near the time of an event of a generic sweep, the charts of the sweep carry a thin tube around
the axis of the feet of the coupon to a neighbourhood of the cable of the coupon below the
height `z₀` of the sweep. The only points of the static curves in the image of the tube are
points of the static curve of the event, at parameters close to the parameter of the event
(`RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_forall_eq_of_staticCurve_eq`): below
the height `b` of the sweep the static set is assumed to stay away from the tube, and at the
heights at which the cores move a point of the static set in the tube is close to the core.
In particular the images of the tube contain no point at which a ribbon is attached to a coupon
(`RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_forall_legPath_ne`), and for small
splicing widths the splices of the cut ribbons miss them
(`RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_forall_splice_ne`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A function whose derivative has the sign `e` on an interval passes from beyond `x₀ - e r`
to beyond `x₀ + e r` between two points of the interval; a point of the interval at which it is
within `r` of `x₀` lies between these two points. -/
theorem mem_Icc_of_abs_sub_le_of_deriv_pos {f : ℝ → ℝ} {e x₀ r a b t₁ t₂ u : ℝ}
    (he : e = 1 ∨ e = -1) (hd : ∀ t ∈ Icc a b, 0 < e * deriv f t) (ht₁ : t₁ ∈ Icc a b)
    (ht₂ : t₂ ∈ Icc a b) (hl : r ≤ e * (x₀ - f t₁)) (hr : r ≤ e * (f t₂ - x₀))
    (hu : u ∈ Icc a b) (h : |f u - x₀| ≤ r) : u ∈ Icc t₁ t₂ := by
  have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t := fun t ht =>
    differentiableAt_of_deriv_ne_zero fun h0 => by
      have := hd t ht
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
  have hmono : StrictMonoOn (fun t => e * f t) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht => ((hdiff t ht).continuousAt.const_mul e).continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    rw [deriv_const_mul e (hdiff t ht')]
    exact hd t ht'
  have habs : |e * (f u - x₀)| ≤ r := by
    rw [abs_mul]
    rcases he with rfl | rfl
    · simpa using h
    · simpa using h
  obtain ⟨h1, h2⟩ := abs_le.1 habs
  constructor
  · by_contra hlt
    have := hmono hu ht₁ (not_le.1 hlt)
    simp only at this
    nlinarith
  · by_contra hlt
    have := hmono ht₂ hu (not_le.1 hlt)
    simp only at this
    nlinarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- Below the height `b` of a sweep that lies in the margin of the tail, the charts of the
sweep are explicit. -/
theorem affineChart_of_lt (hb : S.b ≤ (τ c).margin) (μ₀ lam s : ℝ) {q : ℝ × ℝ × ℝ}
    (hq : q.2.2 < S.b) :
    affineChart S.A (S.rows μ₀) (S.normal lam) ((τ c).shift + (τ c).column) (s, q) =
      (1 / 2 - q.2.1, (τ c).shift + (τ c).column +
        (q.1 - ((τ c).shift + (τ c).column)) * squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ q.2.2 +
          q.2.1 * (lam * smoothStep S.a S.b q.2.2), q.2.2) := by
  have hz : q.2.2 ≤ S.t₁ + (τ c).depth := by linarith [S.b_lt, S.z₀_lt, S.z₁_lt]
  obtain ⟨hK, hw⟩ := S.isRuled.foot (hq.trans_le hb) hz
  have hA : S.A (s, q.2.2) = (1 / 2, (τ c).shift + (τ c).column) := by
    rw [S.eq_of_notMem (s, q.2.2) fun h => absurd h.1 (not_lt.2 hq.le), hK]
  simp only [affineChart, hA, rows, normal, hw, atHeight]
  ext
  · simp
    ring
  · simp
  · rfl

/-- The position of a point of a chart of a sweep relative to the core of its height. -/
theorem affineChart_sub (μ₀ lam x₀ s : ℝ) (q : ℝ × ℝ × ℝ) :
    ((affineChart S.A (S.rows μ₀) (S.normal lam) x₀ (s, q)).1,
      (affineChart S.A (S.rows μ₀) (S.normal lam) x₀ (s, q)).2.1) - S.A (s, q.2.2) =
      (q.1 - x₀) • S.rows μ₀ (s, q.2.2) + q.2.1 • S.normal lam (s, q.2.2) := by
  simp only [affineChart, atHeight_fst, atHeight_snd_fst, Prod.mk.eta]
  abel

variable {S}

/-- **Near an event of a generic sweep, the static curves meet the thin tubes of the charts
only along the static curve of the event.** Suppose that the height `b` of the sweep lies in the
margin of the tail and that below it the static set lies in the plane of the feet, farther than
`r` from the axis `x₀` of the feet of the coupon. Then for every small squeeze factor `μ₀` and
every time `s` within `κ * μ₀` of the time of the event: if the chart of the time `s` carries a
point `q` with `|q.1 - x₀| ≤ r`, `|q.2.1| ≤ L * μ₀` and a height up to `z₀` to the point of the
parameter `t` of a static curve, then the height of `q` is one at which the cores move, the
curve is that of the event and `t` is within `Λ * μ₀` of the parameter of the event. -/
theorem IsGeneric.exists_forall_eq_of_staticCurve_eq
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁))
    {i₀ : Fin D.graph.ribbons ⊕ D.graph.Leg} {p₀ : ℝ × ℝ}
    (hev : S.IsEvent τ.staticCurve (τ.staticEnd c S.z₁) i₀ p₀) (hb : S.b ≤ (τ c).margin)
    {r : ℝ} (hlow : ∀ P ∈ τ.staticSet c S.z₁, P.2.2 ≤ S.b →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)|)
    {lam : ℝ} (hlam : |lam| ≤ 1) {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) :
    ∃ Λ > 0, ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ s : ℝ, |s - p₀.1| ≤ κ * μ₀ → ∀ q : ℝ × ℝ × ℝ,
      |q.1 - ((τ c).shift + (τ c).column)| ≤ r → |q.2.1| ≤ L * μ₀ → q.2.2 ≤ S.z₀ →
      ∀ i, ∀ t ∈ Icc 0 (τ.staticEnd c S.z₁ i), τ.staticCurve i t =
        affineChart S.A (S.rows μ₀) (S.normal lam) ((τ c).shift + (τ c).column) (s, q) →
      q.2.2 ∈ Icc S.b S.z₀ ∧ i = i₀ ∧ |t - p₀.2| ≤ Λ * μ₀ := by
  set x₀ := (τ c).shift + (τ c).column with hx₀
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := S.b) (b := S.z₀)).exists_bound_of_continuousOn
    S.isRuled.contDiff_row.continuous.continuousOn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW S.b ⟨le_rfl, S.b_lt.le⟩)
  set M := (|r| + 2 * L) * W with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) hW0
  obtain ⟨Lam, hLam, hiso⟩ := hgen.exists_isolated τ.contDiff_staticCurve hev
  obtain ⟨ε₁, hε₁, hiso⟩ := hiso M κ hM0 hκ
  refine ⟨Lam * M + 1, by positivity, min ε₁ 1, lt_min hε₁ one_pos, ?_⟩
  intro μ₀ hμ s hs q hq1 hq2 hq3 i t ht e
  have hμ0 : 0 < μ₀ := hμ.1
  have hμ1 : μ₀ ≤ 1 := hμ.2.trans (min_le_right _ _)
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hq1
  have h0 : (0 : ℝ) ≤ S.z₁ := by linarith [S.a_pos, S.a_lt, S.b_lt, S.z₀_lt]
  have hz₁ : S.z₁ ≤ (τ c).depth := by linarith [S.z₁_lt, S.isRuled.lt_zero]
  have hmem : affineChart S.A (S.rows μ₀) (S.normal lam) x₀ (s, q) ∈ τ.staticSet c S.z₁ := by
    rw [← e]
    exact τ.staticCurve_mem_staticSet h0 hz₁ i ht
  rcases lt_or_ge q.2.2 S.b with hlt | hge
  · -- below the height `b` the static set stays away from the tube
    exfalso
    have hP := hlow _ hmem (by rw [affineChart_snd_snd]; exact hlt.le)
    rw [S.affineChart_of_lt hb μ₀ lam s hlt] at hP
    obtain ⟨h1, h2⟩ := hP
    have hy : q.2.1 = 0 := by
      have : (1 : ℝ) / 2 - q.2.1 = 1 / 2 := h1
      linarith
    have hsq0 := squeezeProfile_pos (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁) hμ0 hμ1 q.2.2
    have hsq1 := squeezeProfile_le_one (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁) hμ1 q.2.2
    have h3 : |(q.1 - x₀) * squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ q.2.2| ≤ r := by
      rw [abs_mul, abs_of_pos hsq0]
      exact (mul_le_mul hq1 hsq1 hsq0.le hr0).trans (by rw [mul_one])
    simp only [hy, zero_mul, add_zero] at h2
    rw [← hx₀, add_sub_cancel_left] at h2
    exact absurd h3 (not_le.2 h2)
  · have hz : q.2.2 ∈ Icc S.b S.z₀ := ⟨hge, hq3⟩
    refine ⟨hz, ?_⟩
    have hheight : (τ.staticCurve i t).2.2 ∈ Icc S.b S.z₀ := by
      rw [e, affineChart_snd_snd]
      exact hz
    have hgap : ‖S.gap (τ.staticCurve i) (s, t)‖ ≤ M * μ₀ := by
      have e1 : S.gap (τ.staticCurve i) (s, t) =
          (q.1 - x₀) • S.rows μ₀ (s, q.2.2) + q.2.1 • S.normal lam (s, q.2.2) := by
        rw [← S.affineChart_sub, gap, e, affineChart_snd_snd]
      have hw := hW q.2.2 hz
      have hn := S.norm_normal_le hlam (s, q.2.2)
      have hrow : S.rows μ₀ (s, q.2.2) = μ₀ • S.w q.2.2 := S.rows_of_mem μ₀ hz
      have h1 : ‖(q.1 - x₀) • S.rows μ₀ (s, q.2.2)‖ ≤ |r| * μ₀ * W := by
        rw [hrow, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ0,
          ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hq1.trans (le_abs_self r)) hμ0.le) hw
          (norm_nonneg _) (by positivity)
      have h2 : ‖q.2.1 • S.normal lam (s, q.2.2)‖ ≤ L * μ₀ * (2 * W) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hq2 (hn.trans (by simpa using hw)) (norm_nonneg _) (by positivity)
      rw [e1]
      calc ‖(q.1 - x₀) • S.rows μ₀ (s, q.2.2) + q.2.1 • S.normal lam (s, q.2.2)‖
          ≤ |r| * μ₀ * W + L * μ₀ * (2 * W) := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = M * μ₀ := by rw [hM]; ring
    obtain ⟨rfl, hdist⟩ := hiso μ₀ ⟨hμ0, hμ.2.trans (min_le_left _ _)⟩ s hs i t ht hheight hgap
    refine ⟨rfl, hdist.trans ?_⟩
    nlinarith

/-- **Near an event of a generic sweep, the thin tubes of the charts contain no point at which
a ribbon is attached to a coupon.** -/
theorem IsGeneric.exists_forall_legPath_ne
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁))
    {i₀ : Fin D.graph.ribbons ⊕ D.graph.Leg} {p₀ : ℝ × ℝ}
    (hev : S.IsEvent τ.staticCurve (τ.staticEnd c S.z₁) i₀ p₀) (hb : S.b ≤ (τ c).margin)
    {r : ℝ} (hlow : ∀ P ∈ τ.staticSet c S.z₁, P.2.2 ≤ S.b →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)|)
    {lam : ℝ} (hlam : |lam| ≤ 1) {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) :
    ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ s : ℝ, |s - p₀.1| ≤ κ * μ₀ → ∀ q : ℝ × ℝ × ℝ,
      |q.1 - ((τ c).shift + (τ c).column)| ≤ r → |q.2.1| ≤ L * μ₀ → q.2.2 ≤ S.z₀ →
      ∀ ℓ : D.graph.Leg, D.legPath ℓ 0 ≠
        affineChart S.A (S.rows μ₀) (S.normal lam) ((τ c).shift + (τ c).column) (s, q) := by
  obtain ⟨Λ, hΛ, ε₁, hε₁, h⟩ :=
    hgen.exists_forall_eq_of_staticCurve_eq hev hb hlow hlam hκ hL
  have hp := hgen.parameter_mem i₀ p₀ hev
  set g := min p₀.2 (τ.staticEnd c S.z₁ i₀ - p₀.2) with hg
  have hg0 : 0 < g := lt_min hp.1 (by linarith [hp.2])
  refine ⟨min ε₁ (g / (2 * Λ)), lt_min hε₁ (by positivity), ?_⟩
  intro μ₀ hμ s hs q hq1 hq2 hq3 ℓ e
  rw [D.legPath_zero] at e
  have hlev : level (D.graph.legEnd ℓ).2 ∈
      Icc (0 : ℝ) (τ.staticEnd c S.z₁ (.inl (D.graph.legEnd ℓ).1)) := by
    rw [τ.staticEnd_inl]
    cases (D.graph.legEnd ℓ).2 <;> simp [level]
  obtain ⟨-, hi, ht⟩ := h μ₀ ⟨hμ.1, hμ.2.trans (min_le_left _ _)⟩ s hs q hq1 hq2 hq3
    (.inl (D.graph.legEnd ℓ).1) _ hlev e
  have hμ2 : Λ * μ₀ ≤ g / 2 := by
    have := hμ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hend : τ.staticEnd c S.z₁ i₀ = 1 := by rw [← hi, τ.staticEnd_inl]
  have hg1 : g ≤ p₀.2 := min_le_left _ _
  have hg2 : g ≤ 1 - p₀.2 := by
    rw [← hend]
    exact min_le_right _ _
  have := abs_le.1 (ht.trans hμ2)
  cases hb' : (D.graph.legEnd ℓ).2
  · rw [hb'] at this
    simp only [level, Bool.false_eq_true, if_false] at this
    linarith [this.1]
  · rw [hb'] at this
    simp only [level, if_true] at this
    linarith [this.2]

/-- **Near an event of a generic sweep, the splices of a clear system of tails miss the band
of the coupon and the thin tubes of the charts**, for all small splicing widths. -/
theorem IsGeneric.exists_forall_splice_ne (hτ : τ.IsClear)
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁))
    {i₀ : Fin D.graph.ribbons ⊕ D.graph.Leg} {p₀ : ℝ × ℝ}
    (hev : S.IsEvent τ.staticCurve (τ.staticEnd c S.z₁) i₀ p₀) (hb : S.b ≤ (τ c).margin)
    {r : ℝ} (hlow : ∀ P ∈ τ.staticSet c S.z₁, P.2.2 ≤ S.b →
      P.1 = 1 / 2 ∧ r < |P.2.1 - ((τ c).shift + (τ c).column)|)
    {lam : ℝ} (hlam : |lam| ≤ 1) {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) :
    ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∃ δ₂ > 0, ∀ δ ∈ Ioo 0 δ₂, ∀ ℓ : D.graph.Leg, ∀ t ∈ Icc 0 (2 * δ),
      τ.splice δ ℓ t ∉ (τ c).chart '' (τ c).band ∧
      ∀ s : ℝ, |s - p₀.1| ≤ κ * μ₀ → ∀ q : ℝ × ℝ × ℝ,
        |q.1 - ((τ c).shift + (τ c).column)| ≤ r → |q.2.1| ≤ L * μ₀ → 0 ≤ q.2.2 →
        q.2.2 ≤ S.z₀ → τ.splice δ ℓ t ≠
          affineChart S.A (S.rows μ₀) (S.normal lam) ((τ c).shift + (τ c).column) (s, q) := by
  obtain ⟨ε, hε, h⟩ := hgen.exists_forall_legPath_ne hev hb hlow hlam hκ hL
  refine ⟨ε, hε, fun μ₀ hμ => ?_⟩
  set x₀ := (τ c).shift + (τ c).column with hx₀
  -- the closed tubes of the times of the window
  set Q : Set (ℝ × ℝ × ℝ × ℝ) := Icc (p₀.1 - κ * μ₀) (p₀.1 + κ * μ₀) ×ˢ
    (Icc (x₀ - r) (x₀ + r) ×ˢ (Icc (-(L * μ₀)) (L * μ₀) ×ˢ Icc (0 : ℝ) S.z₀)) with hQ
  have hQc : IsCompact Q :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hcont : Continuous (affineChart S.A (S.rows μ₀) (S.normal lam) x₀) := by
    have := contDiffOn_affineChart (x₀ := x₀) (U := univ) S.contDiff.contDiffOn
      (S.contDiff_rows μ₀).contDiffOn (S.contDiff_normal lam).contDiffOn
    rw [univ_prod_univ, contDiffOn_univ] at this
    exact this.continuous
  set T : Set (ℝ × ℝ × ℝ) := (τ c).chart '' (τ c).band ∪
    affineChart S.A (S.rows μ₀) (S.normal lam) x₀ '' Q with hT
  have hTc : IsClosed T :=
    (((isCompact_Icc.prod isCompact_Icc).image (τ c).chart_contDiff.continuous).union
      (hQc.image hcont)).isClosed
  have hj : ∀ ℓ : D.graph.Leg, D.legPath ℓ 0 ∉ T := by
    rintro ℓ (hband | ⟨⟨s, q⟩, hq, e⟩)
    · rw [D.legPath_zero] at hband
      refine hτ.strand_notMem c _ _ ?_ hband
      cases (D.graph.legEnd ℓ).2 <;> simp [level]
    · obtain ⟨hs, hq1, hq2, hq3⟩ := hq
      refine h μ₀ hμ s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) q
        (abs_le.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)
        (abs_le.2 ⟨hq2.1, hq2.2⟩) hq3.2 ℓ e.symm
  obtain ⟨δ₂, hδ₂, hsp⟩ := τ.exists_forall_splice_notMem hTc hj
  refine ⟨δ₂, hδ₂, fun δ hδ ℓ t ht => ⟨fun hmem => hsp δ hδ ℓ t ht (Or.inl hmem), ?_⟩⟩
  intro s hs q hq1 hq2 hq0 hq3 e
  refine hsp δ hδ ℓ t ht (Or.inr ⟨(s, q), ⟨?_, ?_, ?_, hq0, hq3⟩, e.symm⟩)
  · exact ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
  · exact ⟨by linarith [(abs_le.1 hq1).1], by linarith [(abs_le.1 hq1).2]⟩
  · exact ⟨(abs_le.1 hq2).1, (abs_le.1 hq2).2⟩

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
