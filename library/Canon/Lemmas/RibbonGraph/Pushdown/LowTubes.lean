/-
The lower parts of tubes along tails.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.StraightFamily
import Canon.Lemmas.RibbonGraph.Tail.Narrow
import Canon.Lemmas.RibbonGraph.TailExists.Exists

/-!
# The lower parts of tubes along tails

The margins of the tails of a system can be made one small number `m`. A thin tube along a
descending tail is then a translation where it is not above the height `7 m / 8`, and next to the
square of its coupon it is high. So straightening legs in thin tubes changes nothing low in the
cube.

## Main results

* `RibbonGraphB.Diagram.exists_tailSystem_margin`: tails with one small margin.
* `RibbonGraphB.Diagram.TailSystem.exists_heightRadius`: thin tubes are translations low in the
  cube, and high next to the squares.
* `RibbonGraphB.Diagram.TailSystem.LegWindows.mem_straightened_figure_iff_of_low`: straightening
  changes nothing low in the cube.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- Below the margin the front tube is a translation, also nearby. -/
theorem frontTube_foot {v : ℝ × ℝ × ℝ} (hv : v.2.2 < T.margin - T.depth) :
    frontTube T.chart =ᶠ[𝓝 v] fun w => w + (1 / 2, T.shift, T.depth) := by
  filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).mem_nhds hv]
    with w hw
  have hev : T.chart =ᶠ[𝓝 w.2] fun p => (1 / 2, (T.shift, T.depth).1 + p.1,
      (T.shift, T.depth).2 + p.2) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hw] with p hp
    rw [T.chart_foot p hp, add_comm p.2]
  refine (frontTube_of_eventuallyEq hev w.1).trans ?_
  ext <;> simp <;> ring

/-- Below the margin the front tube keeps all vectors. -/
theorem fderiv_frontTube_foot {v : ℝ × ℝ × ℝ} (hv : v.2.2 < T.margin - T.depth)
    (w : ℝ × ℝ × ℝ) : fderiv ℝ (frontTube T.chart) v w = w := by
  rw [(T.frontTube_foot hv).fderiv_eq, fderiv_add_const, fderiv_fun_id]
  rfl

/-- On the band of a descending tail the heights are at least the margin above the foot. -/
theorem margin_le_height (hmono : T.IsMonotone) {q : ℝ × ℝ} (hq : q ∈ T.band)
    (hle : T.margin - T.depth ≤ q.2) : T.margin ≤ (T.chart q).2.2 := by
  have hm := T.margin_pos
  have hmd := T.margin_lt
  have hC : Continuous fun t : ℝ => (T.chart (q.1, t)).2.2 :=
    (T.chart_contDiff.continuous.comp (Continuous.prodMk continuous_const continuous_id)).snd.snd
  have hM : MonotoneOn (fun t : ℝ => (T.chart (q.1, t)).2.2) (Icc (-T.depth) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hC.continuousOn
      (((T.chart_contDiff.comp (contDiff_const.prodMk contDiff_id)).snd.snd.differentiable
        (by simp)).differentiableOn) fun t ht => ?_
    have h1 : HasDerivAt (fun t : ℝ => (T.chart (q.1, t)).2.2)
        (fderiv ℝ T.chart (q.1, t) (0, 1)).2.2 t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
          ((T.chart_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t q.1).prodMk (hasDerivAt_id t)))
    rw [h1.deriv]
    exact (hmono (q.1, t) ⟨hq.1, interior_subset ht⟩).le
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt ha (T.margin_pos))
  have htb : t - T.depth ∈ Icc (-T.depth) 0 := by
    constructor <;> linarith [(max_lt_iff.1 ht1).2]
  have h := hM htb ⟨hq.2.1, hq.2.2⟩ (by linarith)
  simp only [T.chart_foot (q.1, t - T.depth) (by simp only; linarith)] at h
  linarith [(max_lt_iff.1 ht1).1]

end Tail

/-- **Tails with one small margin.** Between given bounds of the centre line of the bottom face
that enclose no point of the bottom there is a clear system of descending tails with disjoint
bands, whose feet follow each other in the order of the coupons and whose margins are one number,
at most a given one. -/
theorem exists_tailSystem_margin (D : Diagram A B) {a b δ : ℝ} (h0 : 0 < a) (hab : a < b)
    (h1 : b < 1) (hδ : 0 < δ) (hA : ∀ p ∈ A.pts, ∀ y ∈ Icc a b, p.1 ≠ (1 / 2, y)) :
    ∃ (τ : D.TailSystem) (m : ℝ), 0 < m ∧ m ≤ δ ∧ (∀ c, (τ c).margin = m) ∧ τ.IsClear ∧
      (∀ c, (τ c).IsMonotone) ∧
      (∀ c c', c ≠ c' → Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' (τ c').band)) ∧
      (∀ c c', ∀ q ∈ (τ c).band, q.2 < 0 → (τ c).chart q ∉ D.plaque c' '' unitSquare) ∧
      (∀ c, a < (τ c).shift + (τ c).column - (τ c).halfWidth ∧
        (τ c).shift + (τ c).column + (τ c).halfWidth < b) ∧
      ∀ c c', c < c' → (τ c).shift + (τ c).column + (τ c).halfWidth <
        (τ c').shift + (τ c').column - (τ c').halfWidth := by
  obtain ⟨τ, hfan, -, hband, hmono, -, hfoot, horder, hoff⟩ := D.exists_tailSystem h0 hab h1 hA
  obtain ⟨m, hm, hle⟩ := TailExists.exists_pos_forall_finite (ι := Fin D.graph.coupons)
    (P := fun c m => m ≤ (τ c).margin) fun c => ⟨_, (τ c).margin_pos, fun _ _ h => h⟩
  have hm' : ∀ c, min m δ ≤ (τ c).margin := fun c =>
    hle c _ (lt_min hm hδ) (min_le_left _ _)
  refine ⟨fun c => { τ c with
      margin := min m δ
      margin_pos := lt_min hm hδ
      margin_lt := (hm' c).trans_lt (τ c).margin_lt
      chart_eq := fun q hq => (τ c).chart_eq q (by linarith [hm' c])
      chart_foot := fun q hq => (τ c).chart_foot q (by linarith [hm' c]) },
    min m δ, lt_min hm hδ, min_le_right _ _, fun _ => rfl, ?_, hmono, hband, hoff, hfoot, horder⟩
  exact ⟨hfan.isClear.strand_notMem, hfan.isClear.disjoint, hfan.isClear.injOn⟩

namespace TailSystem

variable {τ : D.TailSystem}

/-- **Thin tubes are translations low in the cube.** For tails with the margin `m` and coupons
above the height `2 m`, a point of a thin tube either has the third coordinate of a point of the
foot or is above the height `7 m / 8`, and next to the square it is above `m`. -/
theorem exists_heightRadius {m : ℝ} (hm : 0 < m) (hmargin : ∀ c, (τ c).margin = m)
    (hmono : ∀ c, (τ c).IsMonotone)
    (hhigh : ∀ c, ∀ q ∈ unitSquare, 2 * m < (D.plaque c q).2.2) :
    ∃ η₀, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      (∀ c, ∀ v ∈ τ.pushTube η₀ c,
        v.2.2 < m - (τ c).depth ∨ 7 * m / 8 < (frontTube (τ c).chart v).2.2) ∧
      ∀ c, ∀ v ∈ Metric.thickening η₀ (({0} : Set ℝ) ×ˢ unitSquare),
        m < (frontTube (τ c).chart v).2.2 := by
  obtain ⟨η₀, hη₀, h⟩ := TailExists.exists_pos_forall_finite (ι := Fin D.graph.coupons)
    (P := fun c η =>
      (∀ v ∈ τ.pushTube η c,
        v.2.2 < m - (τ c).depth ∨ 7 * m / 8 < (frontTube (τ c).chart v).2.2) ∧
      ∀ v ∈ Metric.thickening η (({0} : Set ℝ) ×ˢ unitSquare),
        m < (frontTube (τ c).chart v).2.2) (fun c => by
    have hc : Continuous fun v => (frontTube (τ c).chart v).2.2 :=
      (contDiff_frontTube (τ c).chart_contDiff).continuous.snd.snd
    obtain ⟨η₁, hη₁, hs₁⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
      (τ c).isCompact_pushRegion).exists_thickening_subset_open
        ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).union
          (isOpen_lt continuous_const hc))
        (t := {v : ℝ × ℝ × ℝ | v.2.2 < m - (τ c).depth} ∪
          {v | 7 * m / 8 < (frontTube (τ c).chart v).2.2}) (by
        rintro ⟨x, q⟩ ⟨rfl, hq⟩
        simp only [mem_union, mem_ofPred_eq, frontTube_zero]
        rcases (τ c).mem_square_or_of_mem_pushRegion hq with hq | ⟨hq, -, -⟩
        · rw [(τ c).chart_eq_plaque hq]
          exact Or.inr (by linarith [hhigh c q hq])
        · rcases lt_or_ge q.2 (m - (τ c).depth) with h | h
          · exact Or.inl h
          · have := (τ c).margin_le_height (hmono c) hq (by rw [hmargin c]; exact h)
            rw [hmargin c] at this
            exact Or.inr (by linarith))
    obtain ⟨η₂, hη₂, hs₂⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
      (isCompact_Icc.prod isCompact_Icc)).exists_thickening_subset_open
        (isOpen_lt continuous_const hc) (s := ({0} : Set ℝ) ×ˢ unitSquare)
        (t := {v | m < (frontTube (τ c).chart v).2.2}) (by
        rintro ⟨x, q⟩ ⟨rfl, hq⟩
        simp only [mem_ofPred_eq, frontTube_zero, (τ c).chart_eq_plaque hq]
        linarith [hhigh c q hq])
    exact ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η _ hle =>
      ⟨fun v hv => hs₁ (Metric.thickening_mono (hle.trans (min_le_left _ _)) _ hv),
        fun v hv => hs₂ (Metric.thickening_mono (hle.trans (min_le_right _ _)) _ hv)⟩⟩)
  have h' := fun c => h c (min η₀ (1 / 2)) (lt_min hη₀ (by norm_num)) (min_le_left _ _)
  exact ⟨_, lt_min hη₀ (by norm_num), min_le_right _ _, fun c => (h' c).1, fun c => (h' c).2⟩

namespace LegWindows

variable (W : τ.LegWindows)

/-- In a thin tube a point of a leg that is straightened is next to the square. -/
theorem straight_mem_thickening (hη : W.η ≤ W.gap) (hη1 : W.η < 1) (ℓ : D.graph.Leg) {u s : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hw : |s - τ.legParam ℓ| ≤ W.ρ) :
    straightPoint (D.legX ℓ) (u * straightWeight (τ.legParam ℓ) W.ρ s) (W.point ℓ s) ∈
      Metric.thickening W.η (({0} : Set ℝ) ×ˢ unitSquare) := by
  obtain ⟨hv, hy, -, -⟩ := W.straight ℓ u hu s (by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hw)
  have hz := W.point_height_side ℓ hs (hw.trans W.ρ_le)
  obtain ⟨p, ⟨hp0, hp⟩, hd⟩ := Metric.mem_thickening_iff.1 hv
  refine Metric.mem_thickening_iff.2 ⟨p, ⟨hp0, ?_⟩, hd⟩
  rcases hp with hp | hp
  · exact hp
  exfalso
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
    Real.dist_eq, abs_lt, abs_lt, abs_lt] at hd
  obtain ⟨-, ⟨hdy, -⟩, -, hdz⟩ := hd
  rw [abs_lt] at hy
  cases h : ℓ.top
  · have := W.gap_lt_column ℓ h
    linarith [hp.1.1]
  · simp only [h, outward, level, if_true, one_mul, straightPoint] at hz hdz
    linarith [hp.2.2]

/-- **Straightening changes nothing low in the cube**, if next to the squares the tubes are
higher. -/
theorem mem_straightened_figure_iff_of_low (hη : W.η ≤ W.gap) (hη1 : W.η < 1) {h₀ : ℝ}
    (hhigh : ∀ c, ∀ v ∈ Metric.thickening W.η (({0} : Set ℝ) ×ˢ unitSquare),
      h₀ < (frontTube (τ c).chart v).2.2)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1.2.2 ≤ h₀) :
    z ∈ (W.straightened (right_mem_Icc.2 zero_le_one)).figure.1 ↔ z ∈ D.figure.1 := by
  -- where the ribbon is low at either end of the straightening, it stands still
  have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ((W.moved r (1, s)).2.2 ≤ h₀ ∨ (D.strand r s).2.2 ≤ h₀) →
        W.moved r (1, s) = D.strand r s ∧ W.movedFraming r (1, s) = D.framing r s ∧
          deriv (fun t => W.moved r (1, t)) s = deriv (D.strand r) s := by
    intro r s hs hor
    have hno : ∀ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r →
        3 * W.ρ / 4 < |s - τ.legParam ℓ| := by
      intro ℓ hr
      by_contra hle
      rw [not_lt] at hle
      have hlt : |s - τ.legParam ℓ| < W.ρ := by linarith [W.ρ_pos]
      have hm : ∀ u ∈ Icc (0 : ℝ) 1, h₀ < (W.moved r (u, s)).2.2 := fun u hu => by
        rw [W.moved_eq hr (z := (u, s)) hlt]
        exact hhigh _ _ (W.straight_mem_thickening hη hη1 ℓ hu hs hlt.le)
      rcases hor with h | h
      · exact absurd (hm 1 (right_mem_Icc.2 zero_le_one)) (not_lt.2 h)
      · have := hm 0 (left_mem_Icc.2 zero_le_one)
        rw [(W.moved_zero r s).1] at this
        exact absurd this (not_lt.2 h)
    have he := W.eventually_moved (z := ((1 : ℝ), s)) hno
    exact ⟨he.self_of_nhds.1, he.self_of_nhds.2, Filter.EventuallyEq.deriv_eq
      (((Continuous.prodMk continuous_const continuous_id).tendsto s).eventually
        (he.mono fun _ hw => hw.1))⟩
  constructor <;> rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
  · obtain ⟨e1, e2, e3⟩ := key r s hs (Or.inl hz)
    refine ⟨r, s, hs, a, ha, b, hb, e, ?_⟩
    simp only [straightened, e1, e2, e3]
  · obtain ⟨e1, e2, e3⟩ := key r s hs (Or.inr hz)
    refine ⟨r, s, hs, a, ha, b, hb, e, ?_⟩
    simp only [straightened, e1, e2, e3]

end LegWindows

end TailSystem

end Diagram

end RibbonGraphB

end
