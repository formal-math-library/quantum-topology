/-
Windows around the legs of a ribbon diagram inside tubes along tails.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.Tubes
import Canon.Lemmas.RibbonGraph.Pushdown.LegCoordinates
import Canon.Lemmas.RibbonGraph.Pushdown.Straighten
import Canon.Lemmas.RibbonGraph.Tail.Legs

/-!
# Windows around legs

For a system of tails with tubes along them, windows around the attached ends of the ribbons are
chosen on which every leg has coordinates in the tube of its coupon, can be straightened there,
and keeps apart from the other legs of its base; the ribbons meet the tubes in these windows
only.

## Main definitions

* `RibbonGraphB.Diagram.TailSystem.LegWindows`: such windows, with the tubes.

## Main results

* `RibbonGraphB.Diagram.TailSystem.exists_legWindows`: they exist, with small tubes.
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

namespace TailSystem

variable (τ : D.TailSystem)

/-- The parameter of the end of the ribbon of a leg that is attached. -/
def legParam (_ : D.TailSystem) (ℓ : D.graph.Leg) : ℝ :=
  level (D.graph.legEnd ℓ).2

/-- Windows around the legs: a radius `η` of the tubes, coordinates `point` and `frame` of each
leg on the window of radius `ρa`, in which alone the ribbons meet the tubes, and a radius `ρ` on
which the legs can be straightened inside the tubes, within `gap` of their columns. -/
structure LegWindows where
  /-- The radius of the tubes. -/
  η : ℝ
  /-- The radius of the windows in which the ribbons may meet the tubes. -/
  ρa : ℝ
  /-- The radius of the windows of straightening. -/
  ρ : ℝ
  /-- A number below which two legs of one base keep their distance. -/
  gap : ℝ
  /-- The coordinates of the core of a leg. -/
  point : D.graph.Leg → ℝ → ℝ × ℝ × ℝ
  /-- The coordinates of the framing of a leg. -/
  frame : D.graph.Leg → ℝ → ℝ × ℝ × ℝ
  radius : τ.IsTubeRadius η
  gap_pos : 0 < gap
  gap_lt_sub : ∀ ℓ ℓ' : D.graph.Leg, ℓ.coupon = ℓ'.coupon → ℓ.top = ℓ'.top → ℓ ≠ ℓ' →
    3 * gap < |D.legX ℓ - D.legX ℓ'|
  gap_lt_column : ∀ ℓ : D.graph.Leg, ℓ.top = false →
    D.legX ℓ + 2 * gap < (τ ℓ.coupon).column - (τ ℓ.coupon).halfWidth
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ ρa
  ρa_lt : ρa < 1 / 3
  point_contDiff : ∀ ℓ, ContDiffOn ℝ ∞ (point ℓ) (Metric.closedBall (τ.legParam ℓ) ρa)
  frame_contDiff : ∀ ℓ, ContDiffOn ℝ ∞ (frame ℓ) (Metric.ball (τ.legParam ℓ) ρa)
  strand_eq : ∀ ℓ, ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρa,
    frontTube (τ ℓ.coupon).chart (point ℓ s) = D.strand (D.graph.legEnd ℓ).1 s
  framing_eq : ∀ ℓ, ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρa,
    fderiv ℝ (frontTube (τ ℓ.coupon).chart) (point ℓ s) (frame ℓ s) =
      D.framing (D.graph.legEnd ℓ).1 s
  point_param : ∀ ℓ, point ℓ (τ.legParam ℓ) = (0, D.legX ℓ, level ℓ.top)
  eq_point : ∀ ℓ, ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρa, ∀ v ∈ τ.pushTube η ℓ.coupon,
    frontTube (τ ℓ.coupon).chart v = D.strand (D.graph.legEnd ℓ).1 s → v = point ℓ s
  near : ∀ ℓ, ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρa,
    |(point ℓ s).2.1 - D.legX ℓ| < gap
  mono : ∀ ℓ, ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρa,
    0 < -outward (D.graph.legEnd ℓ).2 * outward ℓ.top * deriv (fun t => (point ℓ t).2.2) s
  straight : ∀ ℓ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρ,
    straightPoint (D.legX ℓ) (u * straightWeight (τ.legParam ℓ) ρ s) (point ℓ s) ∈
        τ.pushTube η ℓ.coupon ∧
      |(straightPoint (D.legX ℓ) (u * straightWeight (τ.legParam ℓ) ρ s) (point ℓ s)).2.1 -
          D.legX ℓ| < gap ∧
      0 < (straightFrame (u * straightWeight (τ.legParam ℓ) ρ s) (frame ℓ s)).1 ∧
      LinearIndependent ℝ
        ![deriv (fun t => straightPoint (D.legX ℓ) (u * straightWeight (τ.legParam ℓ) ρ t)
            (point ℓ t)) s,
          straightFrame (u * straightWeight (τ.legParam ℓ) ρ s) (frame ℓ s)]
  strand_mem : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1,
    D.strand r s ∈ frontTube (τ c).chart '' τ.pushTube η c →
      ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ (D.graph.legEnd ℓ).1 = r ∧ |s - τ.legParam ℓ| < ρa

variable {τ}

/-- Two legs of one base of one coupon have different positions. -/
theorem legX_ne {ℓ ℓ' : D.graph.Leg} (hc : ℓ.coupon = ℓ'.coupon) (ht : ℓ.top = ℓ'.top)
    (hne : ℓ ≠ ℓ') : D.legX ℓ ≠ D.legX ℓ' := by
  obtain ⟨c, top, i⟩ := ℓ
  obtain ⟨c', top', j⟩ := ℓ'
  simp only at hc ht
  subst hc ht
  rcases lt_trichotomy i j with h | h | h
  · exact (D.legX_lt_legX h).ne
  · exact absurd (by rw [h]) hne
  · exact (D.legX_lt_legX h).ne'

/-- A gap between the legs of every base, and between the legs of bottom bases and the bands. -/
theorem exists_gap (τ : D.TailSystem) : ∃ gap > 0,
    (∀ ℓ ℓ' : D.graph.Leg, ℓ.coupon = ℓ'.coupon → ℓ.top = ℓ'.top → ℓ ≠ ℓ' →
      3 * gap < |D.legX ℓ - D.legX ℓ'|) ∧
    ∀ ℓ : D.graph.Leg, ℓ.top = false →
      D.legX ℓ + 2 * gap < (τ ℓ.coupon).column - (τ ℓ.coupon).halfWidth := by
  obtain ⟨δ, hδ, h⟩ := TailExists.exists_pos_forall_finite (ι := D.graph.Leg × D.graph.Leg)
    (P := fun p δ => (p.1.coupon = p.2.coupon → p.1.top = p.2.top → p.1 ≠ p.2 →
        3 * δ < |D.legX p.1 - D.legX p.2|) ∧
      (p.1.top = false → D.legX p.1 + 2 * δ < (τ p.1.coupon).column - (τ p.1.coupon).halfWidth))
    (fun p => by
      have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), (p.1.coupon = p.2.coupon → p.1.top = p.2.top → p.1 ≠ p.2 →
          3 * δ < |D.legX p.1 - D.legX p.2|) ∧
          (p.1.top = false →
            D.legX p.1 + 2 * δ < (τ p.1.coupon).column - (τ p.1.coupon).halfWidth) := by
        refine Filter.Eventually.and ?_ ?_
        · by_cases h : p.1.coupon = p.2.coupon ∧ p.1.top = p.2.top ∧ p.1 ≠ p.2
          · have := abs_pos.2 (sub_ne_zero.2 (legX_ne h.1 h.2.1 h.2.2))
            filter_upwards [eventually_lt_nhds (show (0 : ℝ) < |D.legX p.1 - D.legX p.2| / 3 by
              positivity)] with δ hδ _ _ _
            linarith
          · exact Eventually.of_forall fun δ a b c => absurd ⟨a, b, c⟩ h
        · by_cases h : p.1.top = false
          · have := (τ p.1.coupon).lt_column _ (h ▸ D.legX_mem_legPos p.1)
            filter_upwards [eventually_lt_nhds (show (0 : ℝ) <
              ((τ p.1.coupon).column - (τ p.1.coupon).halfWidth - D.legX p.1) / 2 by linarith)]
              with δ hδ _
            linarith
          · exact Eventually.of_forall fun δ a => absurd a h
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨ε / 2, half_pos hε, fun δ hδ hle => hball ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith)
  exact ⟨δ, hδ, fun ℓ ℓ' => (h (ℓ, ℓ') δ hδ le_rfl).1, fun ℓ => (h (ℓ, ℓ) δ hδ le_rfl).2⟩

/-- **Windows around the legs exist** for a clear system of descending tails with disjoint bands
that miss the squares below their bases. -/
theorem exists_legWindows (hτ : τ.IsClear) (hmono : ∀ c, (τ c).IsMonotone)
    (hband : ∀ c c', c ≠ c' →
      Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' (τ c').band))
    (hoff : ∀ c c', ∀ q ∈ (τ c).band, q.2 < 0 → (τ c).chart q ∉ D.plaque c' '' unitSquare)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ W : τ.LegWindows, W.η ≤ η₀ ∧ W.η ≤ W.gap := by
  obtain ⟨gap, hgap, hgap1, hgap2⟩ := exists_gap τ
  obtain ⟨η₁, hη₁, -⟩ := exists_isTubeRadius hτ hmono hband hoff one_pos
  -- the coordinates of the legs
  have hcoord : ∀ ℓ : D.graph.Leg, ∃ (g μ : ℝ → ℝ × ℝ × ℝ) (ρ a b : ℝ),
      IsCoordinates (frontTube (τ ℓ.coupon).chart) (D.strand (D.graph.legEnd ℓ).1)
        (D.framing (D.graph.legEnd ℓ).1) g μ (τ.legParam ℓ) ρ ∧ 0 < b ∧
      g (τ.legParam ℓ) = (0, D.legX ℓ, level ℓ.top) ∧
      deriv g (τ.legParam ℓ) =
        (0, a, -outward (D.graph.legEnd ℓ).2 * (b * outward ℓ.top)) ∧
      0 < (μ (τ.legParam ℓ)).1 := by
    intro ℓ
    have hq : (D.legX ℓ, level ℓ.top) ∈ unitSquare := D.legBase_mem_unitSquare ℓ
    refine exists_legCoordinates (contDiff_frontTube (τ ℓ.coupon).chart_contDiff) ?_
      (D.strand_contDiff _) (D.framing_contDiff _) (D.isLegAt_leg ℓ) ?_ fun w => ?_
    · exact hη₁.det_pos _ _ (mem_pushTube hη₁.pos (Or.inl hq))
    · rw [frontTube_zero, (τ ℓ.coupon).chart_eq_plaque hq]
    · rw [fderiv_frontTube_zero (τ ℓ.coupon).chart_contDiff,
        ((τ ℓ.coupon).chart_eventuallyEq hq).fderiv_eq]
      simp
  choose g μ ρ₁ a b hco hb hg0 hg1 hμ0 using hcoord
  have hc0 : ∀ ℓ : D.graph.Leg,
      -outward (D.graph.legEnd ℓ).2 * (b ℓ * outward ℓ.top) ≠ 0 := fun ℓ => by
    have := hb ℓ
    cases (D.graph.legEnd ℓ).2 <;> cases ℓ.top <;> simp [outward] <;> exact (hb ℓ).ne'
  have hwin := fun ℓ (ε : ℝ) (hε : 0 < ε) => exists_straightWindow (hco ℓ).pos
    (hco ℓ).contDiffOn_point (hco ℓ).contDiffOn_frame (hg0 ℓ) (hg1 ℓ) (hc0 ℓ) (hμ0 ℓ) hε
  -- the windows in which the ribbons may meet the tubes
  obtain ⟨ρb, hρb, hρb'⟩ := TailExists.exists_pos_forall_finite (ι := D.graph.Leg)
    (P := fun ℓ ρ' => ρ' < 1 / 3 ∧ ρ' < ρ₁ ℓ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρ',
        dist (straightPoint (D.legX ℓ) (u * straightWeight (τ.legParam ℓ) ρ' s) (g ℓ s))
          (0, D.legX ℓ, level ℓ.top) < min η₁ gap ∧
        0 < -outward (D.graph.legEnd ℓ).2 * (b ℓ * outward ℓ.top) *
          deriv (fun t => (g ℓ t).2.2) s)
    (fun ℓ => by
      obtain ⟨ρ₀, h0, h01, h⟩ := hwin ℓ (min η₁ gap) (lt_min hη₁.pos hgap)
      exact ⟨min ρ₀ (1 / 4), lt_min h0 (by norm_num), fun ρ' h1 h2 =>
        ⟨by linarith [h2.trans (min_le_right _ _)], (h2.trans (min_le_left _ _)).trans_lt h01,
          fun u hu s hs => ⟨(h ρ' h1 (h2.trans (min_le_left _ _)) u hu s hs).1,
            (h ρ' h1 (h2.trans (min_le_left _ _)) u hu s hs).2.1⟩⟩⟩)
  obtain ⟨ρa, hρa, hρa3, hρab⟩ : ∃ ρa : ℝ, 0 < ρa ∧ ρa < 1 / 3 ∧ ρa ≤ ρb :=
    ⟨min ρb (1 / 4), lt_min hρb (by norm_num), by linarith [min_le_right ρb (1 / 4 : ℝ)],
      min_le_left _ _⟩
  have hA := fun ℓ => hρb' ℓ ρa hρa hρab
  -- the radius of the tubes and the windows of straightening
  obtain ⟨η₂, hη₂, hmem₂⟩ := exists_isTubeRadius hτ hmono hband hoff hρa
  obtain ⟨η, hη, hη1, hη2, hη0, hηg⟩ :
      ∃ η, τ.IsTubeRadius η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₀ ∧ η ≤ gap :=
    ⟨min (min η₁ η₂) (min η₀ gap),
      hη₂.mono (lt_min (lt_min hη₁.pos hη₂.pos) (lt_min hη₀ hgap))
        ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmem := fun c r s hs (h : D.strand r s ∈ frontTube (τ c).chart '' τ.pushTube η c) =>
    hmem₂ c r s hs (image_mono (Metric.thickening_mono hη2 _) h)
  obtain ⟨ρ, hρ, hρ'⟩ := TailExists.exists_pos_forall_finite (ι := D.graph.Leg)
    (P := fun ℓ ρ' => ρ' ≤ ρa ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Metric.closedBall (τ.legParam ℓ) ρ',
        dist (straightPoint (D.legX ℓ) (u * straightWeight (τ.legParam ℓ) ρ' s) (g ℓ s))
          (0, D.legX ℓ, level ℓ.top) < min η gap ∧
        0 < (straightFrame (u * straightWeight (τ.legParam ℓ) ρ' s) (μ ℓ s)).1 ∧
        LinearIndependent ℝ
          ![deriv (fun t => straightPoint (D.legX ℓ) (u * straightWeight (τ.legParam ℓ) ρ' t)
              (g ℓ t)) s,
            straightFrame (u * straightWeight (τ.legParam ℓ) ρ' s) (μ ℓ s)])
    (fun ℓ => by
      obtain ⟨ρ₀, h0, -, h⟩ := hwin ℓ (min η gap) (lt_min hη.pos hgap)
      exact ⟨min ρ₀ ρa, lt_min h0 hρa, fun ρ' h1 h2 => ⟨h2.trans (min_le_right _ _),
        fun u hu s hs => by
          obtain ⟨p1, -, p3, p4⟩ := h ρ' h1 (h2.trans (min_le_left _ _)) u hu s hs
          exact ⟨p1, p3, p4⟩⟩⟩)
  have hcb : ∀ ℓ, Metric.closedBall (τ.legParam ℓ) ρa ⊆ Metric.ball (τ.legParam ℓ) (ρ₁ ℓ) :=
    fun ℓ => Metric.closedBall_subset_ball (hA ℓ).2.1
  have hy : ∀ {p q : ℝ × ℝ × ℝ} {ε : ℝ}, dist p q < ε → |p.2.1 - q.2.1| < ε := by
    intro p q ε h
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h
    rw [← Real.dist_eq]
    exact h.2.1
  refine ⟨{
    η := η, ρa := ρa, ρ := min ρ ρa, gap := gap, point := g, frame := μ
    radius := hη
    gap_pos := hgap
    gap_lt_sub := hgap1
    gap_lt_column := hgap2
    ρ_pos := lt_min hρ hρa
    ρ_le := min_le_right _ _
    ρa_lt := ?_
    point_contDiff := fun ℓ => (hco ℓ).contDiffOn_point.mono (hcb ℓ)
    frame_contDiff := fun ℓ =>
      (hco ℓ).contDiffOn_frame.mono (Metric.ball_subset_closedBall.trans (hcb ℓ))
    strand_eq := fun ℓ s hs => (hco ℓ).point_eq s (hcb ℓ hs)
    framing_eq := fun ℓ s hs => (hco ℓ).frame_eq s (hcb ℓ hs)
    point_param := hg0
    eq_point := fun ℓ s hs v hv he => ?_
    near := fun ℓ s hs => ?_
    mono := fun ℓ s hs => ?_
    straight := fun ℓ u hu s hs => ?_
    strand_mem := fun c r s hs hm => ?_ }, hη0, hηg⟩
  · exact hρa3
  · have hg : g ℓ s ∈ τ.pushTube η₁ ℓ.coupon := by
      have := ((hA ℓ).2.2 0 (left_mem_Icc.2 zero_le_one) s hs).1
      refine Metric.mem_thickening_iff.2 ⟨(0, D.legX ℓ, level ℓ.top),
        ⟨rfl, Or.inl (D.legBase_mem_unitSquare ℓ)⟩, ?_⟩
      simpa [straightPoint] using this.trans_le (min_le_left _ _)
    exact hη₁.injOn ℓ.coupon (Metric.thickening_mono hη1 _ hv) hg
      (he.trans ((hco ℓ).point_eq s (hcb ℓ hs)).symm)
  · have := (hy ((hA ℓ).2.2 0 (left_mem_Icc.2 zero_le_one) s hs).1).trans_le (min_le_right _ _)
    simpa [straightPoint] using this
  · have h := ((hA ℓ).2.2 0 (left_mem_Icc.2 zero_le_one) s hs).2
    rw [show -outward (D.graph.legEnd ℓ).2 * (b ℓ * outward ℓ.top) =
      b ℓ * (-outward (D.graph.legEnd ℓ).2 * outward ℓ.top) by ring, mul_assoc] at h
    exact pos_of_mul_pos_right h (hb ℓ).le
  · obtain ⟨p1, p2, p3⟩ := (hρ' ℓ (min ρ ρa) (lt_min hρ hρa) (min_le_left _ _)).2 u hu s hs
    refine ⟨?_, (hy p1).trans_le (min_le_right _ _), p2, p3⟩
    exact Metric.mem_thickening_iff.2 ⟨(0, D.legX ℓ, level ℓ.top),
      ⟨rfl, Or.inl (D.legBase_mem_unitSquare ℓ)⟩, p1.trans_le (min_le_left _ _)⟩
  · obtain ⟨e, top, hl, hlt⟩ := hmem c r s hs hm
    obtain ⟨i, hi⟩ := D.graph.exists_legEnd_eq hl
    exact ⟨⟨c, top, i⟩, rfl, by rw [hi], by rw [legParam, hi]; exact hlt⟩

end TailSystem

end Diagram

end RibbonGraphB

end
