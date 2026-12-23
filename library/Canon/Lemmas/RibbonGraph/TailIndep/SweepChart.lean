/-
The charts of space along the cores of a sweep.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepSystem
import Canon.Lemmas.RibbonGraph.TailIndep.EventOfChart

/-!
# The charts of a sweep

The systems of tails of a sweep of a ruled tail come with charts of space that keep the heights
and are affine at every height (`RibbonGraphB.affineChart`): the core of the chart of the time
`s` is the core `A (s, ·)` of the sweep, its rows are the shortened rows of the sweep, and its
normals are the rows of the tail turned by a quarter, sheared along the rows by a factor `lam`
above the height `b` of the sweep (`RibbonGraphB.Diagram.TailSystem.Sweep.normal`). The shear
lets the normals be chosen transversally to a given curve.

The rows and the normals are independent where the tail is ruled
(`RibbonGraphB.Diagram.TailSystem.Sweep.det₂_rows_normal_ne_zero`), near the foot the charts
are the rotation of the box of tangles to the cube
(`RibbonGraphB.Diagram.TailSystem.Sweep.chart_low`), and for short rows the charts carry thin
tubes around the cores into the open cube
(`RibbonGraphB.Diagram.TailSystem.Sweep.exists_forall_affineChart_mem_openCube`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- The normals of the charts of a sweep, as a function of the time and the height: the rows of
the tail turned by a quarter, plus the rows multiplied by `lam` above the height `b` of the
sweep and by `0` below its height `a`. -/
def normal (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(S.w p.2).2, (S.w p.2).1) + (lam * smoothStep S.a S.b p.2) • S.w p.2

/-- The normals of the charts of a sweep are a smooth function of the time and the height. -/
theorem contDiff_normal (lam : ℝ) : ContDiff ℝ ∞ (S.normal lam) := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.w p.2 := S.isRuled.contDiff_row.comp contDiff_snd
  exact (hw.snd.neg.prodMk hw.fst).add
    ((contDiff_const.mul ((contDiff_smoothStep _ _).comp contDiff_snd)).smul hw)

/-- From the height `b` of the sweep the shear of the normals is `lam`. -/
theorem normal_of_ge (lam : ℝ) {p : ℝ × ℝ} (hp : S.b ≤ p.2) :
    S.normal lam p = (-(S.w p.2).2, (S.w p.2).1) + lam • S.w p.2 := by
  rw [normal, smoothStep_of_ge S.a_lt hp, mul_one]

/-- The determinant of a row and of a normal of the charts of a sweep. -/
theorem det₂_rows_normal (μ₀ lam : ℝ) (p : ℝ × ℝ) :
    det₂ (S.rows μ₀ p) (S.normal lam p) =
      squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ p.2 * ((S.w p.2).1 ^ 2 + (S.w p.2).2 ^ 2) := by
  simp only [det₂, rows, normal, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  ring

/-- The rows and the normals of the charts of a sweep are independent where the tail is
ruled. -/
theorem det₂_rows_normal_ne_zero {μ₀ : ℝ} (h0 : 0 < μ₀) (h1 : μ₀ ≤ 1) (lam : ℝ) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc 0 S.z₁) : det₂ (S.rows μ₀ p) (S.normal lam p) ≠ 0 := by
  rw [S.det₂_rows_normal]
  have hw : S.w p.2 ≠ 0 := S.isRuled.row_ne_zero hp.1 (hp.2.trans_lt S.z₁_lt)
  have hpos : 0 < (S.w p.2).1 ^ 2 + (S.w p.2).2 ^ 2 := by
    by_contra hn
    have h3 : (S.w p.2).1 = 0 := by nlinarith [sq_nonneg (S.w p.2).1, sq_nonneg (S.w p.2).2]
    have h4 : (S.w p.2).2 = 0 := by nlinarith [sq_nonneg (S.w p.2).1, sq_nonneg (S.w p.2).2]
    exact hw (Prod.ext h3 h4)
  exact (mul_pos (squeezeProfile_pos h0 h1 _) hpos).ne'

/-- Near the foot of the tail the charts of a sweep are the rotation of the box of tangles to
the cube: the core is the point over the foot of the middle column, the rows are the direction
of the centre line and the normals point against the first coordinate direction. -/
theorem chart_low (μ₀ lam : ℝ) {p : ℝ × ℝ} (hp : p.2 ≤ S.a) (hm : p.2 < (τ c).margin) :
    S.A p = (1 / 2, (τ c).shift + (τ c).column) ∧ S.rows μ₀ p = (0, 1) ∧
      S.normal lam p = (-1, 0) := by
  have hz : p.2 ≤ S.t₁ + (τ c).depth := by
    linarith [S.a_lt, S.b_lt, S.z₀_lt, S.z₁_lt]
  obtain ⟨hK, hw⟩ := S.isRuled.foot hm hz
  refine ⟨?_, ?_, ?_⟩
  · rw [S.eq_of_notMem p fun h => absurd h.1 (not_lt.2 (hp.trans S.a_lt.le)), hK]
  · rw [S.rows_of_le μ₀ hp, hw]
  · rw [normal, smoothStep_of_le S.a_lt hp, mul_zero, zero_smul, add_zero, hw]

/-- The height `z₀` of a sweep lies in the cube. -/
theorem z₀_lt_one : S.z₀ < 1 := by
  have h1 := S.z₀_lt
  have h2 := S.z₁_lt
  have h3 := S.isRuled.lt_zero
  have hq : (((τ c).column, S.z₀ - (τ c).depth) : ℝ × ℝ) ∈
      Icc ((τ c).column - (τ c).halfWidth) ((τ c).column + (τ c).halfWidth) ×ˢ
        Icc (-(τ c).depth) 0 :=
    ⟨⟨by simp only; linarith [(τ c).halfWidth_pos], by simp only; linarith [(τ c).halfWidth_pos]⟩,
      ⟨by simp only; linarith [S.a_pos, S.a_lt, S.b_lt], by simp only; linarith⟩⟩
  have hc := (τ c).chart_mem_openCube _ hq (by simp only; linarith [S.a_pos, S.a_lt, S.b_lt])
  rw [S.isRuled.chart_eq _ (by simp only; linarith)] at hc
  simp only [ruledChart, sub_add_cancel] at hc
  exact hc.2.2

/-- The norm of a normal of the charts of a sweep is at most twice that of the row. -/
theorem norm_normal_le {lam : ℝ} (hlam : |lam| ≤ 1) (p : ℝ × ℝ) :
    ‖S.normal lam p‖ ≤ 2 * ‖S.w p.2‖ := by
  have h1 : ‖((-(S.w p.2).2, (S.w p.2).1) : ℝ × ℝ)‖ = ‖S.w p.2‖ := by
    rw [Prod.norm_def, Prod.norm_def, norm_neg, max_comm]
  have h2 : ‖(lam * smoothStep S.a S.b p.2) • S.w p.2‖ ≤ ‖S.w p.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothStep_nonneg _ _ _)]
    have := mul_le_mul hlam (smoothStep_le_one S.a S.b p.2) (smoothStep_nonneg _ _ _) zero_le_one
    exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans (by rw [one_mul, one_mul])
  calc ‖S.normal lam p‖ ≤ ‖((-(S.w p.2).2, (S.w p.2).1) : ℝ × ℝ)‖ +
        ‖(lam * smoothStep S.a S.b p.2) • S.w p.2‖ := norm_add_le _ _
    _ ≤ 2 * ‖S.w p.2‖ := by rw [h1]; linarith

/-- **Thin tubes around the cores of a sweep lie in the open cube.** If the height `b` of the
sweep is below the margin of the tail and the tube of half width `r` around the foot of the
middle column lies over the open square, then for all short rows and all small half depths the
charts of the sweep carry the tube into the open cube. -/
theorem exists_forall_affineChart_mem_openCube (hb : S.b ≤ (τ c).margin) {r : ℝ}
    (hr0 : 0 < (τ c).shift + (τ c).column - r) (hr1 : (τ c).shift + (τ c).column + r < 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    ∃ ε > 0, ∀ μ₀ ϱ : ℝ, 0 < μ₀ → μ₀ ≤ ε → ϱ ≤ ε → ∀ s : ℝ,
      ∀ p ∈ eventTube ((τ c).shift + (τ c).column) r ϱ S.z₀,
        affineChart S.A (S.rows μ₀) (S.normal lam) ((τ c).shift + (τ c).column) (s, p) ∈
          openCube := by
  set x₀ := (τ c).shift + (τ c).column with hx₀
  -- the cores over the heights at which they move
  set Q : Set (ℝ × ℝ) := S.A '' (Icc (0 : ℝ) 1 ×ˢ Icc S.b S.z₀) with hQ
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image S.contDiff.continuous
  have hQsub : Q ⊆ openSquare := by
    rintro _ ⟨p, hp, rfl⟩
    have := S.mem_openSquare p hp.2 0 (by
      rw [abs_zero]
      exact mul_nonneg (τ c).halfWidth_pos.le S.bound_pos.le)
    rwa [zero_smul, add_zero] at this
  have hopen : IsOpen (openSquare : Set (ℝ × ℝ)) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨d, hd, hdsub⟩ := hQc.exists_thickening_subset_open hopen hQsub
  have hAQ : ∀ s z, z ∈ Icc S.b S.z₀ → S.A (s, z) ∈ Q := by
    intro s z hz
    rcases le_total s 0 with h0 | h0
    · exact ⟨(0, z), ⟨⟨le_rfl, zero_le_one⟩, hz⟩, by
        rw [S.eq_of_nonpos (0, z) le_rfl, S.eq_of_nonpos (s, z) h0]⟩
    · rcases le_total s 1 with h1 | h1
      · exact ⟨(s, z), ⟨⟨h0, h1⟩, hz⟩, rfl⟩
      · exact ⟨(1, z), ⟨⟨zero_le_one, le_rfl⟩, hz⟩, by
          rw [S.eq_of_one_le (1, z) le_rfl, S.eq_of_one_le (s, z) h1]⟩
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := S.b) (b := S.z₀)).exists_bound_of_continuousOn
    S.isRuled.contDiff_row.continuous.continuousOn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW S.b ⟨le_rfl, S.b_lt.le⟩)
  set R := |r| + 2 with hRdef
  have hR : 0 < R := by positivity
  refine ⟨min (d / (2 * (R * (W + 1)))) (min (1 / 4) (min (x₀ - r) (1 - x₀ - r) / 2)),
    lt_min (by positivity) (lt_min (by norm_num) (half_pos (lt_min hr0 (by linarith)))), ?_⟩
  intro μ₀ ϱ hμ0 hμ hϱ s p hp
  have hμ1 : μ₀ ≤ d / (2 * (R * (W + 1))) := hμ.trans (min_le_left _ _)
  have hϱ1 : ϱ ≤ d / (2 * (R * (W + 1))) := hϱ.trans (min_le_left _ _)
  have hμ2 : μ₀ ≤ 1 / 4 := hμ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hϱ2 : ϱ ≤ 1 / 4 := hϱ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hϱ3 : ϱ ≤ min (x₀ - r) (1 - x₀ - r) / 2 :=
    hϱ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hpx, hpy, hpz0, hpz1⟩ := hp
  have hϱ0 : 0 ≤ ϱ := (abs_nonneg _).trans hpy
  refine ⟨?_, hpz0, hpz1.trans_lt S.z₀_lt_one⟩
  simp only [affineChart, atHeight_fst, atHeight_snd_fst, Prod.mk.eta]
  rcases lt_or_ge p.2.2 S.b with hlow | hhigh
  · -- below the height `b` the chart is explicit
    have hz : p.2.2 ≤ S.t₁ + (τ c).depth := by linarith [S.b_lt, S.z₀_lt, S.z₁_lt]
    obtain ⟨hK, hw⟩ := S.isRuled.foot (hlow.trans_le hb) hz
    have hA : S.A (s, p.2.2) = (1 / 2, x₀) := by
      rw [S.eq_of_notMem (s, p.2.2) fun h => absurd h.1 (not_lt.2 hlow.le), hK]
    have hsq0 := squeezeProfile_pos (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁) hμ0
      (hμ2.trans (by norm_num)) p.2.2
    have hsq1 := squeezeProfile_le_one (a := S.a) (b := S.b) (c := S.z₀) (d := S.z₁)
      (hμ2.trans (by norm_num)) p.2.2
    have hst0 := smoothStep_nonneg S.a S.b p.2.2
    have hst1 := smoothStep_le_one S.a S.b p.2.2
    rw [hA, rows, normal]
    simp only [hw]
    have hx := abs_le.1 hpx
    have hy := abs_le.1 hpy
    have hl := abs_le.1 hlam
    have hmin1 : min (x₀ - r) (1 - x₀ - r) ≤ x₀ - r := min_le_left _ _
    have hmin2 : min (x₀ - r) (1 - x₀ - r) ≤ 1 - x₀ - r := min_le_right _ _
    have hr' : 0 ≤ r := (abs_nonneg _).trans hpx
    have hprod : |(p.1 - x₀) * squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ p.2.2| ≤ r := by
      rw [abs_mul, abs_of_pos hsq0]
      exact (mul_le_mul hpx hsq1 hsq0.le hr').trans (by rw [mul_one])
    have hprod2 : |p.2.1 * (lam * smoothStep S.a S.b p.2.2)| ≤ ϱ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hst0]
      have : |lam| * smoothStep S.a S.b p.2.2 ≤ 1 := by
        have := mul_le_mul hlam hst1 hst0 zero_le_one
        linarith
      exact (mul_le_mul hpy this (mul_nonneg (abs_nonneg _) hst0) hϱ0).trans (by rw [mul_one])
    have h5 := abs_le.1 hprod
    have h6 := abs_le.1 hprod2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, mul_neg, mul_one, add_zero]
      linarith
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, mul_neg, mul_one, add_zero]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, zero_add]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, zero_add]
      linarith
  · -- at the heights at which the cores move the tube is thin
    have hz : p.2.2 ∈ Icc S.b S.z₀ := ⟨hhigh, hpz1⟩
    refine hdsub (Metric.mem_thickening_iff.2 ⟨S.A (s, p.2.2), hAQ s _ hz, ?_⟩)
    rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    have hw := hW p.2.2 hz
    have hn := S.norm_normal_le hlam (s, p.2.2)
    have hrow : S.rows μ₀ (s, p.2.2) = μ₀ • S.w p.2.2 := S.rows_of_mem μ₀ hz
    have h1 : ‖(p.1 - x₀) • S.rows μ₀ (s, p.2.2)‖ ≤ |r| * μ₀ * W := by
      rw [hrow, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ0,
        ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hpx.trans (le_abs_self r)) hμ0.le) hw
        (norm_nonneg _) (by positivity)
    have h2 : ‖p.2.1 • S.normal lam (s, p.2.2)‖ ≤ ϱ * (2 * W) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hpy (hn.trans (by simpa using hw)) (norm_nonneg _) hϱ0
    have hden : 0 < 2 * (R * (W + 1)) := by positivity
    have hμ1' : μ₀ * (2 * (R * (W + 1))) ≤ d := (le_div_iff₀ hden).1 hμ1
    have hϱ1' : ϱ * (2 * (R * (W + 1))) ≤ d := (le_div_iff₀ hden).1 hϱ1
    have h3 : |r| * μ₀ * W + ϱ * (2 * W) < d := by
      have e1 : |r| * μ₀ * W ≤ μ₀ * (R * (W + 1)) := by
        have : |r| * W ≤ R * (W + 1) := by
          rw [hRdef]
          nlinarith [abs_nonneg r]
        calc |r| * μ₀ * W = μ₀ * (|r| * W) := by ring
          _ ≤ μ₀ * (R * (W + 1)) := mul_le_mul_of_nonneg_left this hμ0.le
      have e2 : ϱ * (2 * W) ≤ ϱ * (R * (W + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hϱ0
        rw [hRdef]
        nlinarith [abs_nonneg r]
      have e3 : 0 < R * (W + 1) := by positivity
      nlinarith
    exact (norm_add_le _ _).trans_lt ((add_le_add h1 h2).trans_lt h3)

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
