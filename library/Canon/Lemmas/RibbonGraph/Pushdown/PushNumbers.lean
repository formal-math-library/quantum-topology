/-
The numbers of the push of all coupons of a diagram down their tails.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.PushLine
import Canon.Lemmas.RibbonGraph.Pushdown.Tubes

/-!
# The numbers of the push of all coupons

All coupons are pushed down their tails to one height and to squares of one size. This file
fixes the sizes of these pushes and shows that their supports lie in thin tubes along the tails.

## Main definitions

* `RibbonGraphB.Diagram.TailSystem.PushNumbers`: the common numbers.
* `RibbonGraphB.Diagram.TailSystem.PushNumbers.sizes`: the sizes of the push of one coupon.

## Main results

* `RibbonGraphB.Diagram.TailSystem.exists_pushNumbers`: they exist for every thin tube.
* `RibbonGraphB.Diagram.TailSystem.PushNumbers.pushSupport_subset`: the supports lie in the
  tubes.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- The common numbers of the pushes along tails of one margin: the radius `η` of the tubes and
the two ratios. -/
structure PushNumbers (τ : D.TailSystem) where
  /-- The common margin of the tails. -/
  margin : ℝ
  /-- The radius of the tubes. -/
  η : ℝ
  /-- The ratio of the squeeze of a square. -/
  ratio : ℝ
  /-- The ratio of the squeeze of a band. -/
  ratio' : ℝ
  margin_pos : 0 < margin
  margin_le : margin ≤ 1 / 4
  margin_eq : ∀ c, (τ c).margin = margin
  η_pos : 0 < η
  η_lt : η < margin / 16
  ratio_pos : 0 < ratio
  ratio_lt : 48 * ratio < η
  ratio_lt_width : ∀ c, ratio < (τ c).halfWidth / 2
  ratio'_pos : 0 < ratio'
  ratio'_le : ratio' ≤ 1 / 2
  ratio'_depth : ∀ c, (τ c).depth * ratio' ≤ margin / 16

variable {τ : D.TailSystem}

/-- **Numbers for thin tubes exist.** -/
theorem exists_pushNumbers {m η : ℝ} (hm : 0 < m) (hm' : m ≤ 1 / 4)
    (hmargin : ∀ c, (τ c).margin = m) (hη : 0 < η) (hηm : η < m / 16) :
    ∃ N : τ.PushNumbers, N.margin = m ∧ N.η = η := by
  obtain ⟨w, hw, hwle⟩ := TailExists.exists_pos_forall_finite (ι := Fin D.graph.coupons)
    (P := fun c w => w ≤ (τ c).halfWidth / 2 ∧ (τ c).depth * w ≤ m / 16) fun c => by
      have hd : 0 < (τ c).depth := (τ c).margin_pos.trans (τ c).margin_lt
      refine ⟨min ((τ c).halfWidth / 2) (m / 16 / (τ c).depth),
        lt_min (half_pos (τ c).halfWidth_pos) (div_pos (by linarith) hd), fun w _ h =>
        ⟨h.trans (min_le_left _ _), ?_⟩⟩
      have := mul_le_mul_of_nonneg_left (h.trans (min_le_right _ _)) hd.le
      rwa [mul_div_cancel₀ _ hd.ne'] at this
  have h := fun c => hwle c w hw le_rfl
  refine ⟨{
    margin := m, η := η, ratio := min (η / 50) (w / 2), ratio' := min w (1 / 2)
    margin_pos := hm
    margin_le := hm'
    margin_eq := hmargin
    η_pos := hη
    η_lt := hηm
    ratio_pos := lt_min (by linarith) (by linarith)
    ratio_lt := by linarith [min_le_left (η / 50) (w / 2)]
    ratio_lt_width := fun c => by linarith [min_le_right (η / 50) (w / 2), (h c).1]
    ratio'_pos := lt_min hw (by norm_num)
    ratio'_le := min_le_right _ _
    ratio'_depth := fun c => ?_ }, rfl, rfl⟩
  have hd : 0 < (τ c).depth := (τ c).margin_pos.trans (τ c).margin_lt
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le).trans (h c).2

namespace PushNumbers

variable (N : τ.PushNumbers)

/-- The height of the pushed bottom bases. -/
def bot : ℝ :=
  3 * N.margin / 4

/-- The height of the pushed squares. -/
def scale : ℝ :=
  N.ratio' * N.ratio

/-- The margin is less than the depth of a tail. -/
theorem margin_lt_depth (c : Fin D.graph.coupons) : N.margin < (τ c).depth :=
  N.margin_eq c ▸ (τ c).margin_lt

/-- The bounds on the centre of the squeeze of a band. -/
theorem low_bounds (c : Fin D.graph.coupons) :
    (N.bot - (τ c).depth) / (1 - N.ratio') < -(N.η / 4) ∧
      N.margin / 2 - (τ c).depth + N.η / 4 ≤ (N.bot - (τ c).depth) / (1 - N.ratio') := by
  have h1 := N.ratio'_pos
  have h2 := N.ratio'_le
  have h3 := N.ratio'_depth c
  have h4 := N.margin_lt_depth c
  have h5 := N.η_lt
  have h6 := N.margin_pos
  have h7 := N.η_pos
  have hpos : (0 : ℝ) < 1 - N.ratio' := by linarith
  have h8 : (0 : ℝ) < N.margin / 2 - (τ c).depth + N.η / 4 + (τ c).depth :=
    by linarith
  have h9 := mul_nonneg h1.le h8.le
  have h10 := mul_pos h1 h7
  constructor
  · rw [div_lt_iff₀ hpos, bot]
    linarith
  · rw [le_div_iff₀ hpos, bot]
    linarith

/-- The sizes of the push of the coupon `c`: the middle of the band, the half of its half width,
and the centre that brings the bottom base to the common height. -/
def sizes (c : Fin D.graph.coupons) : PushSizes where
  column := (τ c).column
  width := (τ c).halfWidth / 2
  low := (N.bot - (τ c).depth) / (1 - N.ratio')
  edge := N.η / 4
  radius := min (N.η / 4) ((τ c).halfWidth / 2)
  ratio := N.ratio
  ratio' := N.ratio'
  edge_pos := by linarith [N.η_pos]
  radius_pos := lt_min (by linarith [N.η_pos]) (half_pos (τ c).halfWidth_pos)
  radius_le := min_le_right _ _
  ratio_pos := N.ratio_pos
  ratio_lt := N.ratio_lt_width c
  ratio'_pos := N.ratio'_pos
  ratio'_lt := by linarith [N.ratio'_le]
  two_width_le := by linarith [(τ c).column_pos]
  column_le := by linarith [(τ c).column_lt]
  low_lt := (N.low_bounds c).1

/-- All pushed squares have one height. -/
@[simp]
theorem sizes_scale (c : Fin D.graph.coupons) : (N.sizes c).scale = N.scale :=
  rfl

/-- All pushed bottom bases have one height in space. -/
theorem sizes_botHeight (c : Fin D.graph.coupons) :
    (N.sizes c).botHeight = N.bot - (τ c).depth := by
  have hpos : (1 : ℝ) - N.ratio' ≠ 0 := by linarith [N.ratio'_le]
  show (N.bot - (τ c).depth) / (1 - N.ratio') +
    N.ratio' * (0 - (N.bot - (τ c).depth) / (1 - N.ratio')) = _
  field_simp
  ring

/-- The height of the pushed squares is small against the margin. -/
theorem scale_lt : 0 < N.scale ∧ 24 * N.scale < N.margin / 16 := by
  refine ⟨mul_pos N.ratio'_pos N.ratio_pos, ?_⟩
  have := mul_le_mul_of_nonneg_right N.ratio'_le N.ratio_pos.le
  rw [scale]
  linarith [N.ratio_lt, N.η_lt, N.η_pos]

/-- The pushes leave room for their windows. -/
theorem hasRoom (c : Fin D.graph.coupons) : (N.sizes c).HasRoom where
  ratio_lt := by
    show 12 * N.ratio < N.η / 4
    linarith [N.ratio_lt]
  bot_lt := by
    rw [N.sizes_botHeight, sizes_scale]
    show _ < -(N.η / 4)
    linarith [N.scale_lt.2, N.margin_lt_depth c, N.η_lt, N.η_pos, N.margin_pos,
      show N.bot = 3 * N.margin / 4 from rfl]

/-- The distance of a number of an interval, widened by `d`, to the interval is at most `d`. -/
theorem exists_near {a b d y : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) (hy : y ∈ Icc (a - d) (b + d)) :
    ∃ y' ∈ Icc a b, |y - y'| ≤ d := by
  refine ⟨max a (min y b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
  rw [abs_le]
  rcases le_total y b with h | h
  · rw [min_eq_left h]
    rcases le_total a y with h' | h'
    · rw [max_eq_right h']
      constructor <;> linarith
    · rw [max_eq_left h']
      constructor <;> linarith [hy.1]
  · rw [min_eq_right h, max_eq_right hab]
    constructor <;> linarith [hy.2]

/-- **The pushes stay in the tubes.** -/
theorem pushSupport_subset (c : Fin D.graph.coupons) {ε : ℝ} (hε : 0 < ε)
    (hεe : ε ≤ N.η / 8) : (N.sizes c).pushSupport ε ⊆ τ.pushTube N.η c := by
  have hη := N.η_pos
  have hw := (τ c).halfWidth_pos
  have hr : (N.sizes c).radius ≤ N.η / 4 ∧ (N.sizes c).radius ≤ (τ c).halfWidth / 2 :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  have hr0 := (N.sizes c).radius_pos
  have hlow := (N.low_bounds c).2
  have hnear : ∀ x : ℝ, |x| < N.η → ∀ q ∈ (τ c).pushRegion, ∀ y z : ℝ, |y - q.1| < N.η →
      |z - q.2| < N.η → (x, y, z) ∈ τ.pushTube N.η c := fun x hx q hq y z hy hz =>
    Metric.mem_thickening_iff.2 ⟨(0, q), ⟨rfl, hq⟩, by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt hx (max_lt hy hz)⟩
  rintro ⟨x, y, z⟩ (⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩)
  · obtain ⟨y', hy', hyd⟩ := exists_near (a := 0) (b := 1) (d := 2 * ε) zero_le_one
      (by linarith) (by simpa [add_comm] using hy)
    obtain ⟨z', hz', hzd⟩ := exists_near (a := 0) (b := 1) (d := N.η / 4 / 2 + ε) zero_le_one
      (by linarith) (y := z) (by
        obtain ⟨h1, h2⟩ : -(N.η / 4 / 2) - ε ≤ z ∧ z ≤ 1 + N.η / 4 / 2 + ε := hz
        constructor <;> linarith)
    exact hnear x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (y', z')
      (Or.inl ⟨hy', hz'⟩) y z (by show |y - y'| < _; linarith) (by show |z - z'| < _; linarith)
  · obtain ⟨h1, h2⟩ : (τ c).column - (τ c).halfWidth / 2 - (N.sizes c).radius ≤ y ∧
        y ≤ (τ c).column + (τ c).halfWidth / 2 + (N.sizes c).radius := hy
    obtain ⟨h3, h4⟩ : (N.bot - (τ c).depth) / (1 - N.ratio') - (N.sizes c).radius ≤ z ∧
        z ≤ 1 + N.η / 4 + (N.sizes c).radius := hz
    have hxa : |x| < N.η := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hya : |y - y| < N.η := by rw [sub_self, abs_zero]; exact hη
    rcases le_total z 0 with h | h
    · refine hnear x hxa (y, z) (Or.inr ⟨⟨by linarith, by linarith⟩, ?_, h⟩) y z hya ?_
      · rw [N.margin_eq]
        linarith
      · simpa using hη
    · refine hnear x hxa (y, min z 1) (Or.inl ⟨⟨?_, ?_⟩, le_min h zero_le_one,
        min_le_right _ _⟩) y z hya ?_
      · linarith [(τ c).column_pos]
      · linarith [(τ c).column_lt]
      · show |z - min z 1| < N.η
        rcases le_total z 1 with h' | h'
        · rw [min_eq_left h', sub_self, abs_zero]
          exact hη
        · rw [min_eq_right h', abs_of_nonneg (by linarith)]
          linarith

end PushNumbers

end TailSystem

end Diagram

end RibbonGraphB

end
