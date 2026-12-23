/-
The images of the vertical lines of the legs under the push, in a window of heights.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.Profiles
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap

/-!
# The push on the vertical lines of legs

In tube coordinates the legs of a coupon are pieces of vertical lines of the plane `x = 0`. The
push at time `1` makes the part next to the square a short vertical segment, shrunk with the
square. A line on the left of the band is led from its old place through one jog to the band, so
its image crosses every height of a window around the pushed square a second time, once. The
images of such lines follow each other there in the opposite order.

## Main definitions

* `RibbonGraphB.Pushdown.PushSizes.squareHeight`: the height after the first squeeze.
* `RibbonGraphB.Pushdown.PushSizes.botHeight`, `scale`: the height of the pushed bottom base and
  the height of the pushed square.
* `RibbonGraphB.Pushdown.PushSizes.IsDescent`: the second crossing of a line with the window.

## Main results

* `RibbonGraphB.Pushdown.PushSizes.pushMap_straight`, `pushMap_height_ge`, `pushMap_jog`: the
  image of a vertical line.
* `RibbonGraphB.Pushdown.PushSizes.exists_descent`: the descents exist.
* `RibbonGraphB.Pushdown.PushSizes.IsDescent.lt`: their order.
* `RibbonGraphB.Pushdown.PushSizes.line_below_cases`, `line_above`: the image of a line in the
  window, with its velocity; `exists_straight_below`, `exists_straight_above`,
  `exists_descending`: every height of the window is taken.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.Pushdown.PushSizes

variable (P : PushSizes) {ε y z : ℝ}

/-- The height after the first squeeze. -/
def squareHeight (ε : ℝ) : ℝ → ℝ :=
  squeezeLine ε (-(P.edge / 2)) (1 + P.edge / 2) 0 (1 - P.ratio)

/-- The height to which the bottom base of the square is pushed. -/
def botHeight : ℝ :=
  P.low + P.ratio' * (0 - P.low)

/-- The height of the pushed square. -/
def scale : ℝ :=
  P.ratio' * P.ratio

/-- The height of the pushed square is positive. -/
theorem scale_pos : 0 < P.scale :=
  mul_pos P.ratio'_pos P.ratio_pos

/-- The height after the first squeeze is smooth. -/
theorem contDiff_squareHeight : ContDiff ℝ ∞ (P.squareHeight ε) :=
  (contDiff_squeezeLine _ _ _ _).comp (contDiff_const.prodMk contDiff_id)

variable (hε : 0 < ε)
include hε

/-- The height after the first squeeze grows. -/
theorem deriv_squareHeight_pos (z : ℝ) : 0 < deriv (P.squareHeight ε) z :=
  deriv_squeezeLine_pos hε (by linarith [P.edge_pos]) (by linarith [P.edge_pos])
    (by linarith [P.ratio_lt_one]) (by linarith [P.ratio_pos])

/-- The height after the first squeeze is strictly increasing. -/
theorem strictMono_squareHeight : StrictMono (P.squareHeight ε) :=
  strictMono_of_deriv_pos (P.deriv_squareHeight_pos hε)

/-- At the heights of the square the first squeeze multiplies. -/
theorem squareHeight_eq (hz : z ∈ Icc (-(P.edge / 2)) (1 + P.edge / 2)) :
    P.squareHeight ε z = P.ratio * z := by
  rw [squareHeight, squeezeLine_eq hε hz.1 hz.2]
  ring

/-- Away from the square the first squeeze keeps the heights. -/
theorem squareHeight_eq_self (hz : z ≤ -(P.edge / 2) - ε ∨ 1 + P.edge / 2 + ε ≤ z) :
    P.squareHeight ε z = z :=
  squeezeLine_eq_self hε hz

/-- The first squeeze of a vertical line over the unit interval. -/
theorem squeezeSquare_line (hy : y ∈ Icc (0 : ℝ) 1) :
    P.squeezeSquare ε (1 - P.ratio) (0, y, z) = (0, P.column + (1 - (1 - P.ratio) *
      plateau ε (-(P.edge / 2)) (1 + P.edge / 2) (P.squareHeight ε z)) * (y - P.column),
      P.squareHeight ε z) := by
  have hx : (0 : ℝ) ∈ Icc (-ε) ε := ⟨neg_nonpos.2 hε.le, hε.le⟩
  have hy' : -ε ≤ y ∧ y ≤ 1 + ε := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [squeezeSquare, boxSqueeze, squeezeHeight]
  simp only [plateau_eq_one hε hx.1 hx.2, plateau_eq_one hε hy'.1 hy'.2, mul_one]
  rw [squeezeFirst]
  simp only [squeezeLine, sub_self, mul_zero]
  rw [squeezeSecond]
  simp only [squeezeLine, plateau_eq_one hε hx.1 hx.2, plateau_eq_one hε hy'.1 hy'.2, mul_one]
  simp only [squareHeight, squeezeLine, Prod.mk.injEq, true_and]
  exact ⟨by ring, trivial⟩

/-- **The push of a vertical line is at least as high as the squeeze of the band allows.** -/
theorem pushMap_height_ge (hy : y ∈ Icc (0 : ℝ) 1) (hz : P.low ≤ P.squareHeight ε z) :
    P.low + P.ratio' * (P.squareHeight ε z - P.low) ≤ (P.pushMap ε 1 (0, y, z)).2.2 := by
  rw [pushMap, one_mul, one_mul, P.squeezeSquare_line hε hy, squeezeBand, boxSqueeze_height]
  simp only [squeezeLine, mul_assoc]
  set Z := P.squareHeight ε z
  set u := plateau P.radius P.low (1 + P.edge) Z
  set v := plateau P.radius (P.column - P.width) (P.column + P.width)
    (P.column + (1 - (1 - P.ratio) * plateau ε (-(P.edge / 2)) (1 + P.edge / 2) Z) *
      (y - P.column))
  set x := plateau P.radius (-P.radius) P.radius (0 : ℝ)
  have h1 : x * (v * u) ≤ 1 :=
    mul_le_one₀ (plateau_le_one _ _ _ _) (mul_nonneg (plateau_nonneg _ _ _ _)
      (plateau_nonneg _ _ _ _)) (mul_le_one₀ (plateau_le_one _ _ _ _) (plateau_nonneg _ _ _ _)
      (plateau_le_one _ _ _ _))
  have h2 : (1 - P.ratio') * (x * (v * u)) * (Z - P.low) ≤ (1 - P.ratio') * (Z - P.low) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith [P.ratio'_lt]) h1)
      (sub_nonneg.2 hz)
  linarith

variable {c : ℝ}

/-- A point whose squeezed second coordinate lies over the inside of the band and whose squeezed
height lies in the square keeps to a vertical line. -/
theorem pushMap_straight (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : P.squareHeight ε z ∈ Icc (-(P.edge / 2)) (1 + P.edge / 2)) :
    P.pushMap ε 1 (0, y, z) = (0, P.column + P.scale * (y - P.column),
      P.low + P.ratio' * (P.squareHeight ε z - P.low)) := by
  have he := P.edge_pos
  have hl := P.low_lt
  have hpl : plateau ε (-(P.edge / 2)) (1 + P.edge / 2) (P.squareHeight ε z) = 1 :=
    plateau_eq_one hε hz.1 hz.2
  have hZ : squeezeLine ε (-(P.edge / 2)) (1 + P.edge / 2) 0 (1 - P.ratio) z ∈
      Icc P.low (1 + P.edge) := ⟨by
    show P.low ≤ P.squareHeight ε z
    linarith [hz.1], by
    show P.squareHeight ε z ≤ _
    linarith [hz.2]⟩
  have hm := P.pushMap_snd hε hy hZ
  simp only at hm
  rw [show squeezeLine ε (-(P.edge / 2)) (1 + P.edge / 2) 0 (1 - P.ratio) z =
    P.squareHeight ε z from rfl, hpl, mul_one, sub_sub_cancel] at hm
  have hyc : |P.ratio * (y - P.column)| ≤ P.width := by
    rw [abs_mul, abs_of_pos P.ratio_pos]
    refine (mul_le_of_le_one_right P.ratio_pos.le ?_).trans P.ratio_lt.le
    have := P.two_width_le
    have := P.column_le
    have := P.radius_pos
    have := P.radius_le
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  rw [abs_le] at hyc
  rw [plateau_eq_one P.radius_pos (by linarith [hyc.1] :
      P.column - P.width ≤ P.column + P.ratio * (y - P.column)) (by linarith [hyc.2]), mul_one,
    sub_sub_cancel] at hm
  have hk := P.ratio'_pos
  have hk1 := P.ratio'_lt
  have hZ' : P.low ≤ P.low + P.ratio' * (P.squareHeight ε z - P.low) ∧
      P.low + P.ratio' * (P.squareHeight ε z - P.low) ≤ 1 + P.edge := by
    have h0 : 0 ≤ P.squareHeight ε z - P.low := by linarith [hz.1]
    have := mul_le_of_le_one_left h0 hk1.le
    have := mul_nonneg hk.le h0
    constructor <;> linarith [hz.2]
  rw [plateau_eq_one P.radius_pos hZ'.1 hZ'.2, mul_one,
    squeezeLine_eq P.radius_pos (by linarith [hyc.1]) (by linarith [hyc.2])] at hm
  rw [hm, scale]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show P.column + _ = P.column + _
  ring

omit hε

/-- The middle coordinate of the image of a point that jogs, where the band is squeezed. -/
def descentY (y u : ℝ) : ℝ :=
  P.column + (1 - (1 - P.ratio') * plateau P.radius (P.column - P.width) (P.column + P.width)
    (jogY P.column y (1 - P.ratio) u)) * (jogY P.column y (1 - P.ratio) u - P.column)

/-- The height of the image of a point that jogs. -/
def descentZ (ε y u : ℝ) : ℝ :=
  jogHeight P.column P.width P.radius y (1 - P.ratio) (1 - P.ratio') P.low (-(P.edge / 2)) ε u

include hε

/-- **The image of a line below the square** is the jog while the first squeeze moves the point
across, and stands still below. -/
theorem pushMap_jog (hy : y ∈ Icc (0 : ℝ) 1) (hyc : y ≤ P.column - 2 * P.width)
    (hεe : ε ≤ P.edge / 2) (hz : P.squareHeight ε z ≤ -(P.edge / 2)) :
    (P.squareHeight ε z < -(P.edge / 2) - ε ∧ P.pushMap ε 1 (0, y, z) = (0, y, z)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, u = (P.squareHeight ε z - (-(P.edge / 2) - ε)) / ε ∧
        (P.low ≤ P.descentZ ε y u → P.pushMap ε 1 (0, y, z) =
          (0, P.descentY y u, P.descentZ ε y u)) := by
  have he := P.edge_pos
  have hr := P.radius_pos
  have hrw := P.radius_le
  rcases lt_or_ge (P.squareHeight ε z) (-(P.edge / 2) - ε) with hlt | hge
  · refine Or.inl ⟨hlt, ?_⟩
    have hzlt : z < -(P.edge / 2) - ε := by
      by_contra hle
      have h := (P.strictMono_squareHeight hε).monotone (not_lt.1 hle)
      rw [P.squareHeight_eq_self hε (Or.inl le_rfl)] at h
      linarith
    have h1 : P.squeezeSquare ε (1 - P.ratio) (0, y, z) = (0, y, z) := by
      refine boxSqueeze_eq_self hε fun h => ?_
      simp only [wideBox, mem_prod, mem_Ioo] at h
      linarith [h.2.2.1]
    rw [pushMap, one_mul, one_mul, h1, squeezeBand]
    refine boxSqueeze_eq_self hr fun h => ?_
    simp only [wideBox, mem_prod, mem_Ioo] at h
    linarith [h.2.1.1]
  · refine Or.inr ⟨(P.squareHeight ε z - (-(P.edge / 2) - ε)) / ε,
      ⟨div_nonneg (by linarith) hε.le, (div_le_one hε).2 (by linarith)⟩, rfl, fun hlow => ?_⟩
    set u := (P.squareHeight ε z - (-(P.edge / 2) - ε)) / ε with hu
    have hpl : plateau ε (-(P.edge / 2)) (1 + P.edge / 2) (P.squareHeight ε z) =
        Real.smoothTransition u := by
      rw [plateau, Real.smoothTransition.one_of_one_le
        (x := (1 + P.edge / 2 + ε - P.squareHeight ε z) / ε), mul_one]
      rw [le_div_iff₀ hε]
      linarith
    have hZu : -(P.edge / 2) - ε + ε * u = P.squareHeight ε z := by
      rw [hu]
      field_simp
      ring
    have hZlow : P.low ≤ P.squareHeight ε z := by linarith [P.low_lt]
    have hm := P.pushMap_snd hε hy ⟨hZlow, show P.squareHeight ε z ≤ _ by linarith⟩
    simp only at hm
    rw [show squeezeLine ε (-(P.edge / 2)) (1 + P.edge / 2) 0 (1 - P.ratio) z =
      P.squareHeight ε z from rfl, hpl] at hm
    rw [show P.column + (1 - (1 - P.ratio) * Real.smoothTransition u) * (y - P.column) =
      jogY P.column y (1 - P.ratio) u from rfl] at hm
    have hH : P.low + (1 - (1 - P.ratio') *
        plateau P.radius (P.column - P.width) (P.column + P.width)
          (jogY P.column y (1 - P.ratio) u)) * (P.squareHeight ε z - P.low) =
        P.descentZ ε y u := by
      rw [descentZ, jogHeight, hZu]
    rw [hH] at hm
    have hup : P.descentZ ε y u ≤ 1 + P.edge := by
      rw [← hH]
      have h0 : 0 ≤ P.squareHeight ε z - P.low := sub_nonneg.2 hZlow
      have := mul_le_of_le_one_left h0 (sub_le_self (1 : ℝ) (mul_nonneg
        (sub_nonneg.2 P.ratio'_lt.le) (plateau_nonneg P.radius (P.column - P.width)
          (P.column + P.width) (jogY P.column y (1 - P.ratio) u))))
      linarith
    rw [plateau_eq_one hr hlow hup, mul_one] at hm
    rw [hm, descentY, squeezeLine]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show _ - _ = P.column + _
    ring

/-! ### The window -/

omit hε

/-- The push leaves room for a window of six heights of the pushed square on both sides of the
pushed bottom base, between the band and the square. -/
structure HasRoom : Prop where
  ratio_lt : 12 * P.ratio < P.edge
  bot_lt : P.botHeight + 6 * P.scale < -P.edge

/-- The heights over which the descents are single ribbons. -/
def window : Set ℝ :=
  Icc (P.botHeight - 3 * P.scale) (P.botHeight + 4 * P.scale)

/-- The second crossing `f` of the line at `y` with the window. -/
structure IsDescent (ε y : ℝ) (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  exists_param : ∀ l ∈ P.window, ∃ u ∈ Ioo (0 : ℝ) 1, P.descentZ ε y u = l ∧
    f l = P.descentY y u ∧ deriv (P.descentZ ε y) u < 0 ∧
      ∀ v ∈ Icc (0 : ℝ) 1, P.descentZ ε y v = l → v = u

variable {P}

/-- The pushed bottom base, in heights above the lower end of the squeeze. -/
theorem botHeight_sub_low (P : PushSizes) : P.botHeight - P.low = P.ratio' * (0 - P.low) := by
  rw [botHeight]
  ring

/-- The band squeezed from the top of the jog stays below the window. -/
theorem HasRoom.low_add_lt (h : P.HasRoom) :
    P.low + P.ratio' * (-(P.edge / 2) - P.low) < P.botHeight - 6 * P.scale := by
  have := mul_lt_mul_of_pos_left h.ratio_lt P.ratio'_pos
  rw [botHeight, scale]
  linarith

/-- **Descents exist** for all small sizes of the first squeeze. -/
theorem exists_descent (h : P.HasRoom) (hy : y ∈ Icc (0 : ℝ) 1)
    (hyc : y ≤ P.column - 2 * P.width) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ f, P.IsDescent ε y f := by
  have hk := P.ratio_pos
  have hk' := P.ratio'_pos
  have hk1 := P.ratio_lt_one
  have hw := P.ratio_lt
  have hr := P.radius_pos
  have hrw := P.radius_le
  have he := P.edge_pos
  have hs := P.scale_pos
  obtain ⟨ε₀, hε₀, hjog⟩ := exists_jog (p := P.column) (w := P.width) (r := P.radius) (x := y)
    (s := 1 - P.ratio) (s' := 1 - P.ratio') (low := P.low) (z₀ := -(P.edge / 2))
    (l₁ := P.botHeight - 6 * P.scale) (l₂ := P.botHeight + 6 * P.scale) hr (by linarith)
    (by linarith) ⟨by linarith, by linarith⟩ (by
      rw [sub_sub_cancel]
      refine (mul_le_of_le_one_right hk.le ?_).trans hw.le
      linarith [hy.1, P.column_le])
    ⟨by linarith [P.ratio'_lt], by linarith⟩ (by linarith [P.low_lt]) (by
      rw [sub_sub_cancel]
      exact h.low_add_lt) (by linarith [h.bot_lt])
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨h0, h1, hd⟩ := hjog ε hε
  have hp : ContDiff ℝ ∞ fun u : ℝ => (ε, u) := contDiff_const.prodMk contDiff_id
  have hq := (contDiff_jogHeight P.column P.width P.radius y (1 - P.ratio) (1 - P.ratio') P.low
    (-(P.edge / 2))).comp hp
  simp only [Function.comp_def] at hq
  have hZ : ContDiff ℝ ∞ (P.descentZ ε y) := by
    unfold descentZ
    exact hq
  obtain ⟨g, hg, hgspec⟩ := exists_window_inverse hZ h0 h1 hd
  have hY : ContDiff ℝ ∞ (P.descentY y) := by
    have hj : ContDiff ℝ ∞ (jogY P.column y (1 - P.ratio)) :=
      contDiff_const.add ((contDiff_const.sub (contDiff_const.mul
        (Real.smoothTransition.contDiff (n := ⊤)))).mul contDiff_const)
    exact contDiff_const.add ((contDiff_const.sub (contDiff_const.mul
      ((contDiff_plateau _ _ _).comp hj))).mul (hj.sub contDiff_const))
  set χ := plateau P.scale (P.botHeight - 3 * P.scale) (P.botHeight + 4 * P.scale) with hχ
  refine ⟨fun l => χ l * P.descentY y (g l), ?_, fun l hl => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun l => ?_
    by_cases hl : l ∈ Ioo (P.botHeight - 6 * P.scale) (P.botHeight + 6 * P.scale)
    · exact (contDiff_plateau _ _ _).contDiffAt.mul (hY.contDiffAt.comp l
        (hg.contDiffAt (isOpen_Ioo.mem_nhds hl)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      simp only [mem_Ioo, not_and_or, not_lt] at hl
      have hev : ∀ᶠ x in 𝓝 l,
          x ≤ P.botHeight - 3 * P.scale - P.scale ∨ P.botHeight + 4 * P.scale + P.scale ≤ x := by
        rcases hl with hl | hl
        · filter_upwards [Iio_mem_nhds
            (show l < P.botHeight - 3 * P.scale - P.scale by linarith)] with x hx
          exact Or.inl hx.le
        · filter_upwards [Ioi_mem_nhds
            (show P.botHeight + 4 * P.scale + P.scale < l by linarith)] with x hx
          exact Or.inr hx.le
      filter_upwards [hev] with x hx
      rw [hχ, plateau_eq_zero hs hx, zero_mul]
  · obtain ⟨hu, hue, huniq⟩ := hgspec l ⟨by linarith [hl.1], by linarith [hl.2]⟩
    refine ⟨g l, hu, hue, ?_, hd _ (Ioo_subset_Icc_self hu) ?_, huniq⟩
    · simp only [hχ, plateau_eq_one hs hl.1 hl.2, one_mul]
    · rw [show jogHeight _ _ _ _ _ _ _ _ _ (g l) = l from hue]
      exact ⟨by linarith [hl.1], by linarith [hl.2]⟩

variable {f f' : ℝ → ℝ} {l y' : ℝ} (h : P.HasRoom) (hεe : ε ≤ P.edge / 2)
include h hε hεe

/-- Where a line crosses the window the jog is on the rising end of the band. -/
theorem jogY_mem (hyc : y ≤ P.column - 2 * P.width) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hl : P.descentZ ε y u ∈ P.window) :
    jogY P.column y (1 - P.ratio) u ∈
      Ioo (P.column - P.width - P.radius) (P.column - P.width) := by
  have hs := P.scale_pos
  have hr := P.radius_pos
  have hk := P.ratio'_pos
  set Y := jogY P.column y (1 - P.ratio) u with hY
  set R := -(P.edge / 2) - ε + ε * u with hR
  have hRe : -P.edge ≤ R := by nlinarith [hu.1]
  have hR0 : R ≤ -(P.edge / 2) := by nlinarith [hu.2]
  have hYle : Y ≤ P.column := by
    have h1 : (1 - (1 - P.ratio) * Real.smoothTransition u) * (y - P.column) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith [P.radius_pos, P.radius_le])
      have := mul_le_of_le_one_right (show 0 ≤ 1 - P.ratio by linarith [P.ratio_lt_one])
        (Real.smoothTransition.le_one u)
      linarith [P.ratio_pos]
    rw [hY, jogY]
    linarith
  have heq : P.descentZ ε y u = P.low + (1 - (1 - P.ratio') *
      plateau P.radius (P.column - P.width) (P.column + P.width) Y) * (R - P.low) := rfl
  constructor
  · by_contra hle
    rw [not_lt] at hle
    rw [plateau_eq_zero hr (Or.inl hle), mul_zero, sub_zero, one_mul] at heq
    linarith [h.bot_lt, hl.2]
  · by_contra hle
    rw [not_lt] at hle
    rw [plateau_eq_one hr hle (by linarith [P.radius_pos, P.radius_le]), mul_one,
      sub_sub_cancel] at heq
    have := mul_le_mul_of_nonneg_left (show R - P.low ≤ -(P.edge / 2) - P.low by linarith) hk.le
    linarith [h.low_add_lt, hl.1]

/-- A descent runs between the left end of the band and the pushed square. -/
theorem IsDescent.mem_Ioo (hyc : y ≤ P.column - 2 * P.width)
    (hf : P.IsDescent ε y f) (hl : l ∈ P.window) :
    f l ∈ Ioo (P.column - 2 * P.width) (P.column - P.scale) := by
  obtain ⟨u, hu, hue, hfl, -, -⟩ := hf.exists_param l hl
  obtain ⟨h1, h2⟩ := P.jogY_mem hε h hεe hyc (Ioo_subset_Icc_self hu) (hue.symm ▸ hl)
  have hk := P.ratio'_pos
  have hk1 := P.ratio'_lt
  rw [hfl, descentY]
  set Y := jogY P.column y (1 - P.ratio) u
  set φ := plateau P.radius (P.column - P.width) (P.column + P.width) Y
  have hA : P.ratio' ≤ 1 - (1 - P.ratio') * φ := by
    have := mul_le_of_le_one_right (show 0 ≤ 1 - P.ratio' by linarith)
      (show φ ≤ 1 from plateau_le_one _ _ _ _)
    linarith
  have hA1 : 1 - (1 - P.ratio') * φ ≤ 1 := by
    linarith [mul_nonneg (show 0 ≤ 1 - P.ratio' by linarith)
      (show 0 ≤ φ from plateau_nonneg _ _ _ _)]
  have hpY : P.width ≤ P.column - Y ∧ P.column - Y < 2 * P.width := by
    constructor <;> linarith [P.radius_le]
  have hlow : P.ratio' * P.width ≤ (1 - (1 - P.ratio') * φ) * (P.column - Y) :=
    mul_le_mul hA hpY.1 (by linarith [P.radius_pos, P.radius_le]) (by linarith)
  have hhigh : (1 - (1 - P.ratio') * φ) * (P.column - Y) ≤ P.column - Y :=
    mul_le_of_le_one_left (by linarith [P.radius_pos, P.radius_le]) hA1
  have hs : P.scale < P.ratio' * P.width := mul_lt_mul_of_pos_left P.ratio_lt hk
  constructor <;> linarith

/-- **Descents follow each other in the opposite order.** -/
theorem IsDescent.lt (hlt : y < y')
    (hyc : y' ≤ P.column - 2 * P.width) (hf : P.IsDescent ε y f) (hf' : P.IsDescent ε y' f')
    (hl : l ∈ P.window) : f' l < f l := by
  have hyc₀ : y ≤ P.column - 2 * P.width := hlt.le.trans hyc
  obtain ⟨u, hu, hue, hfl, -, -⟩ := hf.exists_param l hl
  obtain ⟨u', hu', hue', hfl', -, huniq⟩ := hf'.exists_param l hl
  have hm := P.jogY_mem hε h hεe hyc₀ (Ioo_subset_Icc_self hu) (hue.symm ▸ hl)
  have hm' := P.jogY_mem hε h hεe hyc (Ioo_subset_Icc_self hu') (hue'.symm ▸ hl)
  have hr := P.radius_pos
  have hk := P.ratio'_pos
  have hk1 := P.ratio'_lt
  set φ := plateau P.radius (P.column - P.width) (P.column + P.width) with hφ
  have hmono : MonotoneOn φ (Iic P.column) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _)
      (contDiff_plateau _ _ _).continuous.continuousOn
      ((contDiff_plateau _ _ _).differentiable (by simp)).differentiableOn fun x hx => ?_
    rw [interior_Iic, mem_Iio] at hx
    have := sub_mul_deriv_plateau_nonpos hr (a := P.column - P.width) (b := P.column + P.width)
      (c := P.column) (t := x) (by linarith [P.radius_le]) (by linarith [P.radius_le])
    exact nonneg_of_mul_nonpos_right this (by linarith)
  have hstrict : StrictMonoOn φ (Ioo (P.column - P.width - P.radius) (P.column - P.width)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (contDiff_plateau _ _ _).continuous.continuousOn
      fun x hx => deriv_plateau_pos hr (by linarith [P.radius_le])
        (interior_subset hx).1 (interior_subset hx).2
  have hzpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < -(P.edge / 2) - ε + ε * v - P.low := fun v hv => by
    have := mul_nonneg hε.le hv.1
    linarith [P.low_lt]
  have hjY : ∀ {a b v : ℝ}, a < b → b ≤ P.column →
      jogY P.column a (1 - P.ratio) v < jogY P.column b (1 - P.ratio) v := fun {a b v} hab _ => by
    have hc : 0 < 1 - (1 - P.ratio) * Real.smoothTransition v := by
      have := mul_le_of_le_one_right (show 0 ≤ 1 - P.ratio by linarith [P.ratio_lt_one])
        (Real.smoothTransition.le_one v)
      linarith [P.ratio_pos]
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hab P.column) hc
    simp only [jogY]
    linarith
  have hjle : ∀ {a v : ℝ}, a ≤ P.column → jogY P.column a (1 - P.ratio) v ≤ P.column := by
    intro a v ha
    have hc : 0 ≤ 1 - (1 - P.ratio) * Real.smoothTransition v := by
      have := mul_le_of_le_one_right (show 0 ≤ 1 - P.ratio by linarith [P.ratio_lt_one])
        (Real.smoothTransition.le_one v)
      linarith [P.ratio_pos]
    have := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.2 ha)
    simp only [jogY]
    linarith
  have hycol : y' ≤ P.column := by linarith [P.radius_le]
  have hcol : y ≤ P.column := hlt.le.trans hycol
  -- the outer line jogs later
  have hfull : u' ≤ u := by
    by_contra hgt
    rw [not_le] at hgt
    have hle : P.descentZ ε y' u ≤ l := by
      rw [← hue, descentZ, descentZ, jogHeight, jogHeight]
      have hφle := hmono (hjle hcol) (hjle hycol) (hjY (v := u) hlt hycol).le
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφle (sub_nonneg.2 hk1.le))
        (hzpos u (Ioo_subset_Icc_self hu)).le
      linarith
    have hstart : l ≤ P.descentZ ε y' 0 := by
      rw [descentZ, jogHeight, jogY, Real.smoothTransition.zero]
      simp only [mul_zero, sub_zero, one_mul, add_sub_cancel, add_zero]
      rw [plateau_eq_zero hr (Or.inl (by linarith [P.radius_le])), mul_zero, sub_zero, one_mul]
      linarith [h.bot_lt, hl.2, P.scale_pos]
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc' hu.1.le
      ((contDiff_jogHeight _ _ _ _ _ _ _ _).comp
        (contDiff_const.prodMk contDiff_id)).continuous.continuousOn ⟨hle, hstart⟩
    exact (huniq v ⟨hv.1, hv.2.trans hu.2.le⟩ hve ▸ hv.2).not_gt hgt
  set Y := jogY P.column y (1 - P.ratio) u
  set Y' := jogY P.column y' (1 - P.ratio) u'
  set R := -(P.edge / 2) - ε + ε * u - P.low
  set R' := -(P.edge / 2) - ε + ε * u' - P.low
  have hR' : 0 < R' := hzpos u' (Ioo_subset_Icc_self hu')
  set Aa := 1 - (1 - P.ratio') * φ Y with hAa
  set Ab := 1 - (1 - P.ratio') * φ Y' with hAb
  have eR : Aa * R = l - P.low := by
    rw [← hue, descentZ, jogHeight]
    ring
  have eR' : Ab * R' = l - P.low := by
    rw [← hue', descentZ, jogHeight]
    ring
  have hApos : ∀ x, 0 < 1 - (1 - P.ratio') * φ x := fun x => by
    have := mul_le_of_le_one_right (show 0 ≤ 1 - P.ratio' by linarith)
      (show φ x ≤ 1 from plateau_le_one _ _ _ _)
    linarith
  rcases hfull.lt_or_eq with hult | huu
  · have hRR : R' < R := by
      have := mul_lt_mul_of_pos_left hult hε
      linarith
    have hA : Aa < Ab := by
      by_contra hge
      rw [not_lt] at hge
      have := mul_lt_mul_of_pos_left hRR (hApos Y')
      have := mul_le_mul_of_nonneg_right hge (hR'.trans hRR).le
      linarith
    have hYY : Y' < Y := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := hmono (show Y ∈ Iic P.column by
        rw [mem_Iic]; linarith [hm.2, P.radius_le]) (show Y' ∈ Iic P.column by
        rw [mem_Iic]; linarith [hm'.2, P.radius_le]) hge
      have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hk1.le)
      linarith
    rw [hfl, hfl', descentY, descentY]
    have hneg : Y - P.column < 0 := by linarith [hm.2, P.radius_le]
    have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right hYY P.column) (hApos Y')
    have h3 := mul_le_mul_of_nonpos_right hA.le hneg.le
    linarith
  · exfalso
    subst huu
    have hφeq : φ Y = φ Y' := by
      have hA : Aa = Ab := mul_right_cancel₀ hR'.ne' (eR.trans eR'.symm)
      exact mul_left_cancel₀ (show 1 - P.ratio' ≠ 0 by linarith) (by linarith)
    exact (hstrict hm hm' (hjY hlt hycol)).ne hφeq

omit h in
/-- A line below the square, read in the window: next to the square, or on its descent. -/
theorem line_below (hy : y ∈ Icc (0 : ℝ) 1) (hyc : y ≤ P.column - 2 * P.width)
    (hf : P.IsDescent ε y f) (hz : z ≤ 0) (hzl : P.botHeight + 4 * P.scale < z)
    (hl : (P.pushMap ε 1 (0, y, z)).2.2 ∈ P.window) :
    P.squareHeight ε z ∈ Ioc (-(P.edge / 2)) 0 ∨
      ∃ u ∈ Ioo (0 : ℝ) 1, P.squareHeight ε z = -(P.edge / 2) - ε + ε * u ∧
        P.pushMap ε 1 (0, y, z) = (0, f (P.pushMap ε 1 (0, y, z)).2.2, P.descentZ ε y u) := by
  have hs := P.scale_pos
  have hZ0 : P.squareHeight ε z ≤ 0 := by
    have := (P.strictMono_squareHeight hε).monotone hz
    rwa [P.squareHeight_eq hε (z := 0) ⟨by linarith [P.edge_pos], by linarith [P.edge_pos]⟩,
      mul_zero] at this
  rcases lt_or_ge (-(P.edge / 2)) (P.squareHeight ε z) with hgt | hle
  · exact Or.inl ⟨hgt, hZ0⟩
  rcases P.pushMap_jog hε hy hyc hεe hle with ⟨-, he⟩ | ⟨u, hu, hue, he⟩
  · rw [he] at hl
    exact absurd hl.2 (not_le.2 hzl)
  have hlow : P.low ≤ P.descentZ ε y u := by
    rw [descentZ, jogHeight]
    have h1 : 0 ≤ 1 - (1 - P.ratio') *
        plateau P.radius (P.column - P.width) (P.column + P.width)
          (jogY P.column y (1 - P.ratio) u) := by
      have := mul_le_of_le_one_right (show 0 ≤ 1 - P.ratio' by linarith [P.ratio'_lt])
        (plateau_le_one P.radius (P.column - P.width) (P.column + P.width)
          (jogY P.column y (1 - P.ratio) u))
      linarith [P.ratio'_pos]
    have h2 : 0 ≤ -(P.edge / 2) - ε + ε * u - P.low := by
      linarith [P.low_lt, mul_nonneg hε.le hu.1]
    linarith [mul_nonneg h1 h2]
  rw [he hlow] at hl ⊢
  obtain ⟨u₀, hu₀, -, hfl, -, huniq⟩ := hf.exists_param _ hl
  obtain rfl := huniq u hu rfl
  refine Or.inr ⟨u, hu₀, ?_, ?_⟩
  · rw [hue]
    field_simp
    ring
  · rw [hfl]

omit hε h hεe

/-- The second coordinate of the straight part of the image of the line at `y`. -/
def straightY (P : PushSizes) (y : ℝ) : ℝ :=
  P.column + P.scale * (y - P.column)

/-- The push at one time is differentiable. -/
theorem differentiable_pushMap (P : PushSizes) (ε : ℝ) :
    Differentiable ℝ (P.pushMap ε 1) :=
  ((P.contDiff_pushMap ε).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => ((1 : ℝ), v))
      ).differentiable (by simp)

/-- The velocity of the image of a vertical line that runs along a graph over the heights. -/
theorem fderiv_up_of_graph {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {g H : ℝ → ℝ} {d : ℝ}
    (hG : DifferentiableAt ℝ G (0, y, z)) (hg : DifferentiableAt ℝ g (H z))
    (hH : HasDerivAt H d z) (he : ∀ᶠ x in 𝓝 z, G (0, y, x) = (0, g (H x), H x)) :
    fderiv ℝ G (0, y, z) (0, 0, 1) = (0, deriv g (H z) * d, d) := by
  have hline : HasDerivAt (fun x : ℝ => ((0 : ℝ), y, x)) (0, 0, 1) z :=
    (hasDerivAt_const z 0).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
  exact ((hG.hasFDerivAt.comp_hasDerivAt z hline).congr_of_eventuallyEq
    (he.mono fun _ hx => hx.symm)).unique
      ((hasDerivAt_const z 0).prodMk ((hg.hasDerivAt.comp z hH).prodMk hH))

include hε

/-- **The straight part of the image of a line**: a vertical segment through the pushed square,
run upwards. -/
theorem pushMap_straight_up (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : P.squareHeight ε z ∈ Ioo (-(P.edge / 2)) (1 + P.edge / 2)) :
    P.pushMap ε 1 (0, y, z) = (0, P.straightY y, P.botHeight + P.ratio' * P.squareHeight ε z) ∧
      ∃ d > (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) = (0, 0, d) := by
  have he : ∀ x, P.squareHeight ε x ∈ Ioo (-(P.edge / 2)) (1 + P.edge / 2) →
      P.pushMap ε 1 (0, y, x) =
        (0, P.straightY y, P.botHeight + P.ratio' * P.squareHeight ε x) := fun x hx => by
    rw [P.pushMap_straight hε hy (Ioo_subset_Icc_self hx), straightY, botHeight]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show _ + _ = _ + _
    ring
  have hd := ((P.contDiff_squareHeight (ε := ε)).differentiable (by simp) z).hasDerivAt
  refine ⟨he z hz, _, mul_pos P.ratio'_pos (P.deriv_squareHeight_pos hε z), ?_⟩
  have h := fderiv_up_of_graph (G := P.pushMap ε 1) (y := y) (g := fun _ => P.straightY y)
    (P.differentiable_pushMap ε _) (differentiableAt_const _)
    ((hd.const_mul P.ratio').const_add P.botHeight) ?_
  · simpa using h
  · filter_upwards [((P.contDiff_squareHeight (ε := ε)).continuous.tendsto z).eventually
      (Ioo_mem_nhds hz.1 hz.2)] with x hx using he x hx

include h hεe

/-- **The descending part of the image of a line** follows the descent and runs downwards. -/
theorem pushMap_descent (hy : y ∈ Icc (0 : ℝ) 1) (hyc : y ≤ P.column - 2 * P.width)
    (hf : P.IsDescent ε y f) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hz : P.squareHeight ε z = -(P.edge / 2) - ε + ε * u)
    (hl : P.descentZ ε y u ∈ Ioo (P.botHeight - 3 * P.scale) (P.botHeight + 4 * P.scale)) :
    P.pushMap ε 1 (0, y, z) = (0, f (P.descentZ ε y u), P.descentZ ε y u) ∧
      ∃ d < (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) =
        (0, deriv f (P.descentZ ε y u) * d, d) := by
  have hlw : ∀ l ∈ P.window, P.low ≤ l := fun l hl => by
    have := h.low_add_lt
    have := mul_nonneg P.ratio'_pos.le (show 0 ≤ -(P.edge / 2) - P.low by
      linarith [P.low_lt, P.edge_pos])
    linarith [hl.1, P.scale_pos]
  set U : ℝ → ℝ := fun x => (P.squareHeight ε x - (-(P.edge / 2) - ε)) / ε with hU
  have hUz : U z = u := by
    simp only [hU, hz]
    field_simp
    ring
  have hcU : Continuous U := by
    have := (P.contDiff_squareHeight (ε := ε)).continuous
    fun_prop
  have hD : ContDiff ℝ ∞ (P.descentZ ε y) := by
    have hq := (contDiff_jogHeight P.column P.width P.radius y (1 - P.ratio) (1 - P.ratio') P.low
      (-(P.edge / 2))).comp
        (show ContDiff ℝ ∞ fun v : ℝ => (ε, v) from contDiff_const.prodMk contDiff_id)
    simp only [Function.comp_def] at hq
    unfold descentZ
    exact hq
  have he : ∀ x, U x ∈ Ioo (0 : ℝ) 1 → P.descentZ ε y (U x) ∈ P.window →
      P.pushMap ε 1 (0, y, x) = (0, f (P.descentZ ε y (U x)), P.descentZ ε y (U x)) := by
    intro x hx hxl
    have hxu : P.squareHeight ε x = -(P.edge / 2) - ε + ε * U x := by
      simp only [hU]
      field_simp
      ring
    have hx0 := mul_pos hε hx.1
    have hx1 := mul_lt_mul_of_pos_left hx.2 hε
    rcases P.pushMap_jog hε hy hyc hεe (z := x) (by linarith) with ⟨hlt, -⟩ | ⟨v, -, hv, hve⟩
    · linarith
    rw [show v = U x from hv] at hve
    obtain ⟨u₀, -, -, hfl, -, huniq⟩ := hf.exists_param _ hxl
    rw [hve (hlw _ hxl), hfl, ← huniq (U x) (Ioo_subset_Icc_self hx) rfl]
  have hd : HasDerivAt (fun x => P.descentZ ε y (U x))
      (deriv (P.descentZ ε y) u * (deriv (P.squareHeight ε) z / ε)) z := by
    refine HasDerivAt.comp z ?_ ((((P.contDiff_squareHeight (ε := ε)).differentiable (by simp)
      z).hasDerivAt.sub_const _).div_const ε)
    rw [hUz]
    exact (hD.differentiable (by simp) u).hasDerivAt
  have hwin : P.descentZ ε y u ∈ P.window := Ioo_subset_Icc_self hl
  obtain ⟨u₀, -, -, -, hneg, huniq⟩ := hf.exists_param _ hwin
  rw [← huniq u (Ioo_subset_Icc_self hu) rfl] at hneg
  refine ⟨by simpa only [hUz] using he z (hUz ▸ hu) (hUz ▸ hwin), _,
    mul_neg_of_neg_of_pos hneg (div_pos (P.deriv_squareHeight_pos hε z) hε), ?_⟩
  have := fderiv_up_of_graph (g := f) (P.differentiable_pushMap ε (0, y, z))
    (hf.contDiff.differentiable (by simp) _) hd ?_
  · simpa only [hUz] using this
  · filter_upwards [(hcU.tendsto z).eventually (hUz.symm ▸ isOpen_Ioo.mem_nhds hu),
      ((hD.continuous.comp hcU).tendsto z).eventually
        (show Ioo _ _ ∈ 𝓝 (P.descentZ ε y (U z)) from hUz.symm ▸ isOpen_Ioo.mem_nhds hl)]
      with x hx hxl using he x hx (Ioo_subset_Icc_self hxl)

omit hε h hεe

/-- Every squeezed height between those of the ends of an interval is taken in it. -/
theorem exists_squareHeight_eq {a b Z : ℝ} (hab : a ≤ b)
    (hZ : Z ∈ Icc (P.squareHeight ε a) (P.squareHeight ε b)) :
    ∃ z ∈ Icc a b, P.squareHeight ε z = Z :=
  intermediate_value_Icc hab (P.contDiff_squareHeight (ε := ε)).continuous.continuousOn hZ

include hε h hεe

/-- **A line below the square in the interior of the window** is straight below the pushed
bottom base, or descends. -/
theorem line_below_cases (hy : y ∈ Icc (0 : ℝ) 1) (hyc : y ≤ P.column - 2 * P.width)
    (hf : P.IsDescent ε y f) (hz : z ≤ 0) (hzl : P.botHeight + 4 * P.scale < z)
    (hl : (P.pushMap ε 1 (0, y, z)).2.2 ∈
      Ioo (P.botHeight - 3 * P.scale) (P.botHeight + 4 * P.scale)) :
    (∃ l ≤ P.botHeight, P.pushMap ε 1 (0, y, z) = (0, P.straightY y, l) ∧
        ∃ d > (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) = (0, 0, d)) ∨
      ∃ l, P.pushMap ε 1 (0, y, z) = (0, f l, l) ∧
        ∃ d < (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) = (0, deriv f l * d, d) := by
  rcases P.line_below hε hεe hy hyc hf hz hzl (Ioo_subset_Icc_self hl) with hs | ⟨u, hu, hue, he⟩
  · obtain ⟨e1, e2⟩ :=
      P.pushMap_straight_up hε hy ⟨hs.1, by linarith [hs.2, P.edge_pos]⟩
    exact Or.inl ⟨_, by linarith [mul_nonpos_of_nonneg_of_nonpos P.ratio'_pos.le hs.2], e1, e2⟩
  · rw [he] at hl
    obtain ⟨e1, e2⟩ := P.pushMap_descent hε h hεe hy hyc hf hu hue hl
    exact Or.inr ⟨_, e1, e2⟩

omit hεe

omit hε in
/-- The window is short against the room. -/
theorem HasRoom.small : 12 * P.scale < P.ratio' * P.edge := by
  have := mul_lt_mul_of_pos_left h.ratio_lt P.ratio'_pos
  rw [scale]
  linarith

/-- A line above the square in the window is straight above the pushed top base. -/
theorem line_above (hy : y ∈ Icc (0 : ℝ) 1) (hz : 1 ≤ z)
    (hl : (P.pushMap ε 1 (0, y, z)).2.2 ≤ P.botHeight + 4 * P.scale) :
    ∃ l, P.botHeight + P.scale ≤ l ∧ P.pushMap ε 1 (0, y, z) = (0, P.straightY y, l) ∧
      ∃ d > (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) = (0, 0, d) := by
  have he := P.edge_pos
  have hk := P.ratio'_pos
  have h1 : P.ratio ≤ P.squareHeight ε z := by
    have := (P.strictMono_squareHeight hε).monotone hz
    rwa [P.squareHeight_eq hε (z := 1) ⟨by linarith, by linarith⟩, mul_one] at this
  have hlt : P.squareHeight ε z < 1 + P.edge / 2 := by
    by_contra hge
    rw [not_lt] at hge
    have h2 := P.pushMap_height_ge hε hy (z := z) (by linarith [P.low_lt])
    have h3 := mul_le_mul_of_nonneg_left
      (show 1 + P.edge / 2 - P.low ≤ P.squareHeight ε z - P.low by linarith) hk.le
    have := h.small
    have := botHeight_sub_low P
    have := mul_pos hk (show (0 : ℝ) < 1 by norm_num)
    linarith [mul_pos hk he]
  obtain ⟨e1, e2⟩ :=
    P.pushMap_straight_up hε hy ⟨by linarith [P.ratio_pos], hlt⟩
  refine ⟨_, ?_, e1, e2⟩
  have := mul_le_mul_of_nonneg_left h1 hk.le
  rw [scale]
  linarith

/-- The straight part below the pushed square takes every height of the window up to the pushed
bottom base. -/
theorem exists_straight_below (hy : y ∈ Icc (0 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Icc (P.botHeight - 3 * P.scale) P.botHeight) :
    ∃ z ∈ Icc (-(P.edge / 2) - ε) 0, P.pushMap ε 1 (0, y, z) = (0, P.straightY y, l) ∧
      ∃ d > (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) = (0, 0, d) := by
  have he := P.edge_pos
  have hk := P.ratio'_pos
  have hsc : P.scale = P.ratio' * P.ratio := rfl
  obtain ⟨Z, hZ, rfl⟩ : ∃ Z, Z ∈ Icc (-(3 * P.ratio)) 0 ∧ P.botHeight + P.ratio' * Z = l := by
    refine ⟨(l - P.botHeight) / P.ratio', ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [le_div_iff₀ hk]; linarith [hl.1]
    · rw [div_le_iff₀ hk]; linarith [hl.2]
  have := h.ratio_lt
  obtain ⟨z, hz, hze⟩ := P.exists_squareHeight_eq (ε := ε)
    (show -(P.edge / 2) - ε ≤ 0 by linarith) (Z := Z) (by
      rw [P.squareHeight_eq_self hε (Or.inl le_rfl),
        P.squareHeight_eq hε (z := 0) ⟨by linarith, by linarith⟩, mul_zero]
      exact ⟨by linarith [hZ.1], hZ.2⟩)
  obtain ⟨e1, e2⟩ := P.pushMap_straight_up hε hy (z := z)
    (by rw [hze]; exact ⟨by linarith [hZ.1, P.ratio_pos], by linarith [hZ.2]⟩)
  exact ⟨z, hz, by rw [e1, hze], e2⟩

/-- The straight part above the pushed square takes every height of the window from the pushed
top base on. -/
theorem exists_straight_above (hy : y ∈ Icc (0 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Icc (P.botHeight + P.scale) (P.botHeight + 4 * P.scale)) :
    ∃ z ∈ Icc 1 (1 + P.edge / 2 + ε), P.pushMap ε 1 (0, y, z) = (0, P.straightY y, l) ∧
      ∃ d > (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) = (0, 0, d) := by
  have he := P.edge_pos
  have hk := P.ratio'_pos
  have hsc : P.scale = P.ratio' * P.ratio := rfl
  obtain ⟨Z, hZ, rfl⟩ : ∃ Z, Z ∈ Icc P.ratio (4 * P.ratio) ∧
      P.botHeight + P.ratio' * Z = l := by
    refine ⟨(l - P.botHeight) / P.ratio', ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [le_div_iff₀ hk]; linarith [hl.1]
    · rw [div_le_iff₀ hk]; linarith [hl.2]
  have := h.ratio_lt
  obtain ⟨z, hz, hze⟩ := P.exists_squareHeight_eq (ε := ε)
    (show 1 ≤ 1 + P.edge / 2 + ε by linarith) (Z := Z) (by
      rw [P.squareHeight_eq hε (z := 1) ⟨by linarith, by linarith⟩,
        P.squareHeight_eq_self hε (Or.inr le_rfl), mul_one]
      exact ⟨hZ.1, by linarith [hZ.2, P.ratio_lt_one]⟩)
  obtain ⟨e1, e2⟩ := P.pushMap_straight_up hε hy (z := z)
    (by rw [hze]; exact ⟨by linarith [hZ.1, P.ratio_pos], by linarith [hZ.2, P.ratio_lt_one]⟩)
  exact ⟨z, hz, by rw [e1, hze], e2⟩

include hεe

/-- The descent takes every height of the interior of the window. -/
theorem exists_descending (hy : y ∈ Icc (0 : ℝ) 1) (hyc : y ≤ P.column - 2 * P.width)
    (hf : P.IsDescent ε y f) {l : ℝ}
    (hl : l ∈ Ioo (P.botHeight - 3 * P.scale) (P.botHeight + 4 * P.scale)) :
    ∃ z ∈ Icc (-(P.edge / 2) - ε) 0, P.pushMap ε 1 (0, y, z) = (0, f l, l) ∧
      ∃ d < (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, y, z) (0, 0, 1) = (0, deriv f l * d, d) := by
  have he := P.edge_pos
  obtain ⟨u, hu, rfl, -, -, -⟩ := hf.exists_param l (Ioo_subset_Icc_self hl)
  have h1 := mul_lt_mul_of_pos_left hu.2 hε
  have h0 := mul_pos hε hu.1
  obtain ⟨z, hz, hze⟩ := P.exists_squareHeight_eq (ε := ε)
    (show -(P.edge / 2) - ε ≤ 0 by linarith) (Z := -(P.edge / 2) - ε + ε * u) (by
      rw [P.squareHeight_eq_self hε (Or.inl le_rfl),
        P.squareHeight_eq hε (z := 0) ⟨by linarith, by linarith⟩, mul_zero]
      constructor <;> linarith)
  obtain ⟨e1, e2⟩ := P.pushMap_descent hε h hεe hy hyc hf hu hze hl
  exact ⟨z, hz, e1, e2⟩

omit hε h hεe

/-- At time `1` the push carries the first coordinate direction at the plane of first coordinate
zero to a positive multiple of itself. -/
theorem fderiv_pushMap_front (P : PushSizes) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ P.radius)
    (q : ℝ × ℝ) :
    ∃ κ > (0 : ℝ), fderiv ℝ (P.pushMap ε 1) (0, q) (1, 0, 0) = (κ, 0, 0) := by
  obtain ⟨κ, hκ, h⟩ := P.exists_pushMap_plane hε (right_mem_Icc.2 zero_le_one) hεr q
  have hline : HasDerivAt (fun x : ℝ => ((x, q) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)
  have h1 : HasDerivAt (fun x : ℝ => ((κ * x, (P.pushMap ε 1 (0, q)).2) : ℝ × ℝ × ℝ))
      (κ, 0, 0) 0 :=
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul κ : HasDerivAt (fun x => κ * x) κ 0).prodMk
      (hasDerivAt_const (0 : ℝ) _)
  refine ⟨κ, hκ, (((P.differentiable_pushMap ε _).hasFDerivAt.comp_hasDerivAt 0 hline
    ).congr_of_eventuallyEq ?_).unique h1⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hε) hε] with x hx using (h x hx).symm

end RibbonGraphB.Pushdown.PushSizes

end
