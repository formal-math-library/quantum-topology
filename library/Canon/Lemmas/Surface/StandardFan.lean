/-
A fan of triangles over the upper half of the holed disc under the standard surface.
-/
import Canon.Lemmas.Surface.StandardModel
import Mathlib.Analysis.Convex.StdSimplex

/-!
# A fan over half of the holed disc

The standard surface of genus `g` lies over the closed unit disc with `g` round holes on the
axis. The upper half of this holed disc is the closed cell between the lower arc, made of the
axis and the upper halves of the hole circles, and the upper half of the unit circle. The axis
meets the circles in the `2 g + 2` breakpoints, and coning them from the top cuts the cell into
`2 g + 1` triangles.

## Main definitions

* `Surface.StandardModel.breakpoint g j`: the crossings of the axis with the circles, in order.
* `Surface.StandardModel.innerArc`, `Surface.StandardModel.outerArc`: the two arcs as graphs.
* `Surface.StandardModel.cellMap`: the straight triangle `|x| + u ≤ 1`, `u ≥ 0`, onto the cell.
* `Surface.StandardModel.fanTriangle g j`: the `j`-th triangle of the cell.

## Main results

* `Surface.StandardModel.fanTriangle_meet_of_lt`: two triangles share a side or a vertex.
* `Surface.StandardModel.snd_fanTriangle_eq_zero`,
  `Surface.StandardModel.profile_fanTriangle_eq_zero`: the sides on the axis and on the circles.
* `Surface.StandardModel.exists_fanTriangle_eq`: the triangles cover the cell.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Surface.StandardModel

variable {g : ℕ}

/-- The abscissa of the centre of hole number `i`. -/
def centre (g i : ℕ) : ℝ := -1 + (2 * (i : ℝ) + 1) / g

/-- The common radius of the holes. -/
def radius (g : ℕ) : ℝ := 1 / (3 * (g : ℝ))

/-- The crossings of the axis with the unit circle and the hole circles, from left to right. -/
def breakpoint (g j : ℕ) : ℝ :=
  if j = 0 then -1 else if j ≤ 2 * g then
    (if Odd j then centre g (j / 2) - radius g else centre g (j / 2 - 1) + radius g)
  else 1

/-- The height of the upper half of the hole circle over `x`, and `0` off the holes. -/
def innerArc (g : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin g, Real.sqrt (radius g ^ 2 - (x - centre g i) ^ 2)

/-- The height of the upper half of the unit circle over `x`. -/
def outerArc (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- The vertical segments over the axis are mapped affinely onto those of the half holed
disc. -/
def cellMap (g : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, innerArc g p.1 + p.2 / (1 - |p.1|) * (outerArc p.1 - innerArc g p.1))

/-- The straight triangle on two neighbouring breakpoints and the apex `(0, 1)`. -/
def fanPoint (g j : ℕ) (t : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  (t 0 * breakpoint g j + t 1 * breakpoint g (j + 1), t 2)

/-- The triangle of the half holed disc on two neighbouring breakpoints. -/
def fanTriangle (g j : ℕ) (t : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  cellMap g (fanPoint g j t)

theorem hole_eq (i : Fin g) (x y : ℝ) :
    hole g i x y = (x - centre g i) ^ 2 + y ^ 2 - radius g ^ 2 := rfl

theorem breakpoint_zero (g : ℕ) : breakpoint g 0 = -1 := if_pos rfl

theorem breakpoint_last (g : ℕ) : breakpoint g (2 * g + 1) = 1 := by
  rw [breakpoint, if_neg (by omega), if_neg (by omega)]

theorem breakpoint_odd {i : ℕ} (h : i < g) :
    breakpoint g (2 * i + 1) = centre g i - radius g := by
  rw [breakpoint, if_neg (by omega), if_pos (by omega), if_pos (odd_two_mul_add_one i)]
  congr 2
  omega

theorem breakpoint_even {i : ℕ} (h : i < g) :
    breakpoint g (2 * i + 2) = centre g i + radius g := by
  rw [breakpoint, if_neg (by omega), if_pos (by omega),
    if_neg (by simp [parity_simps])]
  congr 2
  omega

theorem breakpoint_lt_succ {j : ℕ} (h : j ≤ 2 * g) :
    breakpoint g j < breakpoint g (j + 1) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [breakpoint_zero]
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · rw [show 2 * 0 + 1 = 2 * 0 + 1 from rfl, breakpoint_last]
        norm_num
      · rw [breakpoint_odd hg]
        exact neg_one_lt_centre_sub_radius ⟨0, hg⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      have hm : m < g := by omega
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, breakpoint_even hm]
      rcases eq_or_lt_of_le (show m + 1 ≤ g by omega) with rfl | hm'
      · rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, breakpoint_last]
        exact centre_add_radius_lt_one ⟨m, hm⟩
      · rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, breakpoint_odd hm']
        have hg : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
        simp only [centre, radius]
        push_cast
        field_simp
        linarith
  · have hi : i < g := by omega
    rw [breakpoint_odd hi, show 2 * i + 1 + 1 = 2 * i + 2 by omega, breakpoint_even hi]
    have hr : 0 < radius g := radius_pos ⟨i, hi⟩
    linarith

theorem breakpoint_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * g + 1) :
    breakpoint g i ≤ breakpoint g j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (ih (by omega)).trans (breakpoint_lt_succ (by omega)).le

theorem breakpoint_lt {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * g + 1) :
    breakpoint g i < breakpoint g j :=
  (breakpoint_lt_succ (by omega)).trans_le (breakpoint_le hij hj)

theorem breakpoint_mem {j : ℕ} (hj : j ≤ 2 * g + 1) :
    -1 ≤ breakpoint g j ∧ breakpoint g j ≤ 1 :=
  ⟨breakpoint_zero g ▸ breakpoint_le j.zero_le hj, breakpoint_last g ▸ breakpoint_le hj le_rfl⟩

/-- A point over one hole is over no other. -/
theorem sq_lt_sq_of_near {i j : Fin g} (hij : i ≠ j) {x : ℝ}
    (h : (x - centre g i) ^ 2 ≤ radius g ^ 2) : radius g ^ 2 < (x - centre g j) ^ 2 := by
  have h1 : hole g i x 0 ≤ 0 := by rw [hole_eq]; linarith
  have h2 := hole_pos_of_hole_nonpos hij h1
  rw [hole_eq] at h2
  linarith

theorem innerArc_of_near (i : Fin g) {x : ℝ} (h : (x - centre g i) ^ 2 ≤ radius g ^ 2) :
    innerArc g x = Real.sqrt (radius g ^ 2 - (x - centre g i) ^ 2) :=
  Finset.sum_eq_single i
    (fun j _ hji => Real.sqrt_eq_zero_of_nonpos (by linarith [sq_lt_sq_of_near hji.symm h]))
    (fun hi => absurd (Finset.mem_univ i) hi)

theorem innerArc_of_far {x : ℝ} (h : ∀ i : Fin g, radius g ^ 2 ≤ (x - centre g i) ^ 2) :
    innerArc g x = 0 :=
  Finset.sum_eq_zero fun i _ => Real.sqrt_eq_zero_of_nonpos (by linarith [h i])

theorem innerArc_nonneg (g : ℕ) (x : ℝ) : 0 ≤ innerArc g x :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Points over a hole are inside the open interval `(-1, 1)`. -/
theorem sq_lt_one_of_near (i : Fin g) {x : ℝ} (h : (x - centre g i) ^ 2 ≤ radius g ^ 2) :
    x ^ 2 < 1 := by
  have h1 : hole g i x 0 ≤ 0 := by rw [hole_eq]; linarith
  have h2 := disc_pos_of_hole_nonpos h1
  linarith

theorem innerArc_lt_outerArc {x : ℝ} (hx : x ^ 2 < 1) : innerArc g x < outerArc x := by
  rw [outerArc, Real.lt_sqrt (innerArc_nonneg g x)]
  by_cases hn : ∃ i : Fin g, (x - centre g i) ^ 2 ≤ radius g ^ 2
  · obtain ⟨i, hi⟩ := hn
    have h1 : hole g i x (innerArc g x) ≤ 0 := by
      rw [hole_eq, innerArc_of_near i hi, Real.sq_sqrt (by linarith)]
      linarith
    linarith [disc_pos_of_hole_nonpos h1]
  · push Not at hn
    rw [innerArc_of_far fun i => (hn i).le]
    linarith

theorem innerArc_of_sq_eq_one {x : ℝ} (hx : x ^ 2 = 1) : innerArc g x = 0 :=
  innerArc_of_far fun i => le_of_not_ge fun h => (sq_lt_one_of_near i h).ne hx

theorem outerArc_of_sq_eq_one {x : ℝ} (hx : x ^ 2 = 1) : outerArc x = 0 := by
  simp [outerArc, hx]

theorem innerArc_le_outerArc {x : ℝ} (hx : x ^ 2 ≤ 1) : innerArc g x ≤ outerArc x := by
  rcases hx.lt_or_eq with h | h
  · exact (innerArc_lt_outerArc h).le
  · rw [innerArc_of_sq_eq_one h, outerArc_of_sq_eq_one h]

/-- Above the lower arc means outside every open hole. -/
theorem forall_hole_nonneg_iff {x y : ℝ} (hy : 0 ≤ y) :
    (∀ i, 0 ≤ hole g i x y) ↔ innerArc g x ≤ y := by
  constructor
  · intro h
    by_cases hn : ∃ i : Fin g, (x - centre g i) ^ 2 ≤ radius g ^ 2
    · obtain ⟨i, hi⟩ := hn
      rw [innerArc_of_near i hi, Real.sqrt_le_left hy]
      have := h i
      rw [hole_eq] at this
      linarith
    · push Not at hn
      rw [innerArc_of_far fun i => (hn i).le]
      exact hy
  · intro h i
    rw [hole_eq]
    rcases le_total (radius g ^ 2) ((x - centre g i) ^ 2) with h' | h'
    · linarith [sq_nonneg y]
    · rw [innerArc_of_near i h', Real.sqrt_le_left hy] at h
      linarith

/-- The half holed disc is the region between the two arcs. -/
theorem profile_nonneg_iff_between {x y : ℝ} (hy : 0 ≤ y) :
    0 ≤ profile g x y ↔ x ^ 2 ≤ 1 ∧ innerArc g x ≤ y ∧ y ≤ outerArc x := by
  rw [profile_nonneg_iff, forall_hole_nonneg_iff hy]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith [sq_nonneg y], h2, Real.le_sqrt_of_sq_le (by linarith)⟩
  · rintro ⟨h1, h2, h3⟩
    rw [outerArc, Real.le_sqrt hy (by linarith)] at h3
    exact ⟨by linarith, h2⟩

/-- Between the arcs the profile vanishes on the outer arc and on the parts of the lower arc
that lie over holes. -/
theorem profile_eq_zero_iff_between {x y : ℝ} (hy : 0 ≤ y) (hx : x ^ 2 ≤ 1) :
    profile g x y = 0 ↔ y = outerArc x ∨
      y = innerArc g x ∧ ∃ i : Fin g, (x - centre g i) ^ 2 ≤ radius g ^ 2 := by
  rw [profile_eq_zero_iff]
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨?_, ?_⟩
  · rw [outerArc, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]
  · rw [h, outerArc, Real.sq_sqrt (by linarith)]
    ring
  · rintro ⟨i, hi⟩
    rw [hole_eq] at hi
    have hn : (x - centre g i) ^ 2 ≤ radius g ^ 2 := by linarith [sq_nonneg y]
    refine ⟨?_, i, hn⟩
    rw [innerArc_of_near i hn, show radius g ^ 2 - (x - centre g i) ^ 2 = y ^ 2 by linarith,
      Real.sqrt_sq hy]
  · rintro ⟨h, i, hi⟩
    refine ⟨i, ?_⟩
    rw [hole_eq, h, innerArc_of_near i hi, Real.sq_sqrt (by linarith)]
    ring

theorem continuous_innerArc (g : ℕ) : Continuous (innerArc g) :=
  continuous_finsetSum _ fun _ _ => by fun_prop

theorem continuous_outerArc : Continuous outerArc := by
  unfold outerArc
  fun_prop

/-- A point of the straight model triangle goes between the two arcs. -/
theorem cellMap_between {p : ℝ × ℝ} (h0 : 0 ≤ p.2) (h1 : |p.1| + p.2 ≤ 1) :
    p.1 ^ 2 ≤ 1 ∧ innerArc g p.1 ≤ (cellMap g p).2 ∧ (cellMap g p).2 ≤ outerArc p.1 := by
  have hx : |p.1| ≤ 1 := by linarith
  have hx2 : p.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one p.1).2 hx
  have hd : 0 ≤ outerArc p.1 - innerArc g p.1 := sub_nonneg.2 (innerArc_le_outerArc hx2)
  have hw0 : 0 ≤ p.2 / (1 - |p.1|) := div_nonneg h0 (by linarith)
  have hw1 : p.2 / (1 - |p.1|) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  exact ⟨hx2, le_add_of_nonneg_right (mul_nonneg hw0 hd),
    (add_le_add_right (mul_le_of_le_one_left hd hw1) _).trans (by linarith)⟩

theorem abs_fst_lt_one {p : ℝ × ℝ} (h0 : 0 < p.2) (h1 : |p.1| + p.2 ≤ 1) : p.1 ^ 2 < 1 :=
  (sq_lt_one_iff_abs_lt_one p.1).2 (by linarith)

theorem cellMap_eq_inner_iff {p : ℝ × ℝ} (h0 : 0 ≤ p.2) (h1 : |p.1| + p.2 ≤ 1) :
    (cellMap g p).2 = innerArc g p.1 ↔ p.2 = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [cellMap, h]⟩
  by_contra hne
  have hpos : 0 < p.2 := lt_of_le_of_ne h0 (Ne.symm hne)
  have hlt := innerArc_lt_outerArc (g := g) (abs_fst_lt_one hpos h1)
  have : 0 < p.2 / (1 - |p.1|) * (outerArc p.1 - innerArc g p.1) :=
    mul_pos (div_pos hpos (by linarith)) (sub_pos.2 hlt)
  simp only [cellMap] at h
  linarith

theorem cellMap_eq_outer_iff {p : ℝ × ℝ} (h0 : 0 ≤ p.2) (h1 : |p.1| + p.2 ≤ 1) :
    (cellMap g p).2 = outerArc p.1 ↔ |p.1| + p.2 = 1 := by
  rcases eq_or_lt_of_le (show |p.1| ≤ 1 by linarith) with hx | hx
  · have hp : p.2 = 0 := by linarith
    have hx2 : p.1 ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
    simp [cellMap, hp, hx, innerArc_of_sq_eq_one hx2, outerArc_of_sq_eq_one hx2]
  · have hlt := innerArc_lt_outerArc (g := g) ((sq_lt_one_iff_abs_lt_one p.1).2 hx)
    have hd : outerArc p.1 - innerArc g p.1 ≠ 0 := (sub_pos.2 hlt).ne'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : p.2 / (1 - |p.1|) * (outerArc p.1 - innerArc g p.1) =
          1 * (outerArc p.1 - innerArc g p.1) := by
        simp only [cellMap] at h
        linarith
      have h3 := mul_right_cancel₀ hd h2
      rw [div_eq_one_iff_eq (by linarith : (1 - |p.1|) ≠ 0)] at h3
      linarith
    · have h3 : p.2 / (1 - |p.1|) = 1 := by
        rw [div_eq_one_iff_eq (by linarith : (1 - |p.1|) ≠ 0)]; linarith
      simp [cellMap, h3]

theorem cellMap_injOn (g : ℕ) :
    InjOn (cellMap g) {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ 1} := by
  rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ h
  obtain ⟨hx, hy⟩ := Prod.ext_iff.1 h
  simp only [cellMap] at hx hy
  refine Prod.ext hx ?_
  rw [← hx] at hy hq1
  rcases eq_or_lt_of_le (show |p.1| ≤ 1 by linarith) with he | he
  · linarith
  · have hlt := innerArc_lt_outerArc (g := g) ((sq_lt_one_iff_abs_lt_one p.1).2 he)
    have h2 := mul_right_cancel₀ (sub_pos.2 hlt).ne' (add_left_cancel hy)
    exact mul_right_cancel₀ (inv_ne_zero (by linarith : (1 - |p.1|) ≠ 0))
      (by simpa only [div_eq_mul_inv] using h2)

theorem continuousOn_cellMap (g : ℕ) :
    ContinuousOn (cellMap g) {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ 1} := by
  refine continuousOn_fst.prodMk fun p hp => ?_
  have hlo : Continuous fun q : ℝ × ℝ => innerArc g q.1 :=
    (continuous_innerArc g).comp continuous_fst
  have hhi : Continuous fun q : ℝ × ℝ => outerArc q.1 := continuous_outerArc.comp continuous_fst
  rcases eq_or_lt_of_le (show |p.1| ≤ 1 by linarith [hp.1, hp.2]) with he | he
  · have hx : p.1 ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
    have hp2 : p.2 = 0 := by linarith [hp.1, hp.2]
    have hval : (cellMap g p).2 = 0 := by simp [cellMap, hp2, innerArc_of_sq_eq_one hx]
    have h0 := hlo.continuousWithinAt (s := {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ 1}) (x := p)
    have h1 := hhi.continuousWithinAt (s := {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ 1}) (x := p)
    simp only [ContinuousWithinAt, innerArc_of_sq_eq_one hx, outerArc_of_sq_eq_one hx] at h0 h1
    rw [ContinuousWithinAt]
    show Tendsto (fun q => (cellMap g q).2) _ (𝓝 (cellMap g p).2)
    rw [hval]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using (cellMap_between hq.1 hq.2).2.1
    · filter_upwards [self_mem_nhdsWithin] with q hq using (cellMap_between hq.1 hq.2).2.2
  · refine ContinuousAt.continuousWithinAt ?_
    have hne : 1 - |p.1| ≠ 0 := by linarith
    exact hlo.continuousAt.add ((continuousAt_snd.div
      (continuousAt_const.sub continuousAt_fst.abs) hne).mul
        (hhi.continuousAt.sub hlo.continuousAt))

theorem stdSimplex_three_sum (t : stdSimplex ℝ (Fin 3)) : t 0 + t 1 + t 2 = 1 := by
  have := t.2.2
  rw [Fin.sum_univ_three] at this
  exact this

theorem fanPoint_mem {j : ℕ} (hj : j ≤ 2 * g) (t : stdSimplex ℝ (Fin 3)) :
    0 ≤ (fanPoint g j t).2 ∧ |(fanPoint g j t).1| + (fanPoint g j t).2 ≤ 1 := by
  obtain ⟨a0, a1⟩ := breakpoint_mem (g := g) (show j ≤ 2 * g + 1 by omega)
  obtain ⟨b0, b1⟩ := breakpoint_mem (g := g) (show j + 1 ≤ 2 * g + 1 by omega)
  have n0 : 0 ≤ t 0 := t.2.1 0
  have n1 : 0 ≤ t 1 := t.2.1 1
  have h : |(fanPoint g j t).1| ≤ t 0 + t 1 := by
    rw [abs_le]
    simp only [fanPoint]
    constructor <;> nlinarith
  exact ⟨t.2.1 2, by linarith [stdSimplex_three_sum t, show (fanPoint g j t).2 = t 2 from rfl]⟩

theorem fanPoint_injective {j : ℕ} (hj : j ≤ 2 * g) : Function.Injective (fanPoint g j) := by
  intro t t' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [fanPoint] at h1 h2
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  have h0 : (t 0 - t' 0) * (breakpoint g j - breakpoint g (j + 1)) = 0 := by
    have : t 1 = 1 - t 2 - t 0 := by linarith
    have h' : t' 1 = 1 - t 2 - t' 0 := by linarith
    rw [this, h'] at h1
    linarith
  have h00 : t 0 = t' 0 :=
    sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 (breakpoint_lt_succ hj).ne))
  ext a
  fin_cases a
  · exact h00
  · show t 1 = t' 1
    linarith
  · exact h2

theorem fanTriangle_injective {j : ℕ} (hj : j ≤ 2 * g) :
    Function.Injective (fanTriangle g j) := fun t t' h =>
  fanPoint_injective hj (cellMap_injOn g (fanPoint_mem hj t) (fanPoint_mem hj t') h)

theorem continuous_fanTriangle {j : ℕ} (hj : j ≤ 2 * g) : Continuous (fanTriangle g j) := by
  have hc : ∀ a : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) => t a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  exact (continuousOn_cellMap g).comp_continuous
    ((((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).prodMk (hc 2))
    (fanPoint_mem hj)

/-- The triangles lie in the half holed disc. -/
theorem fanTriangle_mem {j : ℕ} (hj : j ≤ 2 * g) (t : stdSimplex ℝ (Fin 3)) :
    0 ≤ (fanTriangle g j t).2 ∧ 0 ≤ profile g (fanTriangle g j t).1 (fanTriangle g j t).2 := by
  obtain ⟨h1, h2, h3⟩ := cellMap_between (g := g) (fanPoint_mem hj t).1 (fanPoint_mem hj t).2
  have h0 : 0 ≤ (fanTriangle g j t).2 := (innerArc_nonneg g _).trans h2
  exact ⟨h0, (profile_nonneg_iff_between h0).2 ⟨h1, h2, h3⟩⟩

/-- An even side lies outside the open holes, and its interior outside the closed ones. -/
theorem gap_side {m : ℕ} (hm : m ≤ g) (i : Fin g) :
    breakpoint g (2 * m + 1) ≤ centre g i - radius g ∨
      centre g i + radius g ≤ breakpoint g (2 * m) := by
  rcases le_or_gt m i with h | h
  · left
    rw [← breakpoint_odd i.2]
    exact breakpoint_le (by omega) (by omega)
  · right
    rw [← breakpoint_even i.2]
    exact breakpoint_le (by omega) (by omega)

theorem radius_sq_le_of_gap {m : ℕ} (hm : m ≤ g) (i : Fin g) {x : ℝ}
    (h0 : breakpoint g (2 * m) ≤ x) (h1 : x ≤ breakpoint g (2 * m + 1)) :
    radius g ^ 2 ≤ (x - centre g i) ^ 2 := by
  have hr : 0 < radius g := radius_pos i
  rcases gap_side hm i with h | h
  · nlinarith
  · nlinarith

theorem fanPoint_bottom {j : ℕ} {t : stdSimplex ℝ (Fin 3)} (ht : t 2 = 0) (hj : j ≤ 2 * g) :
    breakpoint g j ≤ (fanPoint g j t).1 ∧ (fanPoint g j t).1 ≤ breakpoint g (j + 1) ∧
      ((fanPoint g j t).1 = breakpoint g j → t 1 = 0) ∧
      ((fanPoint g j t).1 = breakpoint g (j + 1) → t 0 = 0) := by
  have h0 : t 0 = 1 - t 1 := by linarith [stdSimplex_three_sum t]
  have hlt := breakpoint_lt_succ hj
  have e : (fanPoint g j t).1 =
      breakpoint g j + t 1 * (breakpoint g (j + 1) - breakpoint g j) := by
    simp only [fanPoint, h0]; ring
  have hd : 0 < breakpoint g (j + 1) - breakpoint g j := sub_pos.2 hlt
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [e]
    have n1 : 0 ≤ t 1 := t.2.1 1
    nlinarith
  · rw [e]
    have n0 : 0 ≤ t 0 := t.2.1 0
    nlinarith
  · rw [e] at h
    exact (mul_eq_zero.1 (by linarith : t 1 * (breakpoint g (j + 1) - breakpoint g j) = 0)
      ).resolve_right hd.ne'
  · rw [e] at h
    rw [h0]
    have : (1 - t 1) * (breakpoint g (j + 1) - breakpoint g j) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hd.ne'

theorem fanPoint_outer {j : ℕ} (hj : j ≤ 2 * g) {t : stdSimplex ℝ (Fin 3)}
    (h : |(fanPoint g j t).1| + (fanPoint g j t).2 = 1) :
    (j = 0 ∧ t 1 = 0) ∨ (j = 2 * g ∧ t 0 = 0) ∨ (t 0 = 0 ∧ t 1 = 0) := by
  have hs := stdSimplex_three_sum t
  simp only [fanPoint] at h
  have n0 : 0 ≤ t 0 := t.2.1 0
  have n1 : 0 ≤ t 1 := t.2.1 1
  obtain ⟨a0, a1⟩ := breakpoint_mem (g := g) (show j ≤ 2 * g + 1 by omega)
  obtain ⟨b0, b1⟩ := breakpoint_mem (g := g) (show j + 1 ≤ 2 * g + 1 by omega)
  rcases abs_choice (t 0 * breakpoint g j + t 1 * breakpoint g (j + 1)) with e | e
  · rw [e] at h
    have ha : breakpoint g j < 1 := (breakpoint_lt_succ hj).trans_le b1
    have z0 : t 0 * (1 - breakpoint g j) = 0 := le_antisymm
      (by nlinarith) (mul_nonneg n0 (by linarith))
    have e0 : t 0 = 0 := (mul_eq_zero.1 z0).resolve_right (by linarith)
    rcases eq_or_lt_of_le hj with hj' | hj'
    · exact Or.inr (Or.inl ⟨hj', e0⟩)
    · have hb : breakpoint g (j + 1) < 1 :=
        breakpoint_last g ▸ breakpoint_lt (by omega) le_rfl
      exact Or.inr (Or.inr ⟨e0, by nlinarith⟩)
  · rw [e] at h
    have hb : -1 < breakpoint g (j + 1) := a0.trans_lt (breakpoint_lt_succ hj)
    have z1 : t 1 * (1 + breakpoint g (j + 1)) = 0 := le_antisymm
      (by nlinarith) (mul_nonneg n1 (by linarith))
    have e1 : t 1 = 0 := (mul_eq_zero.1 z1).resolve_right (by linarith)
    rcases Nat.eq_zero_or_pos j with hj' | hj'
    · exact Or.inl ⟨hj', e1⟩
    · have ha : -1 < breakpoint g j :=
        breakpoint_zero g ▸ breakpoint_lt hj' (by omega)
      exact Or.inr (Or.inr ⟨by nlinarith, e1⟩)

/-- The sides on the axis are the bottom sides of even number. -/
theorem snd_fanTriangle_eq_zero {j : ℕ} (hj : j ≤ 2 * g) (t : stdSimplex ℝ (Fin 3))
    (h : (fanTriangle g j t).2 = 0) :
    (Even j ∧ t 2 = 0) ∨ ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨hm0, hm1⟩ := fanPoint_mem hj t
  obtain ⟨-, hl, -⟩ := cellMap_between (g := g) hm0 hm1
  have hin : innerArc g (fanPoint g j t).1 = 0 :=
    le_antisymm (h ▸ hl) (innerArc_nonneg g _)
  have h2 : t 2 = 0 :=
    (cellMap_eq_inner_iff (g := g) hm0 hm1).1 (by rw [hin]; exact h)
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨even_two_mul i, h2⟩
  · right
    have hi : i < g := by omega
    obtain ⟨c0, c1, d0, d1⟩ := fanPoint_bottom (j := 2 * i + 1) h2 hj
    rw [breakpoint_odd hi] at c0 d0
    rw [show 2 * i + 1 + 1 = 2 * i + 2 by omega, breakpoint_even hi] at c1 d1
    have hn : ((fanPoint g (2 * i + 1) t).1 - centre g i) ^ 2 ≤ radius g ^ 2 := by nlinarith
    rw [innerArc_of_near ⟨i, hi⟩ hn, Real.sqrt_eq_zero'] at hin
    have : ((fanPoint g (2 * i + 1) t).1 - (centre g i - radius g)) *
        ((fanPoint g (2 * i + 1) t).1 - (centre g i + radius g)) = 0 := by
      simp only at hin
      nlinarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact ⟨1, 2, by decide, d0 (sub_eq_zero.1 h'), h2⟩
    · exact ⟨0, 2, by decide, d1 (sub_eq_zero.1 h'), h2⟩

/-- The bottom side of even number is on the axis. -/
theorem snd_fanTriangle_of_even {j : ℕ} (hj : j ≤ 2 * g) (he : Even j)
    (t : stdSimplex ℝ (Fin 3)) (ht : t 2 = 0) : (fanTriangle g j t).2 = 0 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨c0, c1, -, -⟩ := fanPoint_bottom ht hj
  have h := (cellMap_eq_inner_iff (g := g) (fanPoint_mem hj t).1 (fanPoint_mem hj t).2).2 ht
  refine h.trans (innerArc_of_far fun i => radius_sq_le_of_gap (m := m) (by omega) i ?_ ?_)
  · rwa [two_mul]
  · rwa [two_mul]

/-- The sides on the circles: the bottom sides of odd number and the two outermost sides. -/
theorem profile_fanTriangle_eq_zero {j : ℕ} (hj : j ≤ 2 * g) (t : stdSimplex ℝ (Fin 3))
    (h : profile g (fanTriangle g j t).1 (fanTriangle g j t).2 = 0) :
    (Odd j ∧ t 2 = 0) ∨ (j = 0 ∧ t 1 = 0) ∨ (j = 2 * g ∧ t 0 = 0) ∨
      ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨hm0, hm1⟩ := fanPoint_mem hj t
  obtain ⟨hx, hl, -⟩ := cellMap_between (g := g) hm0 hm1
  rcases (profile_eq_zero_iff_between ((innerArc_nonneg g _).trans hl) hx).1 h with
    he | ⟨he, i, hn⟩
  · rcases fanPoint_outer hj ((cellMap_eq_outer_iff hm0 hm1).1 he) with h' | h' | ⟨h0, h1⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr ⟨0, 1, by decide, h0, h1⟩))
  · have h2 : t 2 = 0 := (cellMap_eq_inner_iff hm0 hm1).1 he
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · refine Or.inr (Or.inr (Or.inr ?_))
      obtain ⟨c0, c1, d0, d1⟩ := fanPoint_bottom h2 hj
      have hr : 0 < radius g := radius_pos i
      rcases gap_side (m := m) (by omega) i with hs | hs
      · refine ⟨0, 2, by decide, d1 (le_antisymm c1 ?_), h2⟩
        nlinarith
      · refine ⟨1, 2, by decide, d0 (le_antisymm ?_ c0), h2⟩
        nlinarith
    · exact Or.inl ⟨odd_two_mul_add_one m, h2⟩

theorem profile_fanTriangle_of_side {j : ℕ} (hj : j ≤ 2 * g) (t : stdSimplex ℝ (Fin 3))
    (h : (Odd j ∧ t 2 = 0) ∨ (j = 0 ∧ t 1 = 0) ∨ (j = 2 * g ∧ t 0 = 0)) :
    profile g (fanTriangle g j t).1 (fanTriangle g j t).2 = 0 := by
  obtain ⟨hm0, hm1⟩ := fanPoint_mem hj t
  obtain ⟨hx, hl, -⟩ := cellMap_between (g := g) hm0 hm1
  refine (profile_eq_zero_iff_between ((innerArc_nonneg g _).trans hl) hx).2 ?_
  have hs := stdSimplex_three_sum t
  rcases h with ⟨⟨i, rfl⟩, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h0⟩
  · have hi : i < g := by omega
    obtain ⟨c0, c1, -, -⟩ := fanPoint_bottom (j := 2 * i + 1) h2 hj
    rw [breakpoint_odd hi] at c0
    rw [show 2 * i + 1 + 1 = 2 * i + 2 by omega, breakpoint_even hi] at c1
    exact Or.inr ⟨(cellMap_eq_inner_iff hm0 hm1).2 h2, ⟨i, hi⟩, by nlinarith⟩
  · refine Or.inl ((cellMap_eq_outer_iff hm0 hm1).2 ?_)
    simp only [fanPoint, h1, breakpoint_zero, mul_neg, mul_one, zero_mul, add_zero, abs_neg]
    rw [abs_of_nonneg (show 0 ≤ t 0 from t.2.1 0)]
    linarith
  · refine Or.inl ((cellMap_eq_outer_iff hm0 hm1).2 ?_)
    simp only [fanPoint, h0, breakpoint_last, mul_one, zero_mul, zero_add]
    rw [abs_of_nonneg (show 0 ≤ t 1 from t.2.1 1)]
    linarith

/-- Neighbouring triangles share a side, any others only a vertex. -/
theorem fanTriangle_meet_of_lt {j k : ℕ} (hjk : j < k) (hk : k ≤ 2 * g)
    {t t' : stdSimplex ℝ (Fin 3)} (h : fanTriangle g j t = fanTriangle g k t') :
    (t 0 = 0 ∧ t 1 = 0 ∧ t' 0 = 0 ∧ t' 1 = 0) ∨ (k = j + 1 ∧ t 0 = 0 ∧ t' 1 = 0) := by
  have hj : j ≤ 2 * g := by omega
  have he := cellMap_injOn g (fanPoint_mem hj t) (fanPoint_mem hk t') h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  simp only [fanPoint] at h1 h2
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  have n0 : 0 ≤ t 0 := t.2.1 0
  have n1 : 0 ≤ t 1 := t.2.1 1
  have m0 : 0 ≤ t' 0 := t'.2.1 0
  have m1 : 0 ≤ t' 1 := t'.2.1 1
  have a0 := breakpoint_lt_succ hj
  have b0 := breakpoint_lt_succ hk
  have ab : breakpoint g (j + 1) ≤ breakpoint g k := breakpoint_le hjk (by omega)
  have hsum : t 0 + t 1 = t' 0 + t' 1 := by linarith
  have hbal : t 0 * (breakpoint g (j + 1) - breakpoint g j) +
      t' 1 * (breakpoint g (k + 1) - breakpoint g k) +
      (t 0 + t 1) * (breakpoint g k - breakpoint g (j + 1)) = 0 := by
    linear_combination -h1 + breakpoint g k * hsum
  have p0 : 0 ≤ t 0 * (breakpoint g (j + 1) - breakpoint g j) := mul_nonneg n0 (by linarith)
  have p1 : 0 ≤ t' 1 * (breakpoint g (k + 1) - breakpoint g k) := mul_nonneg m1 (by linarith)
  have p2 : 0 ≤ (t 0 + t 1) * (breakpoint g k - breakpoint g (j + 1)) :=
    mul_nonneg (by linarith) (by linarith)
  have z0 : t 0 * (breakpoint g (j + 1) - breakpoint g j) = 0 := by linarith
  have z1 : t' 1 * (breakpoint g (k + 1) - breakpoint g k) = 0 := by linarith
  have e0 : t 0 = 0 := (mul_eq_zero.1 z0).resolve_right (by linarith)
  have e1 : t' 1 = 0 := (mul_eq_zero.1 z1).resolve_right (by linarith)
  rcases eq_or_lt_of_le (show j + 1 ≤ k from hjk) with rfl | hlt
  · exact Or.inr ⟨rfl, e0, e1⟩
  · left
    have hab : breakpoint g (j + 1) < breakpoint g k := breakpoint_lt hlt (by omega)
    have z2 : t 1 * (breakpoint g k - breakpoint g (j + 1)) = 0 := by
      have : t 1 = t' 0 := by linarith
      rw [e0, e1, ← this] at h1
      linarith
    have e2 : t 1 = 0 := (mul_eq_zero.1 z2).resolve_right (by linarith)
    exact ⟨e0, e2, by linarith, e1⟩

/-- The right side of one triangle is the left side of the next. -/
theorem fanTriangle_side (g j : ℕ) {t t' : stdSimplex ℝ (Fin 3)} (h0 : t 0 = 0) (h1 : t' 1 = 0)
    (h : t 1 = t' 0) (h2 : t 2 = t' 2) : fanTriangle g j t = fanTriangle g (j + 1) t' :=
  congrArg (cellMap g) (Prod.ext (by simp [fanPoint, h0, h1, h]) h2)

/-- The triangles cover the half holed disc. -/
theorem exists_fanTriangle_eq {x y : ℝ} (hy : 0 ≤ y) (h : 0 ≤ profile g x y) :
    ∃ (j : ℕ) (_ : j ≤ 2 * g) (t : stdSimplex ℝ (Fin 3)), fanTriangle g j t = (x, y) := by
  obtain ⟨hx, hl, hu⟩ := (profile_nonneg_iff_between hy).1 h
  have hax : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 hx
  obtain ⟨u, hu0, hu1, hcell⟩ : ∃ u, 0 ≤ u ∧ |x| + u ≤ 1 ∧ cellMap g (x, u) = (x, y) := by
    rcases eq_or_lt_of_le hax with he | he
    · have hx2 : x ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
      rw [innerArc_of_sq_eq_one hx2] at hl
      rw [outerArc_of_sq_eq_one hx2] at hu
      refine ⟨0, le_rfl, by linarith, Prod.ext rfl ?_⟩
      simp only [cellMap, innerArc_of_sq_eq_one hx2, zero_div, zero_mul, add_zero]
      linarith
    · have hlt := innerArc_lt_outerArc (g := g) ((sq_lt_one_iff_abs_lt_one x).2 he)
      have hd : 0 < outerArc x - innerArc g x := sub_pos.2 hlt
      refine ⟨(y - innerArc g x) / (outerArc x - innerArc g x) * (1 - |x|),
        mul_nonneg (div_nonneg (by linarith) hd.le) (by linarith), ?_, Prod.ext rfl ?_⟩
      · have : (y - innerArc g x) / (outerArc x - innerArc g x) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) hd.le
        nlinarith
      · simp only [cellMap]
        rw [mul_div_assoc, div_self (by linarith : (1 - |x|) ≠ 0), mul_one,
          div_mul_cancel₀ _ hd.ne']
        ring
  suffices hfan : ∃ (j : ℕ) (_ : j ≤ 2 * g) (t : stdSimplex ℝ (Fin 3)), fanPoint g j t = (x, u) by
    obtain ⟨j, hj, t, ht⟩ := hfan
    exact ⟨j, hj, t, (congrArg (cellMap g) ht).trans hcell⟩
  have hmk : ∀ (j : ℕ) (b c d : ℝ), 0 ≤ b → 0 ≤ c → 0 ≤ d → b + c + d = 1 →
      b * breakpoint g j + c * breakpoint g (j + 1) = x → d = u →
      ∃ t : stdSimplex ℝ (Fin 3), fanPoint g j t = (x, u) := fun j b c d hb hc hd hsum hxe hde =>
    ⟨⟨![b, c, d], fun a => by fin_cases a <;> assumption, by simp [Fin.sum_univ_three, hsum]⟩,
      Prod.ext hxe hde⟩
  rcases eq_or_lt_of_le (show u ≤ 1 by linarith [abs_nonneg x]) with hu' | hu'
  · refine ⟨0, Nat.zero_le _, hmk 0 0 0 1 le_rfl le_rfl zero_le_one (by ring) ?_ hu'.symm⟩
    have : x = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg x))
    simp [this]
  · have hx' : -1 ≤ x / (1 - u) ∧ x / (1 - u) ≤ 1 := by
      rw [← abs_le, abs_div, abs_of_pos (by linarith : 0 < 1 - u), div_le_one (by linarith)]
      linarith
    obtain ⟨j, hj, hlo, hhi⟩ : ∃ j ≤ 2 * g,
        breakpoint g j ≤ x / (1 - u) ∧ x / (1 - u) ≤ breakpoint g (j + 1) := by
      classical
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
        ((Finset.range (2 * g + 1)).filter fun j => breakpoint g j ≤ x / (1 - u)) id
        ⟨0, by simp [breakpoint_zero, hx'.1]⟩
      simp only [Finset.mem_filter, Finset.mem_range, id] at hj hmax
      refine ⟨j, by omega, hj.2, le_of_not_gt fun hgt => ?_⟩
      by_cases hj' : j + 1 < 2 * g + 1
      · exact Nat.not_succ_le_self j (hmax (j + 1) ⟨hj', hgt.le⟩)
      · rw [show j + 1 = 2 * g + 1 by omega, breakpoint_last] at hgt
        linarith [hx'.2]
    have hlt := breakpoint_lt_succ (g := g) hj
    obtain ⟨s, hs, hs0, hs1⟩ : ∃ s, x / (1 - u) =
        breakpoint g j + s * (breakpoint g (j + 1) - breakpoint g j) ∧ 0 ≤ s ∧ s ≤ 1 :=
      ⟨(x / (1 - u) - breakpoint g j) / (breakpoint g (j + 1) - breakpoint g j),
        by rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne']; ring,
        div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
    refine ⟨j, hj, hmk j ((1 - u) * (1 - s)) ((1 - u) * s) u
      (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hs0) hu0 (by ring) ?_
      rfl⟩
    rw [div_eq_iff (by linarith : (1 - u) ≠ 0)] at hs
    rw [hs]; ring

end Surface.StandardModel
