/-
Periodic domains of the genus one diagram of `L(3, 1)`.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.StatementNotions.LensInvolution.SymmetricAngles

/-!
# Periodic domains of the diagram of `L(3, 1)`

The two circles cut the torus into three squares, and at each of their three crossings one square
has two opposite quarters, the two others one each.  So a periodic domain has twice its multiplicity
on one square as the sum of those on the others.  All three are equal, and a periodic domain that
vanishes at the basepoint is zero.

## Main results

* `StatementNotions.LensInvolution.eq_zero_of_isPeriodicDomain`: there is no other periodic domain.
-/

open scoped Real
open Set Metric HeegaardFloer Manifold3 FloerAnalysis

noncomputable section

namespace StatementNotions.LensInvolution

/-- The coordinates of the plane in which the lines over the two circles are the lines of a square
grid. -/
private def grid : ℂ ≃ₜ ℂ where
  toFun z := ⟨-(z.im + 2 * z.re) / 3, -(2 * z.im + z.re) / 3⟩
  invFun w := ⟨w.im - 2 * w.re, w.re - 2 * w.im⟩
  left_inv z := Complex.ext (by simp; ring) (by simp; ring)
  right_inv w := Complex.ext (by simp; ring) (by simp; ring)
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (-(z.im + 2 * z.re) / 3, -(2 * z.im + z.re) / 3)) (by fun_prop)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun w : ℂ => (w.im - 2 * w.re, w.re - 2 * w.im)) (by fun_prop)

/-- The map of the plane onto the torus in these coordinates. -/
private def cell (w : ℂ) : AngleTorus := AngleTorus.proj (grid w)

private theorem mem_curveA {p : AngleTorus} : p ∈ circleSet curveA ↔ p.1 = p.2 * p.2 := by
  rw [mem_circleSet]
  exact ⟨fun ⟨_, c, hc⟩ => hc ▸ rfl, fun h => ⟨0, p.2, Prod.ext h.symm rfl⟩⟩

private theorem mem_curveB {p : AngleTorus} : p ∈ circleSet curveB ↔ p.2 = p.1 * p.1 := by
  rw [mem_circleSet]
  exact ⟨fun ⟨_, c, hc⟩ => hc ▸ rfl, fun h => ⟨0, p.1, Prod.ext rfl h.symm⟩⟩

private theorem cell_mem_curveA {w : ℂ} : cell w ∈ circleSet curveA ↔ Circle.exp w.im = 1 := by
  rw [mem_curveA]
  show Circle.exp (-(w.im + 2 * w.re) / 3) = Circle.exp (-(2 * w.im + w.re) / 3) *
    Circle.exp (-(2 * w.im + w.re) / 3) ↔ _
  rw [← Circle.exp_add, ← div_eq_one, ← Circle.exp_sub]
  ring_nf

private theorem cell_mem_curveB {w : ℂ} : cell w ∈ circleSet curveB ↔ Circle.exp w.re = 1 := by
  rw [mem_curveB]
  show Circle.exp (-(2 * w.im + w.re) / 3) = Circle.exp (-(w.im + 2 * w.re) / 3) *
    Circle.exp (-(w.im + 2 * w.re) / 3) ↔ _
  rw [← Circle.exp_add, ← div_eq_one, ← Circle.exp_sub]
  ring_nf

/-- The number of a small angle. -/
private theorem exp_eq_one_iff {x : ℝ} (h : |x| < 1) : Circle.exp x = 1 ↔ x = 0 := by
  refine ⟨fun h1 => ?_, fun h0 => by rw [h0, Circle.exp_zero]⟩
  have h2 := Circle.arg_exp (x := x) (by linarith [(abs_lt.1 h).1, Real.pi_gt_three])
    (by linarith [(abs_lt.1 h).2, Real.pi_gt_three])
  rw [h1] at h2
  simpa using h2.symm

/-- The chart of the torus at a vertex of the grid. -/
private def vertexChart (w : ℂ) : OpenPartialHomeomorph AngleTorus ℂ :=
  ((grid.toOpenPartialHomeomorph.trans (AngleTorus.chart (cell w)).symm).restrOpen (ball 0 1)
    isOpen_ball).symm

private theorem vertexChart_symm_apply (w z : ℂ) : (vertexChart w).symm z = cell (w + z) := by
  show AngleTorus.mk (Circle.exp _ * Circle.exp _) (Circle.exp _ * Circle.exp _) =
    AngleTorus.mk (Circle.exp _) (Circle.exp _)
  rw [← Circle.exp_add, ← Circle.exp_add]
  congr 2 <;> simp [grid] <;> ring

private theorem vertexChart_target (w : ℂ) : (vertexChart w).target = ball 0 1 := by
  refine inter_eq_right.2 fun z hz => ⟨trivial, ?_⟩
  have h := mem_ball_zero_iff.1 hz
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt h)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt h)
  have h3 := Real.pi_gt_three
  show (-(z.im + 2 * z.re) / 3 ∈ Ioo (-π) π) ∧ -(2 * z.im + z.re) / 3 ∈ Ioo (-π) π
  constructor <;> constructor <;> linarith

private theorem cell_mem_cornerSet (w : ℂ) {z : ℂ} {j : ZMod 4} (hz : z ∈ sector j) :
    cell (w + z) ∈ cornerSet (CornerChart.onUniv (vertexChart w)) j :=
  ⟨z, hz, (CornerChart.onUniv_symm_apply (vertexChart w) z).trans (vertexChart_symm_apply w z)⟩

private theorem isCrossingChart_vertexChart {w : ℂ} (h1 : Circle.exp w.re = 1)
    (h2 : Circle.exp w.im = 1) : IsCrossingChart univ (circleSet curveA) (circleSet curveB)
      (cell w) (CornerChart.onUniv (vertexChart w)) := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · simp [CornerChart.onUniv, vertexChart_target]
  · rw [CornerChart.onUniv_symm_apply, vertexChart_symm_apply, add_zero]
  · have h := mem_ball_zero_iff.1 hz
    rw [CornerChart.onUniv_symm_apply, vertexChart_symm_apply, cell_mem_curveA, cell_mem_curveB,
      Complex.add_re, Complex.add_im, Circle.exp_add, Circle.exp_add, h1, h2, one_mul, one_mul,
      exp_eq_one_iff ((Complex.abs_im_le_norm z).trans_lt h),
      exp_eq_one_iff ((Complex.abs_re_le_norm z).trans_lt h)]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Points of the plane over one point of the torus. -/
private theorem cell_add (x y : ℝ) (a b : ℤ) :
    cell ⟨x + 2 * π * (b - 2 * a), y + 2 * π * (a - 2 * b)⟩ = cell ⟨x, y⟩ := by
  have h : ∀ (θ : ℝ) (k : ℤ), Circle.exp (θ + k * (2 * π)) = Circle.exp θ := fun θ k => by
    rw [Circle.exp_add, Circle.exp_eq_one.2 ⟨k, rfl⟩, mul_one]
  show AngleTorus.mk
      (Circle.exp (-(y + 2 * π * (a - 2 * b) + 2 * (x + 2 * π * (b - 2 * a))) / 3))
      (Circle.exp (-(2 * (y + 2 * π * (a - 2 * b)) + (x + 2 * π * (b - 2 * a))) / 3)) =
    AngleTorus.mk (Circle.exp (-(y + 2 * x) / 3)) (Circle.exp (-(2 * y + x) / 3))
  rw [← h (-(y + 2 * x) / 3) a, ← h (-(2 * y + x) / 3) b]
  congr 2 <;> ring

private theorem exp_ne_one {x : ℝ} {m : ℤ} (h : x ∈ Ioo (2 * π * m) (2 * π * (m + 1))) :
    Circle.exp x ≠ 1 := fun h1 => by
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 h1
  have h2 : (m : ℝ) < n := by nlinarith [h.1, Real.pi_pos]
  have h3 : (n : ℝ) < m + 1 := by nlinarith [h.2, Real.pi_pos]
  have h4 : m < n := by exact_mod_cast h2
  have h5 : n < m + 1 := by exact_mod_cast h3
  omega

variable {φ : AngleTorus → ℤ}
  (h : IsPeriodicDomain univ (circleSet curveA) (circleSet curveB) {point} φ)

include h in
/-- A periodic domain is constant on a square of the grid. -/
private theorem eq_of_mem_square {m n : ℤ} {x y x' y' : ℝ}
    (hx : x ∈ Ioo (2 * π * n) (2 * π * (n + 1))) (hy : y ∈ Ioo (2 * π * m) (2 * π * (m + 1)))
    (hx' : x' ∈ Ioo (2 * π * n) (2 * π * (n + 1))) (hy' : y' ∈ Ioo (2 * π * m) (2 * π * (m + 1))) :
    φ (cell ⟨x, y⟩) = φ (cell ⟨x', y'⟩) := by
  let c : ℝ × ℝ → AngleTorus := fun p => cell ⟨p.1, p.2⟩
  let Q := Ioo (2 * π * n) (2 * π * (n + 1)) ×ˢ Ioo (2 * π * m) (2 * π * (m + 1))
  have hQ : c '' Q ⊆ univ \ (circleSet curveA ∪ circleSet curveB) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨trivial, ?_⟩
    rintro (h1 | h1)
    · exact exp_ne_one hw.2 (cell_mem_curveA.1 h1)
    · exact exp_ne_one hw.1 (cell_mem_curveB.1 h1)
  have hc : IsPreconnected (c '' Q) := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (AngleTorus.continuous_proj.comp
      (grid.continuous.comp Complex.equivRealProdCLM.symm.continuous)).continuousOn
  have h1 : cell ⟨x', y'⟩ ∈ c '' Q := ⟨(x', y'), ⟨hx', hy'⟩, rfl⟩
  exact h.1 _ (hQ h1) _ (hc.subset_connectedComponentIn h1 hQ ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

include h in
/-- The condition at a crossing. -/
private theorem two_mul_eq (m : ℤ) : 2 * φ (cell ⟨π, 2 * π * m + π⟩) =
    φ (cell ⟨π, 2 * π * (m + 1 : ℤ) + π⟩) + φ (cell ⟨π, 2 * π * (m - 1 : ℤ) + π⟩) := by
  have hw : Circle.exp (2 * π * m) = 1 := Circle.exp_eq_one.2 ⟨m, by ring⟩
  have hc := isCrossingChart_vertexChart (w := ⟨0, 2 * π * m⟩) Circle.exp_zero hw
  have hn : ∀ a b : ℝ, |a| = 1 / 4 → |b| = 1 / 4 → ‖(⟨a, b⟩ : ℂ)‖ < 1 := fun a b ha hb => by
    have h1 : ‖(⟨a, b⟩ : ℂ)‖ ≤ |a| + |b| := Complex.norm_le_abs_re_add_abs_im _
    linarith
  let z : ZMod 4 → ℂ := ![⟨1 / 4, 1 / 4⟩, ⟨-1 / 4, 1 / 4⟩, ⟨-1 / 4, -1 / 4⟩, ⟨1 / 4, -1 / 4⟩]
  have hz : ∀ j, z j ∈ sector j := fun j => by
    fin_cases j <;> refine ⟨hn _ _ (by norm_num) (by norm_num), ?_, ?_⟩ <;>
      norm_num [z, pow_succ, ZMod.val]
  have hq : ∀ j, cell (⟨0, 2 * π * m⟩ + z j) ∈
      cornerSet (CornerChart.onUniv (vertexChart ⟨0, 2 * π * m⟩)) j :=
    fun j => cell_mem_cornerSet _ (hz j)
  have h4 : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  have key := h.2.2 _ ⟨cell_mem_curveA.2 hw, cell_mem_curveB.2 Circle.exp_zero⟩ _ hc _ hq
  rw [h4, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] at key
  have hπ := Real.pi_gt_three
  have hs : ∀ k : ℤ, cell ⟨-π, 2 * π * k + π⟩ = cell ⟨π, 2 * π * (k + 1 : ℤ) + π⟩ := fun k => by
    rw [← cell_add (-π) _ (-1) (-1)]
    exact congrArg cell (Complex.ext (by push_cast; ring) (by push_cast; ring))
  have e0 : φ (cell (⟨0, 2 * π * m⟩ + z 0)) = φ (cell ⟨π, 2 * π * m + π⟩) :=
    eq_of_mem_square h (n := 0) (m := m) (x := 0 + 1 / 4) (y := 2 * π * m + 1 / 4)
      ⟨by norm_num, by norm_num; linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by linarith, by linarith⟩
  have e1 : φ (cell (⟨0, 2 * π * m⟩ + z 1)) = φ (cell ⟨-π, 2 * π * m + π⟩) :=
    eq_of_mem_square h (n := -1) (m := m) (x := 0 + -1 / 4) (y := 2 * π * m + 1 / 4)
      ⟨by norm_num; linarith, by norm_num⟩ ⟨by linarith, by linarith⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by linarith, by linarith⟩
  have e2 : φ (cell (⟨0, 2 * π * m⟩ + z 2)) = φ (cell ⟨-π, 2 * π * (m - 1 : ℤ) + π⟩) :=
    eq_of_mem_square h (n := -1) (m := m - 1) (x := 0 + -1 / 4) (y := 2 * π * m + -1 / 4)
      ⟨by norm_num; linarith, by norm_num⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by linarith, by linarith⟩
  have e3 : φ (cell (⟨0, 2 * π * m⟩ + z 3)) = φ (cell ⟨π, 2 * π * (m - 1 : ℤ) + π⟩) :=
    eq_of_mem_square h (n := 0) (m := m - 1) (x := 0 + 1 / 4) (y := 2 * π * m + -1 / 4)
      ⟨by norm_num, by norm_num; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by linarith, by linarith⟩
  rw [e0, e1, e2, e3, hs, hs, sub_add_cancel] at key
  linarith

include h in
/-- A periodic domain vanishes on the squares of one column. -/
private theorem column_eq_zero (m : ℤ) : φ (cell ⟨π, 2 * π * m + π⟩) = 0 := by
  have hper : ∀ k : ℤ, φ (cell ⟨π, 2 * π * (k + 3 : ℤ) + π⟩) = φ (cell ⟨π, 2 * π * k + π⟩) :=
    fun k => by
      rw [← cell_add π (2 * π * k + π) (-1) (-2)]
      exact congrArg (fun w => φ (cell w)) (Complex.ext (by push_cast; ring) (by push_cast; ring))
  have hs : ∀ k : ℤ, φ (cell ⟨π, 2 * π * (k + 1 : ℤ) + π⟩) = φ (cell ⟨π, 2 * π * k + π⟩) :=
    fun k => by
      have h1 := two_mul_eq h (k + 1)
      have h2 := two_mul_eq h (k + 2)
      rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at h1
      rw [show k + 2 - 1 = k + 1 by ring, add_assoc, show (2 : ℤ) + 1 = 3 by rfl, hper] at h2
      linarith
  have h0 : φ (cell ⟨π, 2 * π * (0 : ℤ) + π⟩) = 0 := h.2.1 _ (Prod.ext
    (show Circle.exp (-(2 * π * (0 : ℤ) + π + 2 * π) / 3) = Circle.exp π by
      rw [← Circle.exp_sub_two_pi π]; congr 1; push_cast; ring)
    (show Circle.exp (-(2 * (2 * π * (0 : ℤ) + π) + π) / 3) = Circle.exp π by
      rw [← Circle.exp_sub_two_pi π]; congr 1; push_cast; ring))
  induction m with
  | zero => exact h0
  | succ k ih => exact (hs k).trans ih
  | pred k ih => exact (hs _).symm.trans (by rw [sub_add_cancel]; exact ih)

include h in
/-- **A periodic domain of the diagram that vanishes at the basepoint is zero.** -/
theorem eq_zero_of_isPeriodicDomain {y : AngleTorus}
    (hy : y ∉ circleSet curveA ∪ circleSet curveB) : φ y = 0 := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective y.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective y.2
  obtain ⟨w, hw⟩ := grid.surjective ⟨a, b⟩
  obtain rfl : cell w = y := by
    rw [cell, hw]
    exact Prod.ext ha hb
  have hsq : ∀ x : ℝ, Circle.exp x ≠ 1 → ∃ n : ℤ, x ∈ Ioo (2 * π * n) (2 * π * (n + 1)) := by
    intro x hx
    have h2 := Real.two_pi_pos
    refine ⟨⌊x / (2 * π)⌋, ?_, ?_⟩
    · refine lt_of_le_of_ne ?_ fun h1 => hx (Circle.exp_eq_one.2 ⟨_, h1.symm.trans (mul_comm _ _)⟩)
      rw [mul_comm]
      exact (le_div_iff₀ h2).1 (Int.floor_le _)
    · rw [mul_comm]
      exact (div_lt_iff₀ h2).1 (Int.lt_floor_add_one _)
  obtain ⟨n, hn⟩ := hsq w.re fun h1 => hy (Or.inr (cell_mem_curveB.2 h1))
  obtain ⟨m, hm⟩ := hsq w.im fun h1 => hy (Or.inl (cell_mem_curveA.2 h1))
  have hπ := Real.pi_pos
  refine (eq_of_mem_square h hn hm (x' := 2 * π * n + π) (y' := 2 * π * m + π)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).trans ?_
  rw [← column_eq_zero h (m - n), ← cell_add π _ (-n) (-n)]
  exact congrArg (fun w => φ (cell w)) (Complex.ext (by push_cast; ring) (by push_cast; ring))

end StatementNotions.LensInvolution
