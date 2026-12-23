/-
A map of space that contracts a box around the unit square to its centre.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Contracting a box around the unit square

`RibbonGraphB.shrinkMap η a lam mu` moves a point `(x, y, z)` towards the line `x = y = 1 / 2`.
Where `y` is in `[-a, 1 + a]`, `x` in `[0, 1]` and `z` small, both distances to `1 / 2` are
multiplied by `L = lam + (1 - lam) * w`, the weight `w` being `0` on `[0, 1]` and growing to `1`
at the distance `a`; the first one is also multiplied by `mu`. The map is the identity outside a
box, it carries boxes into themselves, for `lam, mu ∈ (0, 1]` it is a bijection that keeps the
orientation, and at `lam = 0` it collapses the square to its centre.

## Main definitions

* `RibbonGraphB.outsideWeight`: a weight vanishing on a neighbourhood of `[0, 1]`.
* `RibbonGraphB.innerWeight`: a weight equal to `1` near `0`, supported in a given interval.
* `RibbonGraphB.shrinkBox`, `RibbonGraphB.shrinkMap`.
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The weight which is `0` on `[-d, 1 + d]` and `1` from the distance `w` beyond it. -/
def outsideWeight (d w y : ℝ) : ℝ :=
  smoothTransition ((-y - d) / w) + smoothTransition ((y - 1 - d) / w)

/-- The weight which is `1` where `2 * z ^ 2 ≤ η ^ 2` and `0` where `η ^ 2 ≤ z ^ 2`. -/
def innerWeight (η z : ℝ) : ℝ :=
  1 - smoothTransition (2 * (z / η) ^ 2 - 1)

/-- The outside weight is smooth. -/
theorem contDiff_outsideWeight (d w : ℝ) : ContDiff ℝ ∞ (outsideWeight d w) :=
  (smoothTransition.contDiff.comp (by fun_prop)).add (smoothTransition.contDiff.comp (by fun_prop))

/-- The inner weight is smooth. -/
theorem contDiff_innerWeight (η : ℝ) : ContDiff ℝ ∞ (innerWeight η) :=
  contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))

variable {d w η a : ℝ}

/-- The outside weight vanishes near `[0, 1]`. -/
theorem outsideWeight_eq_zero (hw : 0 < w) {y : ℝ} (h : y ∈ Icc (-d) (1 + d)) :
    outsideWeight d w y = 0 := by
  unfold outsideWeight
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [h.1]) hw.le),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) hw.le),
    add_zero]

/-- The outside weight is `1` away from `[0, 1]`. -/
theorem outsideWeight_eq_one (hw : 0 < w) (hd : 0 ≤ d) {y : ℝ}
    (h : y ∉ Ioo (-(d + w)) (1 + (d + w))) : outsideWeight d w y = 1 := by
  unfold outsideWeight
  rcases not_and_or.1 h with h' | h'
  · rw [smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith [not_lt.1 h'])),
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h']) hw.le), add_zero]
  · rw [smoothTransition.one_of_one_le (x := (y - 1 - d) / w)
        ((one_le_div hw).2 (by linarith [not_lt.1 h'])),
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h']) hw.le), zero_add]

/-- The outside weight takes its values in `[0, 1]`. -/
theorem outsideWeight_mem_Icc (hw : 0 < w) (hd : 0 ≤ d) (y : ℝ) :
    outsideWeight d w y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), ?_⟩
  unfold outsideWeight
  rcases le_total y (1 / 2) with h | h
  · rw [smoothTransition.zero_of_nonpos (x := (y - 1 - d) / w)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), add_zero]
    exact smoothTransition.le_one _
  · rw [smoothTransition.zero_of_nonpos (x := (-y - d) / w)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), zero_add]
    exact smoothTransition.le_one _

/-- The outside weight is positive outside `[-d, 1 + d]`. -/
theorem outsideWeight_pos (hw : 0 < w) {y : ℝ} (h : y ∉ Icc (-d) (1 + d)) :
    0 < outsideWeight d w y := by
  rcases not_and_or.1 h with h' | h'
  · exact add_pos_of_pos_of_nonneg
      (smoothTransition.pos_of_pos (div_pos (by linarith [not_le.1 h']) hw))
      (smoothTransition.nonneg _)
  · exact add_pos_of_nonneg_of_pos (smoothTransition.nonneg _)
      (smoothTransition.pos_of_pos (div_pos (by linarith [not_le.1 h']) hw))

/-- The weight does not decrease away from `1 / 2`. -/
theorem mul_deriv_outsideWeight_nonneg (hw : 0 < w) (hd : 0 ≤ d) (y : ℝ) :
    0 ≤ (y - 1 / 2) * deriv (outsideWeight d w) y := by
  have hm : Monotone (fun y => smoothTransition ((y - 1 - d) / w)) := fun x y hxy =>
    smoothTransition.monotone (by gcongr)
  have hn : Antitone (fun y => smoothTransition ((-y - d) / w)) := fun x y hxy =>
    smoothTransition.monotone (by gcongr)
  have hdm : DifferentiableAt ℝ (fun y => smoothTransition ((y - 1 - d) / w)) y :=
    ((smoothTransition.contDiff (n := 1)).comp (by fun_prop)).differentiable (by simp) y
  have hdn : DifferentiableAt ℝ (fun y => smoothTransition ((-y - d) / w)) y :=
    ((smoothTransition.contDiff (n := 1)).comp (by fun_prop)).differentiable (by simp) y
  have hsplit : deriv (outsideWeight d w) y = deriv (fun y => smoothTransition ((-y - d) / w)) y +
      deriv (fun y => smoothTransition ((y - 1 - d) / w)) y :=
    deriv_fun_add hdn hdm
  rw [hsplit]
  rcases lt_trichotomy y (1 / 2) with h | rfl | h
  · have h0 : deriv (fun y => smoothTransition ((y - 1 - d) / w)) y = 0 := by
      refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const y 0)
      filter_upwards [eventually_lt_nhds h] with z hz
      exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
    rw [h0, add_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hn.deriv_nonpos
  · simp
  · have h0 : deriv (fun y => smoothTransition ((-y - d) / w)) y = 0 := by
      refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const y 0)
      filter_upwards [eventually_gt_nhds h] with z hz
      exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
    rw [h0, zero_add]
    exact mul_nonneg (by linarith) hm.deriv_nonneg

/-- The inner weight takes its values in `[0, 1]`. -/
theorem innerWeight_mem_Icc (η z : ℝ) : innerWeight η z ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- The inner weight is `1` near `0`. -/
theorem innerWeight_eq_one (hη : 0 < η) {z : ℝ} (h : 2 * z ^ 2 ≤ η ^ 2) :
    innerWeight η z = 1 := by
  have : 2 * (z / η) ^ 2 ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]
    exact h
  rw [innerWeight, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The inner weight vanishes outside its interval. -/
theorem innerWeight_eq_zero (hη : 0 < η) {z : ℝ} (h : z ∉ Ioo (-η) η) : innerWeight η z = 0 := by
  have : 1 ≤ (z / η) ^ 2 := by
    rw [div_pow, one_le_div (by positivity)]
    rcases not_and_or.1 h with h' | h' <;> nlinarith [not_lt.1 h']
  rw [innerWeight, smoothTransition.one_of_one_le (by linarith), sub_self]

/-! ### The map -/

/-- The factor that contracts both distances to `1 / 2`. -/
def shrinkFactor (a lam y : ℝ) : ℝ :=
  lam + (1 - lam) * outsideWeight 0 a y

/-- The box of the points with `x ∈ [-η, 1 + η]`, `y ∈ [-b, 1 + b]` and `z ∈ [-η, η]`. -/
def shrinkBox (η b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (-η) (1 + η) ×ˢ Icc (-b) (1 + b) ×ˢ Icc (-η) η

/-- The first coordinate of the contraction. -/
def shrinkFst (η a lam mu : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  1 / 2 + (v.1 - 1 / 2) * (1 - (1 - outsideWeight 0 η v.1) * innerWeight η v.2.2 *
    (1 - (mu + (1 - mu) * outsideWeight a a v.2.1) * shrinkFactor a lam v.2.1))

/-- The second coordinate of the contraction, as a function of the new first coordinate. -/
def shrinkSnd (η a lam : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  1 / 2 + (v.2.1 - 1 / 2) * (1 - (1 - outsideWeight 0 η v.1) * innerWeight η v.2.2 *
    (1 - shrinkFactor a lam v.2.1))

/-- The contraction of space towards the line `x = y = 1 / 2`. -/
def shrinkMap (η a lam mu : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (shrinkFst η a lam mu v, shrinkSnd η a lam (shrinkFst η a lam mu v, v.2), v.2.2)

/-- The contraction is smooth in its parameters and the point together. -/
theorem contDiff_shrinkMap (η a : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => shrinkMap η a p.1.1 p.1.2 p.2) := by
  have hS := fun d w => contDiff_outsideWeight d w
  have hI := contDiff_innerWeight η
  have hX : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => shrinkFst η a p.1.1 p.1.2 p.2) := by
    unfold shrinkFst shrinkFactor
    fun_prop
  have hY : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => shrinkSnd η a q.1 q.2) := by
    unfold shrinkSnd shrinkFactor
    fun_prop
  exact hX.prodMk ((hY.comp ((contDiff_fst.comp contDiff_fst).prodMk
    (hX.prodMk (contDiff_snd.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

/-- At the parameters `1` the contraction is the identity. -/
theorem shrinkMap_one_one (η a : ℝ) (v : ℝ × ℝ × ℝ) : shrinkMap η a 1 1 v = v := by
  simp [shrinkMap, shrinkFst, shrinkSnd, shrinkFactor]

variable (hη : 0 < η) (ha : 0 < a)

include ha in
/-- The contracting factor lies between `lam` and `1`. -/
theorem shrinkFactor_mem_Icc {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    shrinkFactor a lam y ∈ Icc lam 1 := by
  obtain ⟨h1, h2⟩ := outsideWeight_mem_Icc ha le_rfl y
  unfold shrinkFactor
  constructor <;> nlinarith [hl.1, hl.2]

include ha in
/-- The contracting factor is `1` away from the square. -/
theorem shrinkFactor_eq_one {lam y : ℝ} (hy : y ∉ Ioo (-a) (1 + a)) :
    shrinkFactor a lam y = 1 := by
  rw [shrinkFactor, outsideWeight_eq_one ha le_rfl (by simpa using hy)]
  ring

include ha in
/-- The contracting factor does not decrease away from `1 / 2`. -/
theorem mul_deriv_shrinkFactor_nonneg {lam : ℝ} (hl : lam ≤ 1) (y : ℝ) :
    0 ≤ (y - 1 / 2) * deriv (shrinkFactor a lam) y := by
  have : deriv (shrinkFactor a lam) y = (1 - lam) * deriv (outsideWeight 0 a) y := by
    unfold shrinkFactor
    rw [deriv_const_add, deriv_const_mul_field']
  rw [this, mul_left_comm]
  exact mul_nonneg (by linarith) (mul_deriv_outsideWeight_nonneg ha le_rfl y)

/-- Multiplying the distance to the middle of a symmetric interval by a number of `[0, 1]` stays
inside the interval. -/
theorem scale_mem_Icc {b x c : ℝ} (hx : x ∈ Icc (-b) (1 + b)) (hc : c ∈ Icc (0 : ℝ) 1) :
    1 / 2 + (x - 1 / 2) * c ∈ Icc (-b) (1 + b) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hc
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_right h2 h3]

/-- A factor of `[0, 1]` switched on by a weight of `[0, 1]` is in `[0, 1]`. -/
theorem one_sub_mul_mem_Icc {b c : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    1 - b * (1 - c) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hb
  obtain ⟨h3, h4⟩ := hc
  constructor <;> nlinarith

include hη in
/-- The cut-off takes its values in `[0, 1]`. -/
theorem cutoff_mem_Icc (x z : ℝ) :
    (1 - outsideWeight 0 η x) * innerWeight η z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := outsideWeight_mem_Icc hη le_rfl x
  obtain ⟨h3, h4⟩ := innerWeight_mem_Icc η z
  constructor <;> nlinarith

include ha in
/-- The factor of the first coordinate takes its values in `[0, 1]`. -/
theorem fstFactor_mem_Icc {lam mu : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) (hm : mu ∈ Icc (0 : ℝ) 1)
    (y : ℝ) : (mu + (1 - mu) * outsideWeight a a y) * shrinkFactor a lam y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := outsideWeight_mem_Icc ha ha.le y
  obtain ⟨h3, h4⟩ := shrinkFactor_mem_Icc ha hl y
  have h5 : 0 ≤ mu + (1 - mu) * outsideWeight a a y := by nlinarith [hm.1, hm.2]
  have h6 : mu + (1 - mu) * outsideWeight a a y ≤ 1 := by nlinarith [hm.1, hm.2]
  exact ⟨mul_nonneg h5 (hl.1.trans h3), mul_le_one₀ h6 (hl.1.trans h3) h4⟩

include hη ha in
/-- The contraction carries every box around the square into itself. -/
theorem shrinkMap_mem_box {lam mu : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) (hm : mu ∈ Icc (0 : ℝ) 1)
    {b : ℝ} {v : ℝ × ℝ × ℝ} (hv : v ∈ shrinkBox η b) :
    shrinkMap η a lam mu v ∈ shrinkBox η b :=
  ⟨scale_mem_Icc hv.1 (one_sub_mul_mem_Icc (cutoff_mem_Icc hη _ _) (fstFactor_mem_Icc ha hl hm _)),
    scale_mem_Icc hv.2.1 (one_sub_mul_mem_Icc (cutoff_mem_Icc hη _ _)
      (Icc_subset_Icc hl.1 le_rfl (shrinkFactor_mem_Icc ha hl _))), hv.2.2⟩

include hη ha in
/-- The contraction is the identity outside a box. -/
theorem shrinkMap_of_notMem {lam mu : ℝ} {v : ℝ × ℝ × ℝ} (hv : v ∉ shrinkBox η (2 * a)) :
    shrinkMap η a lam mu v = v := by
  obtain ⟨x, y, z⟩ := v
  by_cases hz : z ∈ Ioo (-η) η
  swap
  · simp [shrinkMap, shrinkFst, shrinkSnd, innerWeight_eq_zero hη hz]
  by_cases hx : x ∈ Ioo (-η) (1 + η)
  swap
  · have : outsideWeight 0 η x = 1 := outsideWeight_eq_one hη le_rfl (by simpa using hx)
    simp [shrinkMap, shrinkFst, shrinkSnd, this]
  have hy : y ∉ Icc (-(2 * a)) (1 + 2 * a) := fun hy =>
    hv ⟨Ioo_subset_Icc_self hx, hy, Ioo_subset_Icc_self hz⟩
  have h1 : shrinkFactor a lam y = 1 :=
    shrinkFactor_eq_one ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  have h2 : outsideWeight a a y = 1 :=
    outsideWeight_eq_one ha ha.le fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [shrinkMap, shrinkFst, shrinkSnd, h1, h2]

include hη ha in
/-- Outside the inner box the contraction does not depend on `lam`. -/
theorem shrinkMap_eq_of_notMem {lam mu : ℝ} {v : ℝ × ℝ × ℝ}
    (hv : v ∉ shrinkBox η a) :
    shrinkMap η a lam mu v = shrinkMap η a 1 mu v ∧ shrinkMap η a 1 mu v ∉ shrinkBox η a := by
  obtain ⟨x, y, z⟩ := v
  by_cases hz : z ∈ Icc (-η) η
  swap
  · have h0 : innerWeight η z = 0 :=
      innerWeight_eq_zero hη fun h => hz (Ioo_subset_Icc_self h)
    refine ⟨by simp [shrinkMap, shrinkFst, shrinkSnd, h0], fun h => hz h.2.2⟩
  by_cases hx : x ∈ Icc (-η) (1 + η)
  swap
  · have h0 : outsideWeight 0 η x = 1 :=
      outsideWeight_eq_one hη le_rfl fun h => hx (by simpa using Ioo_subset_Icc_self h)
    refine ⟨by simp [shrinkMap, shrinkFst, shrinkSnd, h0], fun h => hx ?_⟩
    simpa [shrinkMap, shrinkFst, h0] using h.1
  have hy : y ∉ Icc (-a) (1 + a) := fun hy => hv ⟨hx, hy, hz⟩
  have h1 : ∀ l, shrinkFactor a l y = 1 := fun l =>
    shrinkFactor_eq_one ha fun h => hy (Ioo_subset_Icc_self h)
  refine ⟨by simp [shrinkMap, shrinkFst, shrinkSnd, h1], fun h => hy ?_⟩
  simpa [shrinkMap, shrinkSnd, h1] using h.2.1

include hη ha in
/-- The contraction near the square. -/
theorem shrinkMap_of_mem {lam mu : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) (hm : mu ∈ Icc (0 : ℝ) 1)
    {v : ℝ × ℝ × ℝ} (hx : v.1 ∈ Icc (0 : ℝ) 1) (hz : 2 * v.2.2 ^ 2 ≤ η ^ 2) :
    shrinkMap η a lam mu v = (1 / 2 + (v.1 - 1 / 2) *
        ((mu + (1 - mu) * outsideWeight a a v.2.1) * shrinkFactor a lam v.2.1),
      1 / 2 + (v.2.1 - 1 / 2) * shrinkFactor a lam v.2.1, v.2.2) := by
  have e1 : outsideWeight 0 η v.1 = 0 := outsideWeight_eq_zero hη (by simpa using hx)
  have e3 : innerWeight η v.2.2 = 1 := innerWeight_eq_one hη hz
  have hX : shrinkFst η a lam mu v = 1 / 2 + (v.1 - 1 / 2) *
      ((mu + (1 - mu) * outsideWeight a a v.2.1) * shrinkFactor a lam v.2.1) := by
    rw [shrinkFst, e1, e3]
    ring
  have e4 : outsideWeight 0 η (shrinkFst η a lam mu v) = 0 := by
    refine outsideWeight_eq_zero hη ?_
    rw [hX]
    simpa using scale_mem_Icc (b := 0) (by simpa using hx) (fstFactor_mem_Icc ha hl hm v.2.1)
  refine Prod.ext hX (Prod.ext ?_ rfl)
  show shrinkSnd η a lam _ = _
  rw [shrinkSnd, e4, e3]
  ring

/-- A differentiable function with positive derivative which is the identity outside a bounded
interval is a bijection of the line. -/
theorem bijective_of_deriv_pos {g : ℝ → ℝ} (hg : ∀ x, 0 < deriv g x) {r : ℝ}
    (hid : ∀ x, r ≤ |x| → g x = x) : Bijective g := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x =>
    (differentiableAt_of_deriv_ne_zero (hg x).ne').continuousAt
  refine ⟨(strictMono_of_deriv_pos hg).injective, hc.surjective ?_ ?_⟩
  · refine Filter.Tendsto.congr' ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop r] with x hx
    exact (hid x (hx.trans (le_abs_self x))).symm
  · refine Filter.Tendsto.congr' ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_le_atBot (-r)] with x hx
    exact (hid x ((by linarith : r ≤ -x).trans (neg_le_abs x))).symm

include hη in
/-- The first coordinate of the contraction increases. -/
theorem deriv_shrinkFst_pos {lam mu : ℝ} (ha : 0 < a) (hl : lam ∈ Ioc (0 : ℝ) 1)
    (hm : mu ∈ Ioc (0 : ℝ) 1) (u : ℝ × ℝ) (x : ℝ) :
    0 < deriv (fun x => shrinkFst η a lam mu (x, u)) x := by
  set G := (mu + (1 - mu) * outsideWeight a a u.1) * shrinkFactor a lam u.1 with hG
  have hG1 : G ≤ 1 := (fstFactor_mem_Icc ha (Ioc_subset_Icc_self hl) (Ioc_subset_Icc_self hm) _).2
  have hG0 : 0 < G := by
    have h1 := (shrinkFactor_mem_Icc ha (Ioc_subset_Icc_self hl) u.1).1
    have h2 := (outsideWeight_mem_Icc ha ha.le u.1).1
    refine mul_pos ?_ (hl.1.trans_le h1)
    nlinarith [hm.1, hm.2, mul_nonneg (sub_nonneg.2 hm.2) h2]
  set W := outsideWeight 0 η with hW
  have hd : HasDerivAt (fun x => shrinkFst η a lam mu (x, u))
      (1 * (1 - (1 - W x) * innerWeight η u.2 * (1 - G)) +
        (x - 1 / 2) * (-(-deriv W x * innerWeight η u.2 * (1 - G)))) x := by
    have h1 : HasDerivAt W (deriv W x) x :=
      ((contDiff_outsideWeight 0 η).differentiable (by simp) x).hasDerivAt
    exact (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).mul
      ((((h1.const_sub 1).mul_const (innerWeight η u.2)).mul_const (1 - G)).const_sub 1)).const_add
        (1 / 2 : ℝ)
  rw [hd.deriv]
  obtain ⟨h1, h2⟩ := cutoff_mem_Icc hη x u.2
  have h3 := mul_deriv_outsideWeight_nonneg (d := 0) hη le_rfl x
  have h4 := (innerWeight_mem_Icc η u.2).1
  have h5 : 0 ≤ (x - 1 / 2) * deriv W x * innerWeight η u.2 * (1 - G) :=
    mul_nonneg (mul_nonneg h3 h4) (by linarith)
  nlinarith

include hη in
/-- The second coordinate of the contraction increases. -/
theorem deriv_shrinkSnd_pos {lam : ℝ} (ha : 0 < a) (hl : lam ∈ Ioc (0 : ℝ) 1) (x z y : ℝ) :
    0 < deriv (fun y => shrinkSnd η a lam (x, y, z)) y := by
  set c := (1 - outsideWeight 0 η x) * innerWeight η z with hc
  set F := shrinkFactor a lam with hF
  have hd : HasDerivAt (fun y => shrinkSnd η a lam (x, y, z))
      (1 * (1 - c * (1 - F y)) + (y - 1 / 2) * (-(c * -deriv F y))) y := by
    have h1 : HasDerivAt F (deriv F y) y := by
      have : ContDiff ℝ ∞ F := contDiff_const.add
        (contDiff_const.mul (contDiff_outsideWeight 0 a))
      exact (this.differentiable (by simp) y).hasDerivAt
    exact (((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).mul
      (((h1.const_sub 1).const_mul c).const_sub 1)).const_add (1 / 2 : ℝ)
  rw [hd.deriv]
  obtain ⟨h1, h2⟩ := cutoff_mem_Icc hη x z
  obtain ⟨h3, h4⟩ := shrinkFactor_mem_Icc ha (Ioc_subset_Icc_self hl) y
  have h5 : 0 ≤ c * ((y - 1 / 2) * deriv F y) :=
    mul_nonneg h1 (mul_deriv_shrinkFactor_nonneg ha hl.2 y)
  have h6 : lam ≤ F y := h3
  nlinarith [hl.1]

include hη ha in
/-- For positive parameters the contraction is a bijection of space. -/
theorem bijective_shrinkMap {lam mu : ℝ} (hl : lam ∈ Ioc (0 : ℝ) 1) (hm : mu ∈ Ioc (0 : ℝ) 1) :
    Bijective (shrinkMap η a lam mu) := by
  have hr : ∀ x : ℝ, 1 + η + 2 * a ≤ |x| → x ∉ Ioo (-(0 + η)) (1 + (0 + η)) ∧
      x ∉ Ioo (-(a + a)) (1 + (a + a)) ∧ x ∉ Ioo (-a) (1 + a) := by
    intro x hx
    rcases le_abs'.1 hx with h | h <;>
      refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩ <;> linarith [hh.1, hh.2]
  have hX : ∀ u, Bijective fun x => shrinkFst η a lam mu (x, u) := fun u =>
    bijective_of_deriv_pos (deriv_shrinkFst_pos hη ha hl hm u) (r := 1 + η + 2 * a) fun x hx => by
      simp [shrinkFst, outsideWeight_eq_one hη le_rfl (hr x hx).1]
  have hY : ∀ x z, Bijective fun y => shrinkSnd η a lam (x, y, z) := fun x z =>
    bijective_of_deriv_pos (deriv_shrinkSnd_pos hη ha hl x z) (r := 1 + η + 2 * a) fun y hy => by
      simp [shrinkSnd, shrinkFactor_eq_one ha (hr y hy).2.2]
  constructor
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    simp only [shrinkMap, Prod.mk.injEq] at h
    obtain ⟨h1, h2, rfl⟩ := h
    rw [h1] at h2
    obtain rfl := (hY _ _).1 h2
    obtain rfl := (hX _).1 h1
    rfl
  · rintro ⟨X, Y, z⟩
    obtain ⟨y, hy⟩ := (hY X z).2 Y
    obtain ⟨x, hx⟩ := (hX (y, z)).2 X
    refine ⟨(x, y, z), ?_⟩
    simp only [shrinkMap]
    rw [show shrinkFst η a lam mu (x, y, z) = X from hx]
    exact Prod.ext rfl (Prod.ext hy rfl)

include hη ha in
/-- For positive parameters the contraction keeps the orientation of space. -/
theorem det3_fderiv_shrinkMap_pos {lam mu : ℝ} (hl : lam ∈ Ioc (0 : ℝ) 1)
    (hm : mu ∈ Ioc (0 : ℝ) 1) (v : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (shrinkMap η a lam mu) v (1, 0, 0))
      (fderiv ℝ (shrinkMap η a lam mu) v (0, 1, 0))
      (fderiv ℝ (shrinkMap η a lam mu) v (0, 0, 1)) := by
  have hW := fun d w => contDiff_outsideWeight d w
  have hI := contDiff_innerWeight η
  have hXs : ContDiff ℝ ∞ (shrinkFst η a lam mu) := by
    unfold shrinkFst shrinkFactor
    fun_prop
  have hYs : ContDiff ℝ ∞ (shrinkSnd η a lam) := by
    unfold shrinkSnd shrinkFactor
    fun_prop
  have hdX : ∀ p, HasFDerivAt (fun u : ℝ × ℝ × ℝ => (shrinkFst η a lam mu u, u.2))
      ((fderiv ℝ (shrinkFst η a lam mu) p).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    fun p => ((hXs.differentiable (by simp) p).hasFDerivAt).prodMk hasFDerivAt_snd
  have hdY : ∀ p, HasFDerivAt (fun u : ℝ × ℝ × ℝ => (u.1, shrinkSnd η a lam u, u.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((fderiv ℝ (shrinkSnd η a lam) p).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    fun p => hasFDerivAt_fst.prodMk (((hYs.differentiable (by simp) p).hasFDerivAt).prodMk
      (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  have hk : HasFDerivAt (shrinkMap η a lam mu) _ v :=
    HasFDerivAt.comp (f := fun u : ℝ × ℝ × ℝ => (shrinkFst η a lam mu u, u.2)) v
      (hdY (shrinkFst η a lam mu v, v.2)) (hdX v)
  simp only [hk.fderiv, ContinuousLinearMap.comp_apply]
  rw [det3_map]
  have e1 : fderiv ℝ (shrinkFst η a lam mu) v (1, 0, 0) =
      deriv (fun x => shrinkFst η a lam mu (x, v.2)) v.1 := by
    have h1 : HasDerivAt (fun x : ℝ => (x, v.2)) ((1, 0, 0) : ℝ × ℝ × ℝ) v.1 :=
      (hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)
    exact ((hXs.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt v.1 h1).deriv.symm
  have e2 : fderiv ℝ (shrinkSnd η a lam) (shrinkFst η a lam mu v, v.2) (0, 1, 0) =
      deriv (fun y => shrinkSnd η a lam (shrinkFst η a lam mu v, y, v.2.2)) v.2.1 := by
    have h1 : HasDerivAt (fun y : ℝ => (shrinkFst η a lam mu v, y, v.2.2))
        ((0, 1, 0) : ℝ × ℝ × ℝ) v.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id v.2.1).prodMk (hasDerivAt_const _ _))
    exact ((hYs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v.2.1 h1).deriv.symm
  refine mul_pos ?_ ?_
  · have := deriv_shrinkSnd_pos hη ha hl (shrinkFst η a lam mu v) v.2.2 v.2.1
    simpa [det3, e2] using this
  · have := deriv_shrinkFst_pos hη ha hl hm v.2 v.1
    simpa [det3, e1] using this

end RibbonGraphB

end
