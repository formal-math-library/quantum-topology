/-
The regions of a circle of the Clifford torus and its finger.
-/
import Canon.Models.FurtherNotions.GenusOneTriangles.Classes

/-!
# The regions of the longitude and its finger

The longitude `x = π` and the finger `x = π + cos y` bound two bigons and have one region outside
them.

## Main results

* `FurtherNotions.GenusOneTriangles.meetsEveryRegion_finger`: three points that meet every region.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open HeegaardFloer.TorusDisk
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle

noncomputable section

namespace FurtherNotions.GenusOneTriangles

/-- Every angle has a representative in a given period. -/
theorem exists_exp_eq (u : Circle) (a : ℝ) : ∃ θ ∈ Ico a (a + 2 * π), Circle.exp θ = u :=
  ⟨toIcoMod Real.two_pi_pos a (Complex.arg u), toIcoMod_mem_Ico _ _ _, by
    rw [toIcoMod, ← Circle.exp_arg u, Circle.exp_eq_exp]
    exact ⟨-toIcoDiv Real.two_pi_pos a (Complex.arg (u : ℂ)), by simp [sub_eq_add_neg]⟩⟩

/-- Points under a connected set off the lines of the longitude and the finger are in one region. -/
theorem mem_region {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hoff : ∀ p ∈ K, Circle.exp (g p).re ≠ Circle.exp π ∧
      Circle.exp (g p).re ≠ Circle.exp (π + Real.cos (g p).im)) {p q : ℝ × ℝ} (hp : p ∈ K)
    (hq : q ∈ K) : AngleTorus.proj (g q) ∈
      connectedComponentIn (⋃ k, (range ∘ upperCircle) k ∪ (range ∘ finger) k)ᶜ
        (AngleTorus.proj (g p)) := by
  refine (hK.image _ (AngleTorus.continuous_proj.comp hg).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hp) ?_ (mem_image_of_mem _ hq)
  rintro _ ⟨r, hr, rfl⟩ hm
  obtain ⟨j, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := mem_iUnion.1 hm
  · exact (hoff r hr).1 (congrArg (fun p : AngleTorus => p.1) hu).symm
  · obtain rfl : u = Circle.exp (g r).im := congrArg (fun p : AngleTorus => p.2) hu
    refine (hoff r hr).2 ((congrArg (fun p : AngleTorus => p.1) hu).symm.trans ?_)
    show Circle.exp (fingerHeight 1 _) = _
    rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The points of the two bigons. -/
def bigonPoint (p : ℝ × ℝ) : ℂ := ⟨π + p.1 * Real.cos p.2, p.2⟩

/-- The points outside the bigons. -/
def outerPoint (p : ℝ × ℝ) : ℂ :=
  ⟨(1 - p.1) * (π + max 0 (Real.cos p.2)) + p.1 * (3 * π + min 0 (Real.cos p.2)), p.2⟩

theorem continuous_bigonPoint : Continuous bigonPoint := by
  have h : bigonPoint = fun p : ℝ × ℝ =>
      ((π + p.1 * Real.cos p.2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext
    · simp only [bigonPoint, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero]
    · simp only [bigonPoint, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, zero_add]
  rw [h]
  fun_prop

theorem continuous_outerPoint : Continuous outerPoint := by
  have h : outerPoint = fun p : ℝ × ℝ =>
      (((1 - p.1) * (π + max 0 (Real.cos p.2)) + p.1 * (3 * π + min 0 (Real.cos p.2)) : ℝ) : ℂ) +
        (p.2 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext
    · simp only [outerPoint, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero]
    · simp only [outerPoint, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, zero_add]
  rw [h]
  fun_prop

/-- The points of a bigon are off both circles. -/
theorem bigonPoint_off {p : ℝ × ℝ} (h1 : p.1 ∈ Ioo (0 : ℝ) 1) (h2 : Real.cos p.2 ≠ 0) :
    Circle.exp (bigonPoint p).re ≠ Circle.exp π ∧
      Circle.exp (bigonPoint p).re ≠ Circle.exp (π + Real.cos (bigonPoint p).im) := by
  have hπ := Real.pi_gt_three
  have ha := Real.neg_one_le_cos p.2
  have hb := Real.cos_le_one p.2
  have hre : (bigonPoint p).re = π + p.1 * Real.cos p.2 := rfl
  have him : (bigonPoint p).im = p.2 := rfl
  have hlow : -1 ≤ p.1 * Real.cos p.2 := by nlinarith [h1.1, h1.2]
  have hupp : p.1 * Real.cos p.2 ≤ 1 := by nlinarith [h1.1, h1.2]
  rw [hre, him]
  constructor <;> intro e
  · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) e
    exact mul_ne_zero h1.1.ne' h2 (by linarith)
  · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) e
    have h3 : (p.1 - 1) * Real.cos p.2 = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith [h1.2]
    · exact h2 h

/-- The points outside the bigons are off both circles. -/
theorem outerPoint_off {p : ℝ × ℝ} (h1 : p.1 ∈ Ioo (0 : ℝ) 1) :
    Circle.exp (outerPoint p).re ≠ Circle.exp π ∧
      Circle.exp (outerPoint p).re ≠ Circle.exp (π + Real.cos (outerPoint p).im) := by
  have hπ := Real.pi_gt_three
  have ha := Real.neg_one_le_cos p.2
  have hb := Real.cos_le_one p.2
  have him : (outerPoint p).im = p.2 := rfl
  have hA : π + max 0 (Real.cos p.2) < 3 * π + min 0 (Real.cos p.2) := by
    rcases le_total 0 (Real.cos p.2) with h | h
    · rw [max_eq_right h, min_eq_left h]; linarith
    · rw [max_eq_left h, min_eq_right h]; linarith
  have h2 : π + max 0 (Real.cos p.2) < (outerPoint p).re := by
    show _ < (1 - p.1) * _ + p.1 * _
    nlinarith [h1.1, h1.2]
  have h3 : (outerPoint p).re < 3 * π + min 0 (Real.cos p.2) := by
    show (1 - p.1) * _ + p.1 * _ < _
    nlinarith [h1.1, h1.2]
  rw [him]
  constructor <;> intro e <;> rcases le_total 0 (Real.cos p.2) with h | h <;>
    simp only [max_eq_right h, min_eq_left h, max_eq_left h, min_eq_right h] at h2 h3 <;>
    · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) e
      linarith

/-- The basepoint and the two points of the bigons meet every region of the longitude and the
finger. -/
theorem meetsEveryRegion_finger :
    MeetsEveryRegion (range ∘ upperCircle) (range ∘ finger) markedPoints := by
  intro x hx
  have hπ := Real.pi_gt_three
  obtain ⟨X, ⟨hX, hX'⟩, hXu⟩ := exists_exp_eq x.1 π
  obtain ⟨y, ⟨hy, hy'⟩, hyu⟩ := exists_exp_eq x.2 (-(π / 2))
  have hxX : x = AngleTorus.proj ⟨X, y⟩ := Prod.ext hXu.symm hyu.symm
  have h1 : X ≠ π := by
    rintro rfl
    exact hx (mem_iUnion.2 ⟨0, Or.inl ⟨x.2, Prod.ext hXu rfl⟩⟩)
  have h2 : Circle.exp X ≠ Circle.exp (π + Real.cos y) := fun e => by
    refine hx (mem_iUnion.2 ⟨0, Or.inr ⟨x.2, Prod.ext ?_ rfl⟩⟩)
    show Circle.exp (fingerHeight 1 _) = _
    rw [← hyu, fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← e, hXu]
  have hXπ : π < X := lt_of_le_of_ne hX (Ne.symm h1)
  have ha := Real.neg_one_le_cos y
  have hb := Real.cos_le_one y
  have h3 : X ≠ π + Real.cos y := fun e => h2 (by rw [e])
  have h4 : X ≠ 3 * π + Real.cos y := fun e => h2 (by
    rw [e, show 3 * π + Real.cos y = π + Real.cos y + 2 * π by ring, Circle.exp_add _ (2 * π),
      Circle.exp_two_pi, mul_one])
  have houter : π + max 0 (Real.cos y) < X → X < 3 * π + min 0 (Real.cos y) →
      ∃ q ∈ ({point, leftPoint, rightPoint} : Set AngleTorus),
        q ∈ connectedComponentIn (⋃ k, (range ∘ upperCircle) k ∪ (range ∘ finger) k)ᶜ x := by
    intro hl hr
    refine ⟨point, Or.inl rfl, ?_⟩
    have hd : 0 < 3 * π + min 0 (Real.cos y) - (π + max 0 (Real.cos y)) := by linarith
    have e : outerPoint ((X - (π + max 0 (Real.cos y))) /
        (3 * π + min 0 (Real.cos y) - (π + max 0 (Real.cos y))), y) = ⟨X, y⟩ := by
      refine Complex.ext ?_ rfl
      show (1 - _ / _) * _ + _ / _ * _ = X
      linear_combination div_mul_cancel₀ (X - (π + max 0 (Real.cos y))) hd.ne'
    have e' : AngleTorus.proj (outerPoint (1 / 2, -(π / 2))) = point := by
      have : outerPoint (1 / 2, -(π / 2)) = ⟨2 * π, -(π / 2)⟩ := by
        refine Complex.ext ?_ rfl
        show (1 - 1 / 2) * (π + max 0 (Real.cos (-(π / 2)))) +
          1 / 2 * (3 * π + min 0 (Real.cos (-(π / 2)))) = 2 * π
        rw [Real.cos_neg, Real.cos_pi_div_two, max_self, min_self]
        ring
      rw [this]
      exact Prod.ext Circle.exp_two_pi rfl
    rw [hxX, ← e, ← e']
    exact mem_region (K := Ioo (0 : ℝ) 1 ×ˢ univ)
      ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected continuous_outerPoint
      (fun p hp => outerPoint_off hp.1)
      ⟨⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩, trivial⟩
      ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  rcases lt_trichotomy (Real.cos y) 0 with hc | hc | hc
  · by_cases h5 : X < 3 * π + Real.cos y
    · exact houter (by rw [max_eq_left hc.le]; linarith) (by rw [min_eq_right hc.le]; exact h5)
    refine ⟨leftPoint, Or.inr (Or.inl rfl), ?_⟩
    have h6 : 3 * π + Real.cos y < X := lt_of_le_of_ne (not_lt.1 h5) (Ne.symm h4)
    have hy2 : π / 2 < y := by
      by_contra hle
      exact absurd (Real.cos_nonneg_of_mem_Icc ⟨hy, not_lt.1 hle⟩) (not_le.2 hc)
    have h54 : Real.cos (5 * π / 4) < -(1 / 2) := by
      rw [show 5 * π / 4 = π / 4 + π by ring, Real.cos_add_pi, Real.cos_pi_div_four]
      have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have e : AngleTorus.proj (bigonPoint ((X - 3 * π) / Real.cos y, y)) = x := by
      rw [hxX]
      refine Prod.ext ?_ rfl
      show Circle.exp (π + _ / _ * _) = Circle.exp X
      rw [div_mul_cancel₀ _ hc.ne, Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩
    have e' : AngleTorus.proj (bigonPoint (-(1 / 4) / Real.cos (5 * π / 4), 5 * π / 4)) =
        leftPoint := by
      refine Prod.ext ?_ rfl
      show Circle.exp (π + _ / _ * _) = Circle.exp (π - 1 / 4)
      rw [div_mul_cancel₀ _ (by linarith)]
      rfl
    rw [← e, ← e']
    refine mem_region (K := Ioo (0 : ℝ) 1 ×ˢ Ioo (π / 2) (3 * π / 2))
      ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo _ _)).isPreconnected continuous_bigonPoint
      (fun p hp => bigonPoint_off hp.1 (Real.cos_neg_of_pi_div_two_lt_of_lt hp.2.1
        (by linarith [hp.2.2])).ne)
      ⟨⟨div_pos_of_neg_of_neg (by linarith) hc, (div_lt_one_of_neg hc).2 (by linarith)⟩, hy2,
        by show y < _; linarith⟩
      ⟨⟨div_pos_of_neg_of_neg (by norm_num) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩, by show π / 2 < 5 * π / 4; linarith,
        by show 5 * π / 4 < _; linarith⟩
  · exact houter (by rw [hc, max_self]; linarith) (by rw [hc, min_self]; linarith)
  · by_cases h5 : π + Real.cos y < X
    · exact houter (by rw [max_eq_right hc.le]; exact h5) (by rw [min_eq_left hc.le]; linarith)
    refine ⟨rightPoint, Or.inr (Or.inr rfl), ?_⟩
    have h6 : X < π + Real.cos y := lt_of_le_of_ne (not_lt.1 h5) h3
    have hy2 : y < π / 2 := by
      by_contra hle
      exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hle) (by linarith))
        (not_le.2 hc)
    have hy3 : -(π / 2) < y := lt_of_le_of_ne hy fun e => by
      rw [← e, Real.cos_neg, Real.cos_pi_div_two] at hc
      exact lt_irrefl _ hc
    have e : bigonPoint ((X - π) / Real.cos y, y) = ⟨X, y⟩ := by
      refine Complex.ext ?_ rfl
      show π + _ / _ * _ = X
      rw [div_mul_cancel₀ _ hc.ne']
      ring
    have e' : AngleTorus.proj (bigonPoint (1 / 4, 0)) = rightPoint := by
      refine congrArg AngleTorus.proj (Complex.ext ?_ rfl)
      show π + 1 / 4 * Real.cos 0 = π + 1 / 4
      rw [Real.cos_zero, mul_one]
    rw [hxX, ← e, ← e']
    exact mem_region (K := Ioo (0 : ℝ) 1 ×ˢ Ioo (-(π / 2)) (π / 2))
      ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo _ _)).isPreconnected continuous_bigonPoint
      (fun p hp => bigonPoint_off hp.1 (Real.cos_pos_of_mem_Ioo hp.2).ne')
      ⟨⟨div_pos (by linarith) hc, (div_lt_one hc).2 (by linarith)⟩, hy3, hy2⟩
      ⟨⟨by norm_num, by norm_num⟩, by show -(π / 2) < 0; linarith, by show 0 < π / 2; linarith⟩

end FurtherNotions.GenusOneTriangles
end
