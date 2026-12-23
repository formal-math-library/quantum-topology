import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedTriangles

/-!
# Folding two triangles along an edge

Two Whitney triangles with the same edge between their first two vertices differ by a disc at the
third vertex, namely the two triangles glued along that edge.

The glued triangles are the values of a map of the plane, which folds it along the real line onto
the disc.  Two triangles in the plane between the same two graphs are homotopic, and this map takes
their homotopy to that of the theorem.

## Main results

* `RefinedNotions.SignedNaturality.Folding.homotopicWith_of_graphs`: triangles in the plane.
* `RefinedNotions.SignedNaturality.exists_eq_spliceThird`: triangles with a common edge.
-/

open Complex Metric Set HeegaardFloer FloerAnalysis

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace Folding

/-! ### A retraction onto the disc -/

/-- A point with both coordinates cut off at the disc lies in it, and on the circle if it was not
between the two halves of the circle. -/
theorem sq_clamp_add_sq_clamp (s t : ℝ) :
    max (-√(1 - t ^ 2)) (min s √(1 - t ^ 2)) ^ 2 + max (-1) (min t 1) ^ 2 ≤ 1 ∧
      (1 - t ^ 2 ≤ s ^ 2 →
        1 ≤ max (-√(1 - t ^ 2)) (min s √(1 - t ^ 2)) ^ 2 + max (-1) (min t 1) ^ 2) := by
  have h0 := Real.sqrt_nonneg (1 - t ^ 2)
  rcases le_total (t ^ 2) 1 with h | h
  · obtain ⟨h2, h3⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h)
    have h1 := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by linarith)
    rw [min_eq_left h3, max_eq_right h2]
    refine ⟨?_, fun hs => ?_⟩
    · have := sq_le_sq.2 ((abs_le.2 ⟨le_max_left (-√(1 - t ^ 2)) (min s √(1 - t ^ 2)),
        max_le (by linarith) (min_le_right _ _)⟩).trans (le_abs_self _))
      linarith
    · have h4 : √(1 - t ^ 2) ≤ |s| := Real.sqrt_le_left (abs_nonneg s) |>.2 (by rwa [sq_abs])
      rcases le_total 0 s with h5 | h5
      · rw [abs_of_nonneg h5] at h4
        rw [min_eq_right h4, max_eq_right (by linarith)]
        linarith
      · rw [abs_of_nonpos h5] at h4
        rw [max_eq_left ((min_le_left _ _).trans (by linarith)), neg_sq]
        linarith
  · have h1 := Real.sqrt_eq_zero_of_nonpos (show 1 - t ^ 2 ≤ 0 by linarith)
    have h2 : max (-1) (min t 1) ^ 2 = 1 := by
      rcases le_total 0 t with h3 | h3
      · rw [min_eq_right (by nlinarith), max_eq_right (by norm_num), one_pow]
      · rw [max_eq_left ((min_le_left _ _).trans (by nlinarith))]
        norm_num
    have h3 : max (-√(1 - t ^ 2)) (min s √(1 - t ^ 2)) = 0 := by
      rw [h1, neg_zero]
      exact max_eq_left (min_le_right _ _)
    rw [h2, h3]
    norm_num

/-- The retraction of the plane onto the closed disc along the horizontal lines that meet it. -/
def discClamp : C(ℂ, closedBall (0 : ℂ) 1) :=
  ⟨fun w => ⟨(max (-√(1 - w.im ^ 2)) (min w.re √(1 - w.im ^ 2)) : ℝ) +
      (max (-1) (min w.im 1) : ℝ) * I, by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      normSq_add_mul_I]
    exact (sq_clamp_add_sq_clamp w.re w.im).1⟩, by fun_prop⟩

/-- The coordinates of the retraction. -/
theorem discClamp_re_im (w : ℂ) :
    (discClamp w : ℂ).re = max (-√(1 - w.im ^ 2)) (min w.re √(1 - w.im ^ 2)) ∧
      (discClamp w : ℂ).im = max (-1) (min w.im 1) := by
  simp [discClamp]

/-- The retraction fixes the disc. -/
theorem discClamp_coe (z : closedBall (0 : ℂ) 1) : discClamp z = z := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have h := normSq_apply (z : ℂ)
  rw [normSq_eq_norm_sq] at h
  have h1 : (z : ℂ).re ^ 2 ≤ 1 - (z : ℂ).im ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  obtain ⟨h2, h3⟩ := abs_le.1 (Real.abs_le_sqrt h1)
  obtain ⟨h4, h5⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1
    (show (z : ℂ).im ^ 2 ≤ 1 by nlinarith [sq_nonneg (z : ℂ).re]))
  obtain ⟨e1, e2⟩ := discClamp_re_im z
  exact Subtype.ext (Complex.ext (e1.trans (by rw [min_eq_left h3, max_eq_right h2]))
    (e2.trans (by rw [min_eq_left h5, max_eq_right h4])))

/-- Points on the lines through the disc that are not inside it go to the circle. -/
theorem norm_discClamp {w : ℂ} (h : 1 - w.im ^ 2 ≤ w.re ^ 2) : ‖(discClamp w : ℂ)‖ = 1 := by
  obtain ⟨e1, e2⟩ := discClamp_re_im w
  refine (mem_closedBall_zero_iff.1 (discClamp w).2).antisymm ?_
  rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply, ← sq, ← sq, e1, e2]
  exact (sq_clamp_add_sq_clamp w.re w.im).2 h

/-- The retraction keeps the four quadrants. -/
theorem discClamp_sign (w : ℂ) : (0 ≤ w.re → 0 ≤ (discClamp w : ℂ).re) ∧
    (w.re ≤ 0 → (discClamp w : ℂ).re ≤ 0) ∧ (0 ≤ w.im → 0 ≤ (discClamp w : ℂ).im) ∧
      (w.im ≤ 0 → (discClamp w : ℂ).im ≤ 0) := by
  obtain ⟨e1, e2⟩ := discClamp_re_im w
  have h0 := Real.sqrt_nonneg (1 - w.im ^ 2)
  rw [e1, e2]
  exact ⟨fun h => le_max_of_le_right (le_min h h0),
    fun h => max_le (neg_nonpos.2 h0) ((min_le_left _ _).trans h),
    fun h => le_max_of_le_right (le_min h zero_le_one),
    fun h => max_le (by norm_num) ((min_le_left _ _).trans h)⟩

/-- Points far above the disc go to its top. -/
theorem discClamp_mul_I {t : ℝ} (ht : 1 ≤ t) : (discClamp (t * I) : ℂ) = I := by
  obtain ⟨e1, e2⟩ := discClamp_re_im (t * I)
  rw [re_ofReal_mul, I_re, mul_zero, im_ofReal_mul, I_im, mul_one,
    Real.sqrt_eq_zero_of_nonpos (by nlinarith), neg_zero, min_self, max_self] at e1
  rw [im_ofReal_mul, I_im, mul_one, min_eq_right ht, max_eq_right (by norm_num)] at e2
  exact Complex.ext (e1.trans I_re.symm) (e2.trans I_im.symm)

/-! ### Triangles between two graphs -/

section Graphs

variable {b c : ℝ → ℝ} {x y v : ℂ} {f g : C(closedBall (0 : ℂ) 1, ℂ)}

/-- The deviation of a function from being affine between the heights of two maps. -/
def bend (b : ℝ → ℝ) (f g : C(closedBall (0 : ℂ) 1, ℂ)) (p : unitInterval × closedBall (0 : ℂ) 1) :
    ℝ :=
  b ((1 - p.1) * (f p.2).im + p.1 * (g p.2).im) - ((1 - p.1) * b (f p.2).im + p.1 * b (g p.2).im)

/-- It vanishes where the heights agree. -/
theorem bend_eq_zero {z : closedBall (0 : ℂ) 1} (h : (f z).im = (g z).im) (t : unitInterval) :
    bend b f g (t, z) = 0 := by
  simp only [bend, h]
  rw [← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul, sub_self]

/-- **Triangles in the plane** whose first and last edges lie on the two sides of a region between
two graphs, and whose middle edge lies on the real line, are homotopic. -/
theorem homotopicWith_of_graphs (hb : Continuous b) (hc : Continuous c)
    (hf : IsWhitneyTriangle {w | b w.im ≤ w.re} {w | w.im = 0} {w | w.re ≤ c w.im} x y v f)
    (hg : IsWhitneyTriangle {w | b w.im ≤ w.re} {w | w.im = 0} {w | w.re ≤ c w.im} x y v g) :
    f.HomotopicWith g
      (IsWhitneyTriangle {w | b w.im ≤ w.re} {w | w.im = 0} {w | w.re ≤ c w.im} x y v) := by
  let π₁ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := discClamp.comp
    ⟨fun z => (max (z : ℂ).re 0 : ℝ) + ((z : ℂ).im + 2 * max (-(z : ℂ).re) 0 : ℝ) * I, by fun_prop⟩
  let π₂ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := discClamp.comp
    ⟨fun z => (min (z : ℂ).re 0 : ℝ) + (|(z : ℂ).im| + 2 * max (z : ℂ).re 0 : ℝ) * I, by fun_prop⟩
  have hbend : ∀ {b : ℝ → ℝ}, Continuous b → Continuous (bend b f g) := fun hb => by
    unfold bend
    fun_prop
  have hbb := hbend hb
  have hcc := hbend hc
  have hA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      π₁ z = z ∧ (π₂ z : ℂ) = I := fun z hz hr => by
    have h := normSq_apply (z : ℂ)
    rw [normSq_eq_norm_sq, hz, ← abs_mul_abs_self (z : ℂ).im] at h
    simp only [π₁, π₂, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [max_eq_left hr, max_eq_right (by linarith), min_eq_right hr, mul_zero, add_zero, re_add_im,
      ofReal_zero, zero_add]
    exact ⟨discClamp_coe z, discClamp_mul_I (by nlinarith [abs_nonneg (z : ℂ).im])⟩
  have hC : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
      (π₁ z : ℂ) = I ∧ π₂ z = z := fun z hz hr hi => by
    have h := normSq_apply (z : ℂ)
    rw [normSq_eq_norm_sq, hz] at h
    simp only [π₁, π₂, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [max_eq_right hr, max_eq_left (by linarith), min_eq_left hr, mul_zero, add_zero,
      abs_of_nonneg hi, re_add_im, ofReal_zero, zero_add]
    exact ⟨discClamp_mul_I (by nlinarith), discClamp_coe z⟩
  have hI : ∀ {b : ℝ → ℝ} {q : closedBall (0 : ℂ) 1} (t : unitInterval), (q : ℂ) = I →
      bend b f g (t, q) = 0 := fun t hq =>
    bend_eq_zero (by rw [hf.2.2.1 _ hq, hg.2.2.1 _ hq]) t
  let F : C(unitInterval × closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun p => (1 - p.1 : ℝ) * f p.2 + (p.1 : ℝ) * g p.2 +
      (bend b f g (p.1, π₁ p.2) + bend c f g (p.1, π₂ p.2) : ℝ), by fun_prop⟩
  have hF : ∀ (t : unitInterval) {z : closedBall (0 : ℂ) 1} {w : ℂ}, f z = w → g z = w →
      bend b f g (t, π₁ z) = 0 → bend c f g (t, π₂ z) = 0 → F (t, z) = w := by
    intro t z w h₁ h₂ h₃ h₄
    simp only [F, ContinuousMap.coe_mk, h₁, h₂, h₃, h₄]
    push_cast
    ring
  have him : ∀ t z, (F (t, z)).im = (1 - t) * (f z).im + t * (g z).im := fun t z => by
    simp [F]
  have hre : ∀ t z, (F (t, z)).re = (1 - t) * (f z).re + t * (g z).re +
      (bend b f g (t, π₁ z) + bend c f g (t, π₂ z)) := fun t z => by
    simp [F]
  refine ⟨{ toContinuousMap := F, map_zero_left := fun z => ?_, map_one_left := fun z => ?_,
            prop' := fun t => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_,
              fun z hz hr hi => ?_, fun z hz hr hi => ?_⟩ }⟩
  · simp [F, bend]
  · simp [F, bend]
  · obtain ⟨h₁, h₂⟩ := hA z (by rw [hz, norm_neg, norm_I]) (by simp [hz])
    exact hF t (hf.1 z hz) (hg.1 z hz)
      (h₁.symm ▸ bend_eq_zero (by rw [hf.1 z hz, hg.1 z hz]) t) (hI t h₂)
  · obtain ⟨h₁, h₂⟩ := hC z (by rw [hz, norm_neg, norm_one]) (by simp [hz]) (by simp [hz])
    exact hF t (hf.2.1 z hz) (hg.2.1 z hz) (hI t h₁)
      (h₂.symm ▸ bend_eq_zero (by rw [hf.2.1 z hz, hg.2.1 z hz]) t)
  · obtain ⟨h₁, h₂⟩ := hA z (by rw [hz, norm_I]) (by simp [hz])
    exact hF t (hf.2.2.1 z hz) (hg.2.2.1 z hz) (h₁.symm ▸ hI t hz) (hI t h₂)
  · obtain ⟨h₁, h₂⟩ := hA z hz hr
    have h₃ := mul_le_mul_of_nonneg_left (hf.2.2.2.1 z hz hr) (sub_nonneg.2 t.2.2)
    have h₄ := mul_le_mul_of_nonneg_left (hg.2.2.2.1 z hz hr) t.2.1
    change b (F (t, z)).im ≤ (F (t, z)).re
    rw [hre, him, h₁, hI t h₂, bend]
    linarith
  · change (F (t, z)).im = 0
    rw [him, show (f z).im = 0 from hf.2.2.2.2.1 z hz hr hi,
      show (g z).im = 0 from hg.2.2.2.2.1 z hz hr hi, mul_zero, mul_zero, add_zero]
  · obtain ⟨h₁, h₂⟩ := hC z hz hr hi
    have h₃ := mul_le_mul_of_nonneg_left (hf.2.2.2.2.2 z hz hr hi) (sub_nonneg.2 t.2.2)
    have h₄ := mul_le_mul_of_nonneg_left (hg.2.2.2.2.2 z hz hr hi) t.2.1
    change (F (t, z)).re ≤ c (F (t, z)).im
    rw [hre, him, h₂, hI t h₁, bend]
    linarith

end Graphs

/-! ### The fold -/

/-- The depth of the edge between `-1` and `-i` below the real line, with `1` to the right of it. -/
def depth (s : ℝ) : ℝ := √(1 - min s 0 ^ 2)

/-- The map from the plane to the disc that folds it along the real line; this goes to the edge
between `-1` and `-i`. -/
def foldPoint : C(ℂ, closedBall (0 : ℂ) 1) := discClamp.comp
  ⟨fun w => (w.re : ℂ) + (|w.im| - depth w.re : ℝ) * I, by unfold depth; fun_prop⟩

/-- The copy of the disc above the real line, with its edge on the line. -/
def upperDisc : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => ((z : ℂ).re : ℂ) + ((z : ℂ).im + depth (z : ℂ).re : ℝ) * I, by
    unfold depth
    fun_prop⟩

/-- The copy lies above the real line. -/
theorem zero_le_im_upperDisc (z : closedBall (0 : ℂ) 1) : 0 ≤ (upperDisc z).im := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have h := normSq_apply (z : ℂ)
  rw [normSq_eq_norm_sq] at h
  have h1 : |(z : ℂ).im| ≤ depth (z : ℂ).re := Real.abs_le_sqrt (by
    rcases le_total (z : ℂ).re 0 with hr | hr
    · rw [min_eq_left hr]
      nlinarith [norm_nonneg (z : ℂ)]
    · rw [min_eq_right hr]
      nlinarith [norm_nonneg (z : ℂ), sq_nonneg (z : ℂ).re])
  simp only [upperDisc, ContinuousMap.coe_mk, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one,
    zero_add]
  linarith [neg_abs_le (z : ℂ).im]

/-- The fold takes both copies of a point of the disc back to it. -/
theorem foldPoint_upperDisc (z : closedBall (0 : ℂ) 1) :
    foldPoint (upperDisc z) = z ∧ foldPoint (starRingEnd ℂ (upperDisc z)) = z := by
  have h0 := zero_le_im_upperDisc z
  have h1 : (upperDisc z).re = (z : ℂ).re ∧ (upperDisc z).im = (z : ℂ).im + depth (z : ℂ).re := by
    simp [upperDisc]
  have key : ∀ w : ℂ, w.re = (upperDisc z).re → |w.im| = (upperDisc z).im → foldPoint w = z := by
    intro w hr hi
    refine Eq.trans ?_ (discClamp_coe z)
    refine congrArg discClamp ?_
    simp only [ContinuousMap.coe_mk]
    rw [hr, hi, h1.1, h1.2, add_sub_cancel_right, re_add_im]
  exact ⟨key _ rfl (abs_of_nonneg h0),
    key _ (conj_re _) (by rw [conj_im, abs_neg, abs_of_nonneg h0])⟩

/-- The fold takes the real line to the edge between `-1` and `-i`. -/
theorem foldPoint_of_im_eq_zero {w : ℂ} (hw : w.im = 0) :
    ‖(foldPoint w : ℂ)‖ = 1 ∧ (foldPoint w : ℂ).re ≤ 0 ∧ (foldPoint w : ℂ).im ≤ 0 := by
  have h0 : 0 ≤ depth w.re := Real.sqrt_nonneg _
  have h1 : foldPoint w = discClamp ((w.re : ℂ) + (-depth w.re : ℝ) * I) := by
    simp [foldPoint, hw]
  have h2 : 1 - depth w.re ^ 2 ≤ w.re ^ 2 ∧ (0 ≤ w.re → depth w.re = 1) := by
    refine ⟨?_, fun h => by simp [depth, h]⟩
    rcases le_total w.re 0 with hr | hr
    · rw [depth, min_eq_left hr]
      rcases le_total (w.re ^ 2) 1 with h | h
      · rw [Real.sq_sqrt (by linarith)]
        linarith
      · nlinarith [sq_nonneg √(1 - w.re ^ 2)]
    · simp only [depth, min_eq_right hr]
      norm_num
      positivity
  rw [h1]
  refine ⟨norm_discClamp (by simpa using h2.1), ?_, (discClamp_sign _).2.2.2 (by simpa using h0)⟩
  rcases le_total w.re 0 with hr | hr
  · exact (discClamp_sign _).2.1 (by simpa using hr)
  · rw [(discClamp_re_im _).1]
    simp [h2.2 hr, hr]

/-- The fold takes the points outside the two copies of the disc on the right to the right half of
the circle. -/
theorem foldPoint_right {w : ℂ} (hw : √(|w.im| * (2 - |w.im|)) ≤ w.re) :
    ‖(foldPoint w : ℂ)‖ = 1 ∧ 0 ≤ (foldPoint w : ℂ).re := by
  obtain ⟨hr, h⟩ := Real.sqrt_le_iff.1 hw
  have h1 : foldPoint w = discClamp ((w.re : ℂ) + (|w.im| - 1 : ℝ) * I) := by
    simp [foldPoint, depth, hr]
  rw [h1]
  refine ⟨norm_discClamp ?_, (discClamp_sign _).1 (by simpa using hr)⟩
  simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, add_re, ofReal_re,
    re_ofReal_mul, I_re, mul_zero, add_zero]
  linarith

/-- The fold takes the points outside the two copies of the disc on the left to the edge between
`i` and `-1`. -/
theorem foldPoint_left {w : ℂ} (hw : w.re ≤ -√(1 - (w.im / 2) ^ 2)) :
    ‖(foldPoint w : ℂ)‖ = 1 ∧ (foldPoint w : ℂ).re ≤ 0 ∧ 0 ≤ (foldPoint w : ℂ).im := by
  obtain ⟨hr, h⟩ := Real.sqrt_le_iff.1 (le_neg.1 hw)
  replace hr : w.re ≤ 0 := by linarith
  have h1 : depth w.re ≤ |w.im| / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [min_eq_left hr, div_pow, sq_abs]
    nlinarith
  have h2 : 1 - w.re ^ 2 ≤ (|w.im| - depth w.re) ^ 2 := by
    have := (Real.sqrt_le_iff (x := 1 - min w.re 0 ^ 2) (y := |w.im| - depth w.re)).1
      (by linarith [show √(1 - min w.re 0 ^ 2) = depth w.re from rfl])
    rw [min_eq_left hr] at this
    exact this.2
  refine ⟨norm_discClamp ?_, (discClamp_sign _).2.1 ?_, (discClamp_sign _).2.2.1 ?_⟩ <;>
    simp only [ContinuousMap.coe_mk, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add,
      add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  · linarith
  · exact hr
  · linarith [abs_nonneg w.im]

/-- The part of the plane to the right of the two copies of the disc. -/
abbrev rightSide : Set ℂ := {w | √(|w.im| * (2 - |w.im|)) ≤ w.re}

/-- The part of the plane to the left of the two copies of the disc. -/
abbrev leftSide : Set ℂ := {w | w.re ≤ -√(1 - (w.im / 2) ^ 2)}

/-- The upper copy of the disc is a triangle between the two sides. -/
theorem isWhitneyTriangle_upperDisc :
    IsWhitneyTriangle rightSide {w | w.im = 0} leftSide 0 (-1) (2 * I) upperDisc := by
  have hre : ∀ z, (upperDisc z).re = (z : ℂ).re := by simp [upperDisc]
  have him : ∀ z, (upperDisc z).im = (z : ℂ).im + depth (z : ℂ).re := by simp [upperDisc]
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_,
    fun z hz hr hi => ?_, fun z hz hr hi => ?_⟩
  · exact Complex.ext (by simp [hre, hz]) (by simp [him, hz, depth])
  · exact Complex.ext (by simp [hre, hz]) (by simp [him, hz, depth])
  · exact Complex.ext (by simp [hre, hz]) (by simp [him, hz, depth]; norm_num)
  all_goals
    have h := normSq_apply (z : ℂ)
    rw [normSq_eq_norm_sq, hz] at h
  · have h1 := abs_le.1 ((abs_im_le_norm (z : ℂ)).trans hz.le)
    refine Real.sqrt_le_iff.2 ⟨by rwa [hre], ?_⟩
    rw [hre, him, depth, min_eq_right hr, abs_of_nonneg (by simp; linarith)]
    norm_num
    linarith
  · change (upperDisc z).im = 0
    rw [him, depth, min_eq_left hr, show 1 - (z : ℂ).re ^ 2 = (-(z : ℂ).im) ^ 2 by linarith,
      Real.sqrt_sq (by linarith), add_neg_cancel]
  · change (upperDisc z).re ≤ -√(1 - ((upperDisc z).im / 2) ^ 2)
    rw [hre, him, depth, min_eq_left hr, show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith,
      Real.sqrt_sq hi, add_self_div_two, show 1 - (z : ℂ).im ^ 2 = (-(z : ℂ).re) ^ 2 by linarith,
      Real.sqrt_sq (by linarith), neg_neg]

/-- So is the lower copy, its mirror image. -/
theorem isWhitneyTriangle_conj_upperDisc :
    IsWhitneyTriangle rightSide {w | w.im = 0} leftSide 0 (-1) (-(2 * I))
      (ContinuousMap.comp ⟨starRingEnd ℂ, continuous_conj⟩ upperDisc) := by
  refine isWhitneyTriangle_comp _ (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) ?_ ?_ ?_
    isWhitneyTriangle_upperDisc
  · simpa using hw
  · simpa using hw
  · simpa [neg_div] using hw
  · simp
  · simp
  · simp [map_ofNat]

/-- The disc of radius two is a bigon between the two sides. -/
theorem isWhitneyDisk_two_mul :
    IsWhitneyDisk rightSide leftSide (-(2 * I)) (2 * I)
      (⟨fun z => 2 * (z : ℂ), by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) := by
  refine ⟨fun z hz => by simp [hz], fun z hz => by simp [hz], fun z hz hr => ?_, fun z hz hr => ?_⟩
  all_goals
    have h := normSq_apply (z : ℂ)
    rw [normSq_eq_norm_sq, hz] at h
  · have h1 := (abs_im_le_norm (z : ℂ)).trans hz.le
    refine Real.sqrt_le_iff.2 ⟨by simpa using hr, ?_⟩
    rw [← abs_mul_abs_self (z : ℂ).im] at h
    simp only [ContinuousMap.coe_mk, mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, add_zero,
      sub_zero, abs_mul, Nat.abs_ofNat]
    nlinarith [abs_nonneg (z : ℂ).im]
  · change (2 * (z : ℂ)).re ≤ -√(1 - ((2 * (z : ℂ)).im / 2) ^ 2)
    simp only [mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, add_zero, sub_zero]
    rw [mul_div_cancel_left₀ _ two_ne_zero, show 1 - (z : ℂ).im ^ 2 = (-(z : ℂ).re) ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]
    linarith

end Folding

open Folding

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X} {x y v v' : X}
  {u u' : C(closedBall (0 : ℂ) 1, X)}

/-- **Folding.**  Two triangles with the same edge between their first two vertices differ by a disc
at the third vertex. -/
theorem exists_eq_spliceThird (hu : IsWhitneyTriangle Ta Tb Tc x y v u)
    (hu' : IsWhitneyTriangle Ta Tb Tc x y v' u') (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → u' z = u z) :
    ∃ φ : WhitneyClass Ta Tc v v', (Quot.mk _ ⟨u', hu'⟩ : TriangleClass Ta Tb Tc x y v') =
      spliceThird (Quot.mk _ ⟨u, hu⟩) φ := by
  -- the two triangles glued along the edge, as a map of the plane
  let K : C(ℂ, X) := ⟨fun w => if 0 ≤ w.im then u' (foldPoint w) else u (foldPoint w),
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_im fun w hw =>
      have ⟨h₁, h₂, h₃⟩ := foldPoint_of_im_eq_zero hw.symm
      h _ h₁ h₂ h₃⟩
  have hK : ∀ w, K w = u' (foldPoint w) ∨ K w = u (foldPoint w) := fun w => by
    by_cases hw : 0 ≤ w.im
    · exact .inl (if_pos hw)
    · exact .inr (if_neg hw)
  have hK' : ∀ w, w.im ≤ 0 → K w = u (foldPoint w) := fun w hw => by
    rcases hw.eq_or_lt with hw | hw
    · have ⟨h₁, h₂, h₃⟩ := foldPoint_of_im_eq_zero hw
      exact (if_pos hw.ge).trans (h _ h₁ h₂ h₃)
    · exact if_neg hw.not_ge
  let l : C(closedBall (0 : ℂ) 1, ℂ) :=
    ContinuousMap.comp ⟨starRingEnd ℂ, continuous_conj⟩ upperDisc
  have hKu' : ∀ z, K (upperDisc z) = u' z := fun z =>
    (if_pos (zero_le_im_upperDisc z)).trans (congrArg u' (foldPoint_upperDisc z).1)
  have hKu : ∀ z, K (l z) = u z := fun z =>
    (hK' _ ((conj_im _).trans_le (neg_nonpos.2 (zero_le_im_upperDisc z)))).trans
      (congrArg u (foldPoint_upperDisc z).2)
  have ha : MapsTo K rightSide Ta := fun w hw => by
    obtain ⟨h₁, h₂⟩ := foldPoint_right hw
    rcases hK w with e | e <;> rw [e]
    exacts [hu'.2.2.2.1 _ h₁ h₂, hu.2.2.2.1 _ h₁ h₂]
  have hb : MapsTo K {w | w.im = 0} Tb := fun w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := foldPoint_of_im_eq_zero hw
    rw [hK' w hw.le]
    exact hu.2.2.2.2.1 _ h₁ h₂ h₃
  have hc : MapsTo K leftSide Tc := fun w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := foldPoint_left hw
    rcases hK w with e | e <;> rw [e]
    exacts [hu'.2.2.2.2.2 _ h₁ h₂ h₃, hu.2.2.2.2.2 _ h₁ h₂ h₃]
  have hp : -I ∈ closedBall (0 : ℂ) 1 ∧ (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 ∧
      I ∈ closedBall (0 : ℂ) 1 := by simp
  have hx : K 0 = x := by
    rw [← isWhitneyTriangle_upperDisc.1 ⟨_, hp.1⟩ rfl, hKu']
    exact hu'.1 _ rfl
  have hy : K (-1) = y := by
    rw [← isWhitneyTriangle_upperDisc.2.1 ⟨_, hp.2.1⟩ rfl, hKu']
    exact hu'.2.1 _ rfl
  have hv' : K (2 * I) = v' := by
    rw [← isWhitneyTriangle_upperDisc.2.2.1 ⟨_, hp.2.2⟩ rfl, hKu']
    exact hu'.2.2.1 _ rfl
  have hv : K (-(2 * I)) = v := by
    rw [← isWhitneyTriangle_conj_upperDisc.2.2.1 ⟨_, hp.2.2⟩ rfl]
    exact (hKu _).trans (hu.2.2.1 _ rfl)
  let d : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => 2 * (z : ℂ), by fun_prop⟩
  obtain ⟨hd₁, hd₂, hd₃, hd₄⟩ := isWhitneyDisk_two_mul
  have hφ : IsWhitneyDisk Ta Tc v v' (K.comp d) :=
    ⟨fun z hz => (congrArg K (hd₁ z hz)).trans hv, fun z hz => (congrArg K (hd₂ z hz)).trans hv',
      fun z hz hr => ha (hd₃ z hz hr), fun z hz hr => hc (hd₄ z hz hr)⟩
  have N := isOutgoingNeck_standard
  have hn : l N.pinch.node₁ = d N.pinch.node₂ :=
    N.fits_third.eq_node (boundaryIn_triangleBoundary.2 isWhitneyTriangle_conj_upperDisc)
      (boundaryIn_discBoundary.2 isWhitneyDisk_two_mul)
  have hn' : u N.pinch.node₁ = K.comp d N.pinch.node₂ := (hKu _).symm.trans (congrArg K hn)
  refine ⟨Quot.mk _ ⟨K.comp d, hφ⟩, ?_⟩
  rw [spliceThird_eq N hu hφ hn']
  have H := homotopicWith_comp_triangle K ha hb hc hx hy hv' (homotopicWith_of_graphs
    (b := fun t => √(|t| * (2 - |t|))) (c := fun t => -√(1 - (t / 2) ^ 2)) (by fun_prop)
    (by fun_prop) isWhitneyTriangle_upperDisc
    (N.isWhitneyTriangle_third isWhitneyTriangle_conj_upperDisc isWhitneyDisk_two_mul hn))
  have e₁ : K.comp upperDisc = u' := ContinuousMap.ext hKu'
  have e₂ : K.comp (N.pinch.splice l d hn) = N.pinch.splice u (K.comp d) hn' := by
    ext z
    by_cases hz : z ∈ N.pinch.lower
    · rw [Pinch.splice_of_mem_lower hz]
      exact (congrArg K (Pinch.splice_of_mem_lower hz)).trans (hKu _)
    · rw [Pinch.splice_of_mem_upper (N.pinch.mem_upper_of_notMem hz)]
      exact congrArg K (Pinch.splice_of_mem_upper (N.pinch.mem_upper_of_notMem hz))
  rw [e₁, e₂] at H
  exact Quot.sound H

end RefinedNotions.SignedNaturality
