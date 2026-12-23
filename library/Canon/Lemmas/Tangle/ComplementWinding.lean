import Canon.Tangle.Complement
import Canon.Lemmas.Topology.WindingHom
import Canon.Lemmas.Tangle.StrandExamples

/-!
# Winding numbers in the complement of a tangle

A continuous function without zeros on the complement of a tangle assigns to every loop the
change of a continuous logarithm along it, a homomorphism from the group of the tangle to the
additive group of complex numbers (`TangleB.phaseHom`).  For a string that is a helix strand, the
function "horizontal position minus the position of the string at the same height"
(`TangleB.helixPhase`) has no zeros on the complement, and the homomorphism `TangleB.helixHom`
counts the turns of a loop around that string.

This file computes the change of the logarithm along the paths from which meridians and
longitudes are built: horizontal segments (`TangleB.logChange_segPoint_level`), rectangles in a
horizontal plane (`TangleB.rectLogChange`), and the band between a string and a parallel curve
(`TangleB.logChange_band`, `TangleB.logChange_longitude_pieces`).
-/

open Set
open scoped Real

namespace Complex

/-- Along a curve that a constant factor `u` moves into the plane slit along the negative real
axis, the change of the logarithm is the difference of the principal values of the logarithm of
`u` times the two ends. -/
theorem logChange_of_mul_mem_slitPlane {γ : unitInterval → ℂ} (hγ : Continuous γ) (u : ℂ)
    (h : ∀ s, u * γ s ∈ slitPlane) : logChange γ = log (u * γ 1) - log (u * γ 0) := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact slitPlane_ne_zero (h 0) (zero_mul _)
  have hc : Continuous fun s => u * γ s := continuous_const.mul hγ
  calc logChange γ = logChange fun s => u⁻¹ * (u * γ s) := by
        congr 1
        funext s
        field_simp
    _ = log (u * γ 1) - log (u * γ 0) := by
        rw [logChange_const_mul (inv_ne_zero hu) hc fun s => slitPlane_ne_zero (h s),
          logChange_of_mem_slitPlane hc h]

/-- The logarithm of `I * w` for `w` in the right half plane. -/
theorem log_I_mul_of_re_pos {w : ℂ} (hw : 0 < w.re) : log (I * w) = log w + π / 2 * I := by
  have h0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have harg : |arg w| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have h1 := abs_lt.1 harg
  have hexp : exp (log w + π / 2 * I) = I * w := by
    rw [exp_add, exp_log h0, exp_pi_div_two_mul_I, mul_comm]
  rw [← hexp, log_exp]
  · simp only [add_im, log_im, mul_im, I_im, I_re]
    have : ((π : ℂ) / 2).re = π / 2 := by simp
    have h2 : ((π : ℂ) / 2).im = 0 := by simp
    rw [this, h2]
    linarith [h1.1, Real.pi_pos]
  · simp only [add_im, log_im, mul_im, I_im, I_re]
    have : ((π : ℂ) / 2).re = π / 2 := by simp
    have h2 : ((π : ℂ) / 2).im = 0 := by simp
    rw [this, h2]
    linarith [h1.2, Real.pi_pos]

end Complex

namespace Complex

/-- Along the straight segment from `a` to `b`, when a constant factor `u` moves both ends into
the right half plane, the change of the logarithm is the difference of the principal values of
the logarithm of `u` times the two ends. -/
theorem logChange_segment {a b u : ℂ} (ha : 0 < (u * a).re) (hb : 0 < (u * b).re) :
    logChange (fun t : unitInterval => (1 - (t : ℂ)) * a + t * b) =
      log (u * b) - log (u * a) := by
  rw [logChange_of_mul_mem_slitPlane (by fun_prop) u]
  · simp
  · intro s
    refine Or.inl ?_
    have e : u * ((1 - (s : ℂ)) * a + s * b) =
        ((1 - (s : ℝ) : ℝ) : ℂ) * (u * a) + ((s : ℝ) : ℂ) * (u * b) := by
      push_cast
      ring
    rw [e, add_re, re_ofReal_mul, re_ofReal_mul]
    have h0 := s.2.1
    have h1 := s.2.2
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; simpa using ha
    · have := mul_pos h hb
      have := mul_nonneg (sub_nonneg.2 h1) ha.le
      linarith

end Complex

namespace TangleB

open unitInterval

variable {n : ℕ}

/-- The horizontal position of a point of space relative to the vertical line over the point
`(b, 0)` of the plane, as a complex number. -/
noncomputable def planePhase (b : ℝ) (q : ℝ × ℝ × ℝ) : ℂ :=
  ((q.1 - b : ℝ) : ℂ) + (q.2.1 : ℂ) * Complex.I

theorem planePhase_re (b : ℝ) (q : ℝ × ℝ × ℝ) : (planePhase b q).re = q.1 - b := by
  simp [planePhase]

theorem planePhase_im (b : ℝ) (q : ℝ × ℝ × ℝ) : (planePhase b q).im = q.2.1 := by
  simp [planePhase]

theorem planePhase_segPoint (b : ℝ) (x y : ℝ × ℝ × ℝ) (t : ℝ) :
    planePhase b (segPoint x y t) = (1 - (t : ℂ)) * planePhase b x + t * planePhase b y := by
  apply Complex.ext
  · simp [planePhase, segPoint]; ring
  · simp [planePhase, segPoint]

/-- The change of the logarithm of a function `φ` along a horizontal segment at a height at
which `φ` is the horizontal position relative to the point `(b, 0)`. -/
theorem logChange_segPoint_level {φ : ℝ × ℝ × ℝ → ℂ} {b z₀ : ℝ}
    (hlev : ∀ q : ℝ × ℝ × ℝ, q.2.2 = z₀ → φ q = planePhase b q) {x y : ℝ × ℝ × ℝ}
    (hx : x.2.2 = z₀) (hy : y.2.2 = z₀) {u : ℂ}
    (hux : 0 < (u * planePhase b x).re) (huy : 0 < (u * planePhase b y).re) :
    Complex.logChange (fun s : I => φ (segPoint x y s)) =
      Complex.log (u * planePhase b y) - Complex.log (u * planePhase b x) := by
  rw [← Complex.logChange_segment hux huy]
  congr 1
  funext s
  rw [hlev _ (by show (1 - (s : ℝ)) * x.2.2 + s * y.2.2 = z₀; rw [hx, hy]; ring),
    planePhase_segPoint]

end TangleB

namespace Complex

section Path

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ x₃ x₄ x₅ : X}

/-- The change of the logarithm along a concatenation of five paths. -/
theorem pathLogChange_trans₅ {φ : X → ℂ} (hφ : Continuous φ) (h0 : ∀ q, φ q ≠ 0)
    (γ₁ : Path x₀ x₁) (γ₂ : Path x₁ x₂) (γ₃ : Path x₂ x₃) (γ₄ : Path x₃ x₄) (γ₅ : Path x₄ x₅) :
    pathLogChange φ (γ₁.trans (γ₂.trans (γ₃.trans (γ₄.trans γ₅)))) =
      pathLogChange φ γ₁ + (pathLogChange φ γ₂ + (pathLogChange φ γ₃ +
        (pathLogChange φ γ₄ + pathLogChange φ γ₅))) := by
  rw [pathLogChange_trans hφ h0, pathLogChange_trans hφ h0, pathLogChange_trans hφ h0,
    pathLogChange_trans hφ h0]

/-- The change of the logarithm along a concatenation of four paths. -/
theorem pathLogChange_trans₄ {φ : X → ℂ} (hφ : Continuous φ) (h0 : ∀ q, φ q ≠ 0)
    (γ₁ : Path x₀ x₁) (γ₂ : Path x₁ x₂) (γ₃ : Path x₂ x₃) (γ₄ : Path x₃ x₄) :
    pathLogChange φ (γ₁.trans (γ₂.trans (γ₃.trans γ₄))) =
      pathLogChange φ γ₁ + (pathLogChange φ γ₂ + (pathLogChange φ γ₃ + pathLogChange φ γ₄)) := by
  rw [pathLogChange_trans hφ h0, pathLogChange_trans hφ h0, pathLogChange_trans hφ h0]

end Path

/-- The logarithms along a rectangle that runs clockwise around the origin add up to
`-2 π i`. -/
theorem log_sum_around (zO zA zB zC zD : ℂ) (hA : 0 < (I * zA).re) (hB : 0 < (-1 * zB).re)
    (hC : 0 < (-I * zC).re) (hD : 0 < (1 * zD).re) :
    (log (I * zA) - log (I * zO)) + ((log (-1 * zB) - log (-1 * zA)) +
      ((log (-I * zC) - log (-I * zB)) + ((log (1 * zD) - log (1 * zC)) +
        (log (I * zO) - log (I * zD))))) = -(2 * π * I) := by
  have e1 := log_I_mul_of_re_pos hA
  have e2 := log_I_mul_of_re_pos hB
  have e3 := log_I_mul_of_re_pos hC
  have e4 := log_I_mul_of_re_pos hD
  rw [show I * (I * zA) = -1 * zA by rw [← mul_assoc, I_mul_I]] at e1
  rw [show I * (-1 * zB) = -I * zB by ring] at e2
  rw [show I * (-I * zC) = 1 * zC by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg]] at e3
  rw [show I * (1 * zD) = I * zD by ring] at e4
  linear_combination -e1 - e2 - e3 - e4

/-- The logarithms along a loop that runs around a rectangle in the right half plane and leaves
and reaches it through the lower half plane add up to zero. -/
theorem log_sum_right (zO zA zB zC zD : ℂ) (hA : 0 < (1 * zA).re) (hD : 0 < (1 * zD).re) :
    (log (I * zA) - log (I * zO)) + ((log (1 * zB) - log (1 * zA)) +
      ((log (1 * zC) - log (1 * zB)) + ((log (1 * zD) - log (1 * zC)) +
        (log (I * zO) - log (I * zD))))) = 0 := by
  have e1 := log_I_mul_of_re_pos hA
  have e4 := log_I_mul_of_re_pos hD
  rw [show I * (1 * zA) = I * zA by ring] at e1
  rw [show I * (1 * zD) = I * zD by ring] at e4
  linear_combination e1 - e4

/-- The logarithms along a loop that runs around a rectangle in the left half plane and leaves
and reaches it through the lower half plane add up to zero. -/
theorem log_sum_left (zO zA zB zC zD : ℂ) (hA : 0 < (I * zA).re) (hD : 0 < (I * zD).re) :
    (log (I * zA) - log (I * zO)) + ((log (-1 * zB) - log (-1 * zA)) +
      ((log (-1 * zC) - log (-1 * zB)) + ((log (-1 * zD) - log (-1 * zC)) +
        (log (I * zO) - log (I * zD))))) = 0 := by
  have e1 := log_I_mul_of_re_pos hA
  have e4 := log_I_mul_of_re_pos hD
  rw [show I * (I * zA) = -1 * zA by rw [← mul_assoc, I_mul_I]] at e1
  rw [show I * (I * zD) = -1 * zD by rw [← mul_assoc, I_mul_I]] at e4
  linear_combination -e1 + e4

/-- The logarithms along a rectangle that runs counterclockwise around the origin add up to
`2 π i`. -/
theorem log_sum_around_ccw (zO zA zB zC zD : ℂ) (hA : 0 < (1 * zA).re) (hB : 0 < (-I * zB).re)
    (hC : 0 < (-1 * zC).re) (hD : 0 < (I * zD).re) :
    (log (I * zA) - log (I * zO)) + ((log (1 * zB) - log (1 * zA)) +
      ((log (-I * zC) - log (-I * zB)) + ((log (-1 * zD) - log (-1 * zC)) +
        (log (I * zO) - log (I * zD))))) = 2 * π * I := by
  have e1 := log_I_mul_of_re_pos hA
  have e2 := log_I_mul_of_re_pos hB
  have e3 := log_I_mul_of_re_pos hC
  have e4 := log_I_mul_of_re_pos hD
  rw [show I * (1 * zA) = I * zA by ring] at e1
  rw [show I * (-I * zB) = 1 * zB by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg]] at e2
  rw [show I * (-1 * zC) = -I * zC by ring] at e3
  rw [show I * (I * zD) = -1 * zD by rw [← mul_assoc, I_mul_I]] at e4
  linear_combination e1 + e2 + e3 + e4

end Complex

namespace TangleB

open unitInterval

/-- The sum of the changes of the logarithm of `φ` along the five segments of the loop, in the
horizontal plane at the height `z`, that starts at the point `(o, -1)` of the front edge of the
box, runs along this edge to `(u, -1)`, then to the points `(u, 1/2)`, `(v, 1/2)` and `(v, -1)`,
and back along the front edge. -/
noncomputable def rectLogChange (φ : ℝ × ℝ × ℝ → ℂ) (z o u v : ℝ) : ℂ :=
  Complex.logChange (fun s : I => φ (segPoint (o, -1, z) (u, -1, z) s)) +
    (Complex.logChange (fun s : I => φ (segPoint (u, -1, z) (u, 1 / 2, z) s)) +
    (Complex.logChange (fun s : I => φ (segPoint (u, 1 / 2, z) (v, 1 / 2, z) s)) +
    (Complex.logChange (fun s : I => φ (segPoint (v, 1 / 2, z) (v, -1, z) s)) +
    Complex.logChange (fun s : I => φ (segPoint (v, -1, z) (o, -1, z) s)))))

variable {φ : ℝ × ℝ × ℝ → ℂ} {b z o u v : ℝ}

/-- Around a point `(b, 0)` between its two sides, a rectangle that is run through clockwise
(first the left side towards the back, then the right side towards the front) makes one turn
in the negative sense. -/
theorem rectLogChange_of_lt_of_lt (hlev : ∀ q : ℝ × ℝ × ℝ, q.2.2 = z → φ q = planePhase b q)
    (hu : u < b) (hv : b < v) : rectLogChange φ z o u v = -(2 * π * Complex.I) := by
  unfold rectLogChange
  rw [
    logChange_segPoint_level hlev (x := (o, -1, z)) (y := (u, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num),
    logChange_segPoint_level hlev (x := (u, -1, z)) (y := (u, 1 / 2, z)) rfl rfl
      (u := -1) (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith)
      (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (u, 1 / 2, z)) (y := (v, 1 / 2, z)) rfl rfl
      (u := -Complex.I)
      (by simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num),
    logChange_segPoint_level hlev (x := (v, 1 / 2, z)) (y := (v, -1, z)) rfl rfl
      (u := 1) (by simp only [one_mul, planePhase_re]; linarith)
      (by simp only [one_mul, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (v, -1, z)) (y := (o, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)]
  exact Complex.log_sum_around _ _ _ _ _
    (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
    (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith)
    (by simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num)
    (by simp only [one_mul, planePhase_re]; linarith)

/-- Around a point `(b, 0)` between its two sides, a rectangle that is run through
counterclockwise (first the right side towards the back, then the left side towards the front)
makes one turn in the positive sense. -/
theorem rectLogChange_of_gt_of_gt (hlev : ∀ q : ℝ × ℝ × ℝ, q.2.2 = z → φ q = planePhase b q)
    (hu : b < u) (hv : v < b) : rectLogChange φ z o u v = 2 * π * Complex.I := by
  unfold rectLogChange
  rw [
    logChange_segPoint_level hlev (x := (o, -1, z)) (y := (u, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num),
    logChange_segPoint_level hlev (x := (u, -1, z)) (y := (u, 1 / 2, z)) rfl rfl
      (u := 1) (by simp only [one_mul, planePhase_re]; linarith)
      (by simp only [one_mul, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (u, 1 / 2, z)) (y := (v, 1 / 2, z)) rfl rfl
      (u := -Complex.I)
      (by simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num),
    logChange_segPoint_level hlev (x := (v, 1 / 2, z)) (y := (v, -1, z)) rfl rfl
      (u := -1) (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith)
      (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (v, -1, z)) (y := (o, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)]
  exact Complex.log_sum_around_ccw _ _ _ _ _
    (by simp only [one_mul, planePhase_re]; linarith)
    (by simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, planePhase_im]; norm_num)
    (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith)
    (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)

/-- A rectangle does not turn around a point `(b, 0)` on the left of both its sides. -/
theorem rectLogChange_of_lt (hlev : ∀ q : ℝ × ℝ × ℝ, q.2.2 = z → φ q = planePhase b q)
    (hu : b < u) (hv : b < v) : rectLogChange φ z o u v = 0 := by
  unfold rectLogChange
  rw [
    logChange_segPoint_level hlev (x := (o, -1, z)) (y := (u, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num),
    logChange_segPoint_level hlev (x := (u, -1, z)) (y := (u, 1 / 2, z)) rfl rfl
      (u := 1) (by simp only [one_mul, planePhase_re]; linarith)
      (by simp only [one_mul, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (u, 1 / 2, z)) (y := (v, 1 / 2, z)) rfl rfl
      (u := 1) (by simp only [one_mul, planePhase_re]; linarith)
      (by simp only [one_mul, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (v, 1 / 2, z)) (y := (v, -1, z)) rfl rfl
      (u := 1) (by simp only [one_mul, planePhase_re]; linarith)
      (by simp only [one_mul, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (v, -1, z)) (y := (o, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)]
  exact Complex.log_sum_right _ _ _ _ _
    (by simp only [one_mul, planePhase_re]; linarith)
    (by simp only [one_mul, planePhase_re]; linarith)

/-- A rectangle does not turn around a point `(b, 0)` on the right of both its sides. -/
theorem rectLogChange_of_gt (hlev : ∀ q : ℝ × ℝ × ℝ, q.2.2 = z → φ q = planePhase b q)
    (hu : u < b) (hv : v < b) : rectLogChange φ z o u v = 0 := by
  unfold rectLogChange
  rw [
    logChange_segPoint_level hlev (x := (o, -1, z)) (y := (u, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num),
    logChange_segPoint_level hlev (x := (u, -1, z)) (y := (u, 1 / 2, z)) rfl rfl
      (u := -1) (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith)
      (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (u, 1 / 2, z)) (y := (v, 1 / 2, z)) rfl rfl
      (u := -1) (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith)
      (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (v, 1 / 2, z)) (y := (v, -1, z)) rfl rfl
      (u := -1) (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith)
      (by simp only [neg_mul, one_mul, Complex.neg_re, planePhase_re]; linarith),
    logChange_segPoint_level hlev (x := (v, -1, z)) (y := (o, -1, z)) rfl rfl
      (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)]
  exact Complex.log_sum_left _ _ _ _ _
    (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
    (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)

end TangleB

namespace TangleB

open unitInterval

variable {n : ℕ}

/-- The homomorphism from the group of a tangle to the additive group of complex numbers given
by a continuous function `φ` on space without zeros on the complement: the class of a loop goes
to the change of a continuous logarithm of `φ` along the loop. -/
noncomputable def phaseHom (L : TangleB n 0) (φ : ℝ × ℝ × ℝ → ℂ) (hφ : Continuous φ)
    (h0 : ∀ q ∈ L.complement, φ q ≠ 0) :
    (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →* Multiplicative ℂ :=
  Complex.windingHom (fun q : L.complement => φ q) (hφ.comp continuous_subtype_val)
    (fun q => h0 q q.2) L.basePoint

/-- The value of `TangleB.phaseHom` on the class of a loop. -/
theorem phaseHom_op_mk (L : TangleB n 0) {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ)
    (h0 : ∀ q ∈ L.complement, φ q ≠ 0) (γ : Path L.basePoint L.basePoint) :
    L.phaseHom φ hφ h0
        (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      Multiplicative.ofAdd (Complex.pathLogChange (fun q : L.complement => φ q) γ) :=
  rfl

end TangleB

namespace TangleB

open unitInterval

variable {n : ℕ}

/-- The horizontal position of a point of space relative to the point of the helix strand
`TangleB.helixStrand c r h a` at the same height, as a complex number. -/
noncomputable def helixPhase (c r h a : ℝ) (q : ℝ × ℝ × ℝ) : ℂ :=
  ((q.1 - c - r * Real.cos (a * (1 - q.2.2 / h)) : ℝ) : ℂ) +
    ((q.2.1 - r * Real.sin (a * (1 - q.2.2 / h)) : ℝ) : ℂ) * Complex.I

theorem continuous_helixPhase (c r h a : ℝ) : Continuous (helixPhase c r h a) := by
  unfold helixPhase
  fun_prop

/-- A point of the box at which `TangleB.helixPhase` vanishes lies on the helix strand. -/
theorem eq_helixStrand_of_helixPhase_eq_zero {c r h a : ℝ} (hh : h ≠ 0) {q : ℝ × ℝ × ℝ}
    (hq : helixPhase c r h a q = 0) : q = helixStrand c r h a (1 - q.2.2 / h) := by
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp only [helixPhase, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im, sub_self] at hre him
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show q.1 = c + r * Real.cos (a * (1 - q.2.2 / h))
    linarith
  · show q.2.1 = r * Real.sin (a * (1 - q.2.2 / h))
    linarith
  · show q.2.2 = h * (1 - (1 - q.2.2 / h))
    field_simp
    ring

/-- `TangleB.helixPhase` of a string of a tangle that is a helix strand has no zeros on the
complement of the tangle. -/
theorem helixPhase_ne_zero_of_mem_complement (L : TangleB n 0) (i : Fin n) {c r a : ℝ}
    (hi : L.arc i = helixStrand c r L.height a) {q : ℝ × ℝ × ℝ} (hq : q ∈ L.complement) :
    helixPhase c r L.height a q ≠ 0 := by
  intro hz
  have hh := L.height_pos
  have hq2 : q.2.2 ∈ Icc (0 : ℝ) L.height := hq.1.2.2
  refine hq.2 (Or.inl (mem_iUnion.2 ⟨i, 1 - q.2.2 / L.height, ⟨?_, ?_⟩, ?_⟩))
  · rw [sub_nonneg, div_le_one hh]
    exact hq2.2
  · have := div_nonneg hq2.1 hh.le
    linarith
  · rw [hi]
    exact (eq_helixStrand_of_helixPhase_eq_zero hh.ne' hz).symm

/-- At the height of its initial point, `TangleB.helixPhase` is the horizontal position relative
to the initial point of the strand. -/
theorem helixPhase_top {c r h a : ℝ} (hh : h ≠ 0) (q : ℝ × ℝ × ℝ) (hq : q.2.2 = h) :
    helixPhase c r h a q = planePhase (c + r) q := by
  unfold helixPhase planePhase
  rw [hq, div_self hh, sub_self, mul_zero, Real.cos_zero, Real.sin_zero]
  push_cast
  ring

/-- At height zero, `TangleB.helixPhase` of a strand that makes a whole number of turns is the
horizontal position relative to the final point of the strand. -/
theorem helixPhase_bottom {c r a : ℝ} (h : ℝ) (hsin : Real.sin a = 0) (hcos : Real.cos a = 1)
    (q : ℝ × ℝ × ℝ) (hq : q.2.2 = 0) : helixPhase c r h a q = planePhase (c + r) q := by
  unfold helixPhase planePhase
  rw [hq, zero_div, sub_zero, mul_one, hsin, hcos]
  push_cast
  ring

/-- `TangleB.helixPhase` of one helix strand along another one with the same height and the same
angular speed. -/
theorem helixPhase_helixStrand {c r c' r' h a : ℝ} (hh : h ≠ 0) (t : ℝ) :
    helixPhase c r h a (helixStrand c' r' h a t) =
      ((c' - c : ℝ) : ℂ) + ((r' - r : ℝ) : ℂ) * Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) := by
  have e : 1 - h * (1 - t) / h = t := by
    field_simp
    ring
  apply Complex.ext
  · simp only [helixPhase, helixStrand, e, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul]
    ring
  · simp only [helixPhase, helixStrand, e, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul]
    ring

/-- On the front face of the box, `TangleB.helixPhase` of a helix strand of radius less than `1`
lies in the lower half plane. -/
theorem re_I_mul_helixPhase_pos {c r h a : ℝ} (hr : |r| < 1) {q : ℝ × ℝ × ℝ} (hq : q.2.1 = -1) :
    0 < (Complex.I * helixPhase c r h a q).re := by
  rw [Complex.I_mul_re]
  simp only [helixPhase, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero, hq]
  have h1 := abs_le.1 (Real.abs_sin_le_one (a * (1 - q.2.2 / h)))
  have h2 := abs_lt.1 hr
  have h3 : |r * Real.sin (a * (1 - q.2.2 / h))| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one _)
  have h4 := abs_le.1 h3
  linarith [h4.1, h4.2]

end TangleB

namespace TangleB

open unitInterval

variable {n : ℕ} {L : TangleB n 0}

/-- The homomorphism from the group of a tangle that counts the turns of a loop around a string
which is a helix strand: the class of a loop goes to the change of a continuous logarithm of the
horizontal position relative to the string, which is `2 π i` times the number of turns. -/
noncomputable def helixHom (L : TangleB n 0) (i : Fin n) {c r a : ℝ}
    (hi : L.arc i = helixStrand c r L.height a) :
    (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ →* Multiplicative ℂ :=
  L.phaseHom (helixPhase c r L.height a) (continuous_helixPhase _ _ _ _)
    fun _ hq => helixPhase_ne_zero_of_mem_complement L i hi hq

/-- The value of `TangleB.helixHom` on the class of a loop. -/
theorem helixHom_op_mk (L : TangleB n 0) (i : Fin n) {c r a : ℝ}
    (hi : L.arc i = helixStrand c r L.height a) (γ : Path L.basePoint L.basePoint) :
    L.helixHom i hi
        (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      Multiplicative.ofAdd
        (Complex.pathLogChange (fun q : L.complement => helixPhase c r L.height a q) γ) :=
  rfl

/-- The band between a string and a parallel curve: let `K` be a continuous family of curves
that starts with the `j`-th string of `L`, misses `L` at all positive times, and whose ends
slide along the segments `(x, -(s d), height)` and `(x, -(s d), 0)` in the top and the bottom
face.  For a function `φ` without zeros on the complement of `L` and on the `j`-th string, the
changes of the logarithm along the last curve and along the string differ by the changes along
the two segments. -/
theorem logChange_band {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ)
    (h0 : ∀ q ∈ L.complement, φ q ≠ 0) {j : Fin n} (hj : ∀ t : I, φ (L.arc j t) ≠ 0)
    {x d : ℝ} (K : C(I × I, ℝ × ℝ × ℝ)) (hK0 : ∀ t : I, K (0, t) = L.arc j t)
    (hKs : ∀ s : I, K (s, 0) = (x, -(s * d), L.height) ∧ K (s, 1) = (x, -(s * d), 0))
    (hKc : ∀ s t : I, 0 < s → K (s, t) ∈ L.complement) :
    Complex.logChange (fun s : I => φ (x, -(s * d), L.height)) +
        Complex.logChange (fun t : I => φ (K (1, t))) =
      Complex.logChange (fun t : I => φ (L.arc j t)) +
        Complex.logChange fun s : I => φ (x, -(s * d), 0) := by
  have hb := Complex.logChange_boundary (G := fun q : I × I => φ (K q))
    (hφ.comp K.continuous) (by
      rintro ⟨s, t⟩
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · have hs0 : s = 0 := Subtype.ext hs.symm
        subst hs0
        show φ (K (0, t)) ≠ 0
        rw [hK0]
        exact hj t
      · exact h0 _ (hKc s t hs))
  simpa only [hK0, (hKs _).1, (hKs _).2] using hb

/-- The four pieces of a longitude loop: the segment in the top face from the base point to the
point `(x, -d, height)`, the last curve of a band `K` as in `TangleB.logChange_band`, the segment
in the bottom face from `(x, -d, 0)` to the point below the base point, and the front edge back
up to the base point.  For a function `φ` that on the top and on the bottom face is the
horizontal position relative to one point `(b, 0)`, and that on the front face takes values in
the lower half plane, the changes of the logarithm along the four pieces add up to the change
along the string itself. -/
theorem logChange_longitude_pieces {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ)
    (h0 : ∀ q ∈ L.complement, φ q ≠ 0) {b : ℝ}
    (htop : ∀ q : ℝ × ℝ × ℝ, q.2.2 = L.height → φ q = planePhase b q)
    (hbot : ∀ q : ℝ × ℝ × ℝ, q.2.2 = 0 → φ q = planePhase b q)
    (hfront : ∀ q : ℝ × ℝ × ℝ, q.2.1 = -1 → 0 < (Complex.I * φ q).re)
    {j : Fin n} (hj : ∀ t : I, φ (L.arc j t) ≠ 0) {x d : ℝ} (hd : 0 < d)
    (K : C(I × I, ℝ × ℝ × ℝ)) (hK0 : ∀ t : I, K (0, t) = L.arc j t)
    (hKs : ∀ s : I, K (s, 0) = (x, -(s * d), L.height) ∧ K (s, 1) = (x, -(s * d), 0))
    (hKc : ∀ s t : I, 0 < s → K (s, t) ∈ L.complement) :
    Complex.logChange (fun s : I =>
          φ (segPoint (L.width / 2, -1, L.height) (x, -d, L.height) s)) +
      (Complex.logChange (fun t : I => φ (K (1, t))) +
      (Complex.logChange (fun s : I => φ (segPoint (x, -d, 0) (L.width / 2, -1, 0) s)) +
      Complex.logChange fun s : I =>
          φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) s))) =
      Complex.logChange fun t : I => φ (L.arc j t) := by
  have hcont : Continuous fun s : I =>
      φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) s) :=
    hφ.comp (by unfold segPoint; fun_prop)
  rw [logChange_segPoint_level htop (x := (L.width / 2, -1, L.height)) (y := (x, -d, L.height))
      rfl rfl (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; linarith),
    logChange_segPoint_level hbot (x := (x, -d, 0)) (y := (L.width / 2, -1, 0))
      rfl rfl (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; linarith)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num),
    Complex.logChange_of_mul_mem_slitPlane hcont Complex.I
      fun s => Or.inl (hfront _ (by show (1 - (s : ℝ)) * (-1) + s * (-1) = -1; ring))]
  have hpar := logChange_band hφ h0 hj K hK0 hKs hKc
  have e1 : (fun s : I => φ (x, -(s * d), L.height)) = fun s : I => φ (x, -(s * d), 0) := by
    funext s
    rw [htop _ rfl, hbot _ rfl]
    rfl
  have e2 : φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) (1 : I)) =
      φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) (0 : I)) := by
    rw [htop _ (by simp [segPoint]), hbot _ (by simp [segPoint])]
    simp [planePhase, segPoint]
  rw [e1] at hpar
  rw [e2]
  have e3 : planePhase b (x, -d, L.height) = planePhase b (x, -d, 0) := rfl
  have e4 : planePhase b (L.width / 2, -1, L.height) = planePhase b (L.width / 2, -1, 0) := rfl
  rw [e3, e4]
  linear_combination hpar

/-- The three straight pieces of a longitude loop: the segment in the top face from the base
point to the point `(x, -d, height)`, the segment in the bottom face from `(x, -d, 0)` to the
point below the base point, and the front edge back up to the base point.  For a function `φ`
that on the top and on the bottom face is the horizontal position relative to one point
`(b, 0)`, and that on the front face takes values in the lower half plane, the changes of the
logarithm along the three pieces cancel. -/
theorem logChange_longitude_sides {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ) {b : ℝ}
    (htop : ∀ q : ℝ × ℝ × ℝ, q.2.2 = L.height → φ q = planePhase b q)
    (hbot : ∀ q : ℝ × ℝ × ℝ, q.2.2 = 0 → φ q = planePhase b q)
    (hfront : ∀ q : ℝ × ℝ × ℝ, q.2.1 = -1 → 0 < (Complex.I * φ q).re) {x d : ℝ} (hd : 0 < d) :
    Complex.logChange (fun s : I =>
          φ (segPoint (L.width / 2, -1, L.height) (x, -d, L.height) s)) +
      (Complex.logChange (fun s : I => φ (segPoint (x, -d, 0) (L.width / 2, -1, 0) s)) +
      Complex.logChange fun s : I =>
          φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) s)) = 0 := by
  have hcont : Continuous fun s : I =>
      φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) s) :=
    hφ.comp (by unfold segPoint; fun_prop)
  rw [logChange_segPoint_level htop (x := (L.width / 2, -1, L.height)) (y := (x, -d, L.height))
      rfl rfl (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; norm_num)
      (by simp only [Complex.I_mul_re, planePhase_im]; linarith),
    logChange_segPoint_level hbot (x := (x, -d, 0)) (y := (L.width / 2, -1, 0))
      rfl rfl (u := Complex.I) (by simp only [Complex.I_mul_re, planePhase_im]; linarith)
      (by simp only [Complex.I_mul_re, planePhase_im]; norm_num),
    Complex.logChange_of_mul_mem_slitPlane hcont Complex.I
      fun s => Or.inl (hfront _ (by show (1 - (s : ℝ)) * (-1) + s * (-1) = -1; ring))]
  have e2 : φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) (1 : I)) =
      φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) (0 : I)) := by
    rw [htop _ (by simp [segPoint]), hbot _ (by simp [segPoint])]
    simp [planePhase, segPoint]
  rw [e2]
  have e3 : planePhase b (x, -d, L.height) = planePhase b (x, -d, 0) := rfl
  have e4 : planePhase b (L.width / 2, -1, L.height) = planePhase b (L.width / 2, -1, 0) := rfl
  rw [e3, e4]
  ring

/-! ### Two strings twisted around each other, and vertical strings -/

/-- The strings of `TangleB.twoHelix` are helix strands. -/
theorem twoHelix_arc_eq (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2) :
    (twoHelix h hh a ha).arc i =
      helixStrand (1 / 2) (twoHelixRadius i) (twoHelix h hh a ha).height a :=
  rfl

/-- The horizontal position of one string of `TangleB.twoHelix` relative to the other. -/
theorem helixPhase_twoHelix_arc (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)
    (i j : Fin 2) (t : ℝ) :
    helixPhase (1 / 2) (twoHelixRadius i) (twoHelix h hh a ha).height a
        ((twoHelix h hh a ha).arc j t) =
      ((twoHelixRadius j - twoHelixRadius i : ℝ) : ℂ) *
        Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) := by
  rw [twoHelix_arc_eq h hh a ha j, helixPhase_helixStrand (twoHelix h hh a ha).height_pos.ne']
  simp

/-- One string of `TangleB.twoHelix` does not meet the vertical surface through the other. -/
theorem helixPhase_twoHelix_arc_ne_zero (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)
    {i j : Fin 2} (hij : i ≠ j) (t : ℝ) :
    helixPhase (1 / 2) (twoHelixRadius i) (twoHelix h hh a ha).height a
        ((twoHelix h hh a ha).arc j t) ≠ 0 := by
  rw [helixPhase_twoHelix_arc]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Complex.ofReal_ne_zero, sub_ne_zero]
  exact fun h' => hij (twoHelixRadius_injective h').symm

/-- One string of `TangleB.twoHelix` turns around the other through the angle `a` of the
twist. -/
theorem logChange_helixPhase_twoHelix_arc (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)
    {i j : Fin 2} (hij : i ≠ j) :
    Complex.logChange (fun t : I =>
        helixPhase (1 / 2) (twoHelixRadius i) (twoHelix h hh a ha).height a
          ((twoHelix h hh a ha).arc j t)) = (a : ℂ) * Complex.I := by
  have hne : ((twoHelixRadius j - twoHelixRadius i : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, sub_ne_zero]
    exact fun h' => hij (twoHelixRadius_injective h').symm
  simp only [helixPhase_twoHelix_arc]
  rw [Complex.logChange_const_mul hne (by fun_prop) fun s => Complex.exp_ne_zero _,
    Complex.logChange_exp (f := fun s : I => ((a * s : ℝ) : ℂ) * Complex.I) (by fun_prop)]
  simp

/-- The strings of `TangleB.verticalStrands` are helix strands of radius zero. -/
theorem verticalStrands_arc_eq (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) (i : Fin n) :
    (verticalStrands w h hw hh p hp hpw).arc i =
      helixStrand (p i) 0 (verticalStrands w h hw hh p hp hpw).height 0 :=
  rfl

/-- The horizontal position of one vertical string relative to another is constant. -/
theorem helixPhase_verticalStrands_arc (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) (i j : Fin n) (t : ℝ) :
    helixPhase (p i) 0 (verticalStrands w h hw hh p hp hpw).height 0
        ((verticalStrands w h hw hh p hp hpw).arc j t) = ((p j - p i : ℝ) : ℂ) := by
  rw [verticalStrands_arc_eq w h hw hh p hp hpw j,
    helixPhase_helixStrand (verticalStrands w h hw hh p hp hpw).height_pos.ne']
  simp

/-- A vertical string does not turn around another one. -/
theorem logChange_helixPhase_verticalStrands_arc (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (p : Fin n → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w)
    {i j : Fin n} (hij : i ≠ j) :
    Complex.logChange (fun t : I =>
        helixPhase (p i) 0 (verticalStrands w h hw hh p hp hpw).height 0
          ((verticalStrands w h hw hh p hp hpw).arc j t)) = 0 := by
  have hne : ((p j - p i : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, sub_ne_zero]
    exact fun h' => hij (hp h').symm
  simp only [helixPhase_verticalStrands_arc]
  exact Complex.logChange_const hne

end TangleB
