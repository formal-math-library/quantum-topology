import Canon.Lemmas.Hyperbolic.ConvexCore
import Canon.Lemmas.SurfaceSubgroups.Model.PingPong

/-!
# The lines of a reduced word and the crossings of a short segment

A word of the plane model is a list of steps `(n, a)`: cross a seam, go `n` half cuffs along the
new line, and, if `a`, cross the cuff. It is reduced when every step but the last crosses its cuff
or goes at least two half cuffs. The line at the end of a reduced word lies behind the first seam,
and a segment no longer than a given length that reaches it crosses the first line behind that seam.

## Main results

* `SurfaceSubgroups.isNarrow_word`: the ends of the last line of a reduced word are narrow.
* `SurfaceSubgroups.IsReducedWord.exists_crossing`: the first crossing of a short segment.
* `SurfaceSubgroups.IsReducedWord.gluing_of_dist_le`: along a short segment every step but the last
  crosses its cuff.
-/

open scoped MatrixGroups
open Matrix Real UpperHalfPlane

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (realTranslation)

/-- The move across the cuff, or none. -/
def sideMove : Bool → SL(2, ℝ)
  | true => gluingMove
  | false => 1

/-- The matrix of a step: cross a seam, go `n` half cuffs and perhaps cross the cuff. -/
def stepMove (R : ℝ) (p : ℤ × Bool) : SL(2, ℝ) :=
  seamMove R * (realTranslation (p.1 * R) * sideMove p.2)

/-- The matrix of a word. -/
def wordMove (R : ℝ) : List (ℤ × Bool) → SL(2, ℝ)
  | [] => 1
  | p :: l => stepMove R p * wordMove R l

/-- Every step but the last crosses its cuff or goes at least two half cuffs. -/
def IsReducedWord : List (ℤ × Bool) → Prop
  | [] => True
  | [_] => True
  | p :: q :: l => (p.2 = true ∨ 2 ≤ |p.1|) ∧ IsReducedWord (q :: l)

/-- The tail of a reduced word is reduced. -/
theorem IsReducedWord.tail : ∀ {p : ℤ × Bool} {l : List (ℤ × Bool)},
    IsReducedWord (p :: l) → IsReducedWord l
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

variable {R : ℝ}

/-- The translation by zero half cuffs or the move across the cuff keeps the axis. -/
theorem mul_eq_zero_mulVec_sideMove (u : ℝ) (a : Bool) (i : Fin 2) :
    (((realTranslation u * sideMove a : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        Pi.single i 1) 0 *
      (((realTranslation u * sideMove a : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        Pi.single i 1) 1 = 0 := by
  cases a <;> fin_cases i <;> simp [sideMove, gluingMove, mulVec_single]

/-- A vector with a zero entry is wide. -/
theorem isWide_of_mul_eq_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) (h : v 0 * v 1 = 0) : IsWide R v :=
  ⟨hv, by unfold slopeForm; rw [h]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩

/-- The ends of the last line of a reduced word are narrow. -/
theorem isNarrow_word (hR : 20 ≤ R) : ∀ {l : List (ℤ × Bool)}, l ≠ [] → IsReducedWord l →
    ∀ i, IsNarrow R ((wordMove R l : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single i 1)
  | [], h, _, _ => absurd rfl h
  | [p], _, _, i => by
    have hw := isWide_of_mul_eq_zero (R := R)
      (mulVec_ne_zero _ (by simp : Pi.single i (1 : ℝ) ≠ 0))
      (mul_eq_zero_mulVec_sideMove (p.1 * R) p.2 i)
    have := hw.seam hR
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul] at this
    simpa [wordMove, stepMove] using this
  | p :: q :: l, _, hl, i => by
    obtain ⟨hp, hl'⟩ := hl
    have hn := isNarrow_word hR (List.cons_ne_nil q l) hl' i
    have hw : IsWide R (((realTranslation (p.1 * R) * sideMove p.2 : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ((wordMove R (q :: l) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single i 1)) := by
      obtain ⟨n, a⟩ := p
      cases a with
      | true => exact hn.gluing (by linarith) _
      | false =>
        simp only [Bool.false_eq_true, false_or] at hp
        simp only [sideMove, mul_one]
        refine hn.translation hR ?_
        rw [abs_mul, abs_of_pos (by linarith : 0 < R)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)
    have := hw.seam hR
    rw [mulVec_mulVec, mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
      ← SpecialLinearGroup.coe_mul] at this
    simpa [wordMove, stepMove, mul_assoc] using this

/-- The entries of a matrix are the images of the unit vectors. -/
theorem apply_eq_mulVec_single (g : SL(2, ℝ)) (i j : Fin 2) :
    g i j = ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single j 1) i := by
  simp [mulVec_single]

/-- Behind a seam a narrow line lies to the right of the axis. -/
theorem re_pos_of_isNarrow (hR : 0 < R) {g : SL(2, ℝ)}
    (h : ∀ i, IsNarrow R ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single i 1)) (b : ℝ) :
    0 < (g • axisPoint b).re := by
  have h0 := (h 0).mul_pos hR
  have h1 := (h 1).mul_pos hR
  rw [← apply_eq_mulVec_single, ← apply_eq_mulVec_single] at h0 h1
  have := re_div_im_smul_axisPoint g b
  rw [div_eq_iff (g • axisPoint b).im_ne_zero] at this
  rw [this]
  have := (g • axisPoint b).im_pos
  positivity

/-- The sign of a point is that of a matrix. -/
theorem neg_smul_eq (g : SL(2, ℝ)) (z : ℍ) : (-g) • z = g • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg]
  push_cast
  rw [neg_mul, neg_mul, ← neg_add, ← neg_add, neg_div_neg_eq]

/-- The points of the axis lie to the right of the line across the seam. -/
theorem re_seamMove_smul_axisPoint_pos (hR : 0 < R) (u : ℝ) :
    0 < (seamMove R • axisPoint u).re := by
  have := re_div_im_smul_axisPoint (seamMove R) u
  rw [div_eq_iff (seamMove R • axisPoint u).im_ne_zero] at this
  rw [this]
  have := (seamMove R • axisPoint u).im_pos
  have hs := sinh_halfSeam_pos hR
  have hc := cosh_pos (halfSeam R)
  simp [coe_seamMove]
  positivity

/-- The move along and across a cuff takes the right of the axis to the left. -/
theorem re_gluing_smul_neg (u : ℝ) {z : ℍ} (hz : 0 < z.re) :
    ((realTranslation u * gluingMove) • z).re < 0 := by
  have key : ((realTranslation u * gluingMove) • z : ℍ).re =
      -(exp (u / 2) * exp (1 / 2)) ^ 2 * z.re / (z.re ^ 2 + z.im ^ 2) := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hz0 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
    simp [gluingMove, -Complex.ofReal_exp, Complex.div_re, Complex.normSq, exp_neg]
    field_simp
  rw [key]
  have : 0 < exp (u / 2) * exp (1 / 2) := by positivity
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith [mul_pos (mul_pos this this) hz]

/-- An entry pair whose second coordinate is much the smaller keeps its size across the seam. -/
theorem seam_entries_bound {s c X Y : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hsc : s ≤ c)
    (h : c * |Y| ≤ s * |X| / 2) :
    s * |X| / 2 ≤ |-s * X + c * Y| ∧ |X| / 2 ≤ |-c * X + s * Y| ∧
      0 ≤ (-s * X + c * Y) * (-c * X + s * Y) := by
  have h' : s * |Y| ≤ c * |X| / 2 := by
    have := mul_le_mul_of_nonneg_right hsc (abs_nonneg Y)
    have := mul_le_mul_of_nonneg_right hsc (abs_nonneg X)
    linarith
  have hcY : |c * Y| = c * |Y| := by rw [abs_mul, abs_of_pos (by linarith)]
  have hsY : |s * Y| = s * |Y| := by rw [abs_mul, abs_of_pos hs]
  have b1 := abs_le.1 hcY.le
  have b2 := abs_le.1 hsY.le
  have hX1 : |X| ≤ c * |X| := le_mul_of_one_le_left (abs_nonneg X) hc
  rcases le_total 0 X with hX | hX
  · rw [abs_of_nonneg hX] at *
    have a1 : -s * X + c * Y ≤ -(s * X / 2) := by linarith
    have a2 : -c * X + s * Y ≤ -(X / 2) := by linarith
    exact ⟨le_abs'.2 (Or.inl a1), le_abs'.2 (Or.inl a2), mul_nonneg_of_nonpos_of_nonpos
      (a1.trans (neg_nonpos.2 (by positivity))) (a2.trans (neg_nonpos.2 (by positivity)))⟩
  · rw [abs_of_nonpos hX] at *
    have a1 : s * -X / 2 ≤ -s * X + c * Y := by linarith
    have a2 : -X / 2 ≤ -c * X + s * Y := by linarith
    exact ⟨le_abs'.2 (Or.inr a1), le_abs'.2 (Or.inr a2), mul_nonneg
      (le_trans (by have : 0 ≤ -X := neg_nonneg.2 hX; positivity) a1)
      (le_trans (by linarith) a2)⟩

/-- Two vectors of determinant one whose second coordinates are shrunk give, across the seam, a
line with ends close together. -/
theorem sq_le_seam_product {s c E p q : ℝ} (hE : 100 ≤ E) (hs : 1 ≤ s * E) (hc : 1 ≤ c)
    (hc2 : c ≤ 2) (hsc : s ≤ c) (hp : 0 < p) (hq : 0 < q) (hpq : p * q = 1) (hbig : E ^ 4 ≤ p ^ 2)
    {x₀ x₁ y₀ y₁ : ℝ} (h₀ : |y₀| ≤ 5 * E * |x₀|) (h₁ : |y₁| ≤ 5 * E * |x₁|)
    (hdet : |x₀ * y₁ - x₁ * y₀| = 1) :
    (E / 8) ^ 2 ≤ (-s * (p * x₀) + c * (q * y₀)) * (-s * (p * x₁) + c * (q * y₁)) *
      (-c * (p * x₀) + s * (q * y₀)) * (-c * (p * x₁) + s * (q * y₁)) := by
  have hEp : 0 < E := by linarith
  have hs0 : 0 < s := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hs) hEp.le
  have small : ∀ {x y : ℝ}, |y| ≤ 5 * E * |x| → |q * y| * E ^ 3 ≤ 5 * |p * x| := fun {x y} hy => by
    rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos hp]
    calc q * |y| * E ^ 3 ≤ q * (5 * E * |x|) * E ^ 3 := by gcongr
      _ = 5 * (q * E ^ 4 * |x|) := by ring
      _ ≤ 5 * (q * p ^ 2 * |x|) := by gcongr
      _ = 5 * (p * |x|) := by linear_combination 5 * p * |x| * hpq
  have fine : ∀ {x y : ℝ}, |y| ≤ 5 * E * |x| → c * |q * y| ≤ s * |p * x| / 2 := fun {x y} hy => by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < E ^ 3)
    calc c * |q * y| * E ^ 3 ≤ c * (5 * |p * x|) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (small hy) (by linarith)
      _ ≤ 2 * (5 * |p * x|) := by gcongr
      _ ≤ s * E * E ^ 2 * |p * x| / 2 := by
          have h2 : 20 ≤ E ^ 2 := by nlinarith
          have := mul_le_mul hs h2 (by norm_num) (by linarith)
          nlinarith [abs_nonneg (p * x)]
      _ = s * |p * x| / 2 * E ^ 3 := by ring
  obtain ⟨f0, g0, t0⟩ := seam_entries_bound hs0 hc hsc (fine h₀)
  obtain ⟨f1, g1, t1⟩ := seam_entries_bound hs0 hc hsc (fine h₁)
  have hprod : E ^ 3 / 10 ≤ |p * x₀| * |p * x₁| := by
    have e : ∀ a b : ℝ, |a * b| = |p * a| * |q * b| := fun a b => by
      rw [← abs_mul]; congr 1; linear_combination -(a * b) * hpq
    have hd : 1 ≤ |x₀ * y₁| + |x₁ * y₀| := hdet ▸ abs_sub _ _
    rw [e x₀ y₁, e x₁ y₀] at hd
    have := mul_le_mul_of_nonneg_left (small h₁) (abs_nonneg (p * x₀))
    have := mul_le_mul_of_nonneg_left (small h₀) (abs_nonneg (p * x₁))
    have := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ E ^ 3)
    nlinarith
  calc (E / 8) ^ 2 ≤ (s * (E ^ 3 / 10)) ^ 2 / 16 := by
        have h2 : E * 100 ≤ E ^ 2 := by nlinarith
        have := mul_le_mul hs h2 (by positivity) (by linarith)
        have : 5 * E ≤ s * (E ^ 3 / 10) := by nlinarith
        nlinarith
    _ ≤ (s * (|p * x₀| * |p * x₁|)) ^ 2 / 16 := by gcongr
    _ = (s * |p * x₀| / 2) * (|p * x₀| / 2) * ((s * |p * x₁| / 2) * (|p * x₁| / 2)) := by ring
    _ ≤ |-s * (p * x₀) + c * (q * y₀)| * |-c * (p * x₀) + s * (q * y₀)| *
        (|-s * (p * x₁) + c * (q * y₁)| * |-c * (p * x₁) + s * (q * y₁)|) := by gcongr
    _ = (-s * (p * x₀) + c * (q * y₀)) * (-c * (p * x₀) + s * (q * y₀)) *
        ((-s * (p * x₁) + c * (q * y₁)) * (-c * (p * x₁) + s * (q * y₁))) := by
        rw [← abs_mul, ← abs_mul, abs_of_nonneg t0, abs_of_nonneg t1]
    _ = _ := by ring

/-- The smaller of two positive numbers of a narrow slope is not much smaller. -/
theorem abs_le_mul_abs_of_sq_add_sq_le {x y C : ℝ} (h : x ^ 2 + y ^ 2 ≤ C * (x * y))
    (hxy : 0 < x * y) : |y| ≤ C * |x| := by
  have hy : 0 < |y| := abs_pos.2 fun h => by simp [h] at hxy
  refine le_of_mul_le_mul_right ?_ hy
  rw [mul_assoc, ← abs_mul x, abs_of_pos hxy, ← sq, sq_abs]
  nlinarith [sq_nonneg x]

/-- A translation of at least `2 R` followed by a seam makes a narrow line far from the axis. -/
theorem exp_half_le_cosh_dist_of_isNarrow (hR : 20 ≤ R) {g : SL(2, ℝ)}
    (h : ∀ i, IsNarrow R ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single i 1)) {w : ℝ}
    (hw : 2 * R ≤ |w|) (u b : ℝ) :
    exp (R / 2) / 4 ≤
      cosh (dist (axisPoint u) ((seamMove R * realTranslation w * g) • axisPoint b)) := by
  have hE := hundred_le_exp_half hR
  have hs := sinh_halfSeam_pos (by linarith : 0 < R)
  have hc1 := one_le_cosh (halfSeam R)
  have hc2 := cosh_halfSeam_le (by linarith : 2 ≤ R)
  have hμ := narrowSlope_le hR
  have hsE : 1 ≤ sinh (halfSeam R) * exp (R / 2) := by
    rw [sinh_halfSeam, one_div_mul_eq_div,
      le_div_iff₀ (by linarith [sinh_pos_iff.2 (by linarith : 0 < R / 2)]), sinh_eq]
    linarith [exp_pos (-(R / 2))]
  have hh : ∀ i, 0 < g 0 i * g 1 i ∧
      g 0 i ^ 2 + g 1 i ^ 2 ≤ 5 * exp (R / 2) * (g 0 i * g 1 i) := fun i => by
    have hp := (h i).mul_pos (by linarith)
    have hq := (h i).2
    rw [slopeForm, ← apply_eq_mulVec_single, ← apply_eq_mulVec_single] at hq
    rw [← apply_eq_mulVec_single, ← apply_eq_mulVec_single] at hp
    exact ⟨hp, by nlinarith⟩
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  have hk0 : ∀ i, (seamMove R * realTranslation w * g) 0 i =
        -sinh (halfSeam R) * (exp (w / 2) * g 0 i) +
          cosh (halfSeam R) * (exp (-(w / 2)) * g 1 i) ∧
      (seamMove R * realTranslation w * g) 1 i =
        -cosh (halfSeam R) * (exp (w / 2) * g 0 i) +
          sinh (halfSeam R) * (exp (-(w / 2)) * g 1 i) := fun i => by
    constructor <;>
      simp [SpecialLinearGroup.coe_mul, coe_seamMove, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsc := (sinh_lt_cosh (halfSeam R)).le
  have hbig : exp (R / 2) ^ 4 ≤ exp (w / 2) ^ 2 ∨ exp (R / 2) ^ 4 ≤ exp (-(w / 2)) ^ 2 := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul]
    rcases le_abs'.1 hw with h' | h'
    · exact Or.inr (exp_le_exp.2 (by push_cast; linarith))
    · exact Or.inl (exp_le_exp.2 (by push_cast; linarith))
  have hm : (exp (R / 2) / 8) ^ 2 ≤
      (seamMove R * realTranslation w * g) 0 0 * (seamMove R * realTranslation w * g) 0 1 *
        (seamMove R * realTranslation w * g) 1 0 * (seamMove R * realTranslation w * g) 1 1 := by
    rw [(hk0 0).1, (hk0 0).2, (hk0 1).1, (hk0 1).2]
    rcases hbig with hb | hb
    · exact sq_le_seam_product hE hsE hc1 hc2 hsc (exp_pos _) (exp_pos _)
        (by rw [← exp_add]; simp) hb (abs_le_mul_abs_of_sq_add_sq_le (hh 0).2 (hh 0).1)
        (abs_le_mul_abs_of_sq_add_sq_le (hh 1).2 (hh 1).1) (by rw [hdet, abs_one])
    · have := sq_le_seam_product (x₀ := g 1 0) (x₁ := g 1 1) (y₀ := g 0 0) (y₁ := g 0 1)
        hE hsE hc1 hc2 hsc (exp_pos (-(w / 2))) (exp_pos (w / 2))
        (by rw [← exp_add]; simp) hb
        (abs_le_mul_abs_of_sq_add_sq_le (by linarith [(hh 0).2, mul_comm (g 0 0) (g 1 0)])
          (by linarith [(hh 0).1, mul_comm (g 0 0) (g 1 0)]))
        (abs_le_mul_abs_of_sq_add_sq_le (by linarith [(hh 1).2, mul_comm (g 0 1) (g 1 1)])
          (by linarith [(hh 1).1, mul_comm (g 0 1) (g 1 1)]))
        (by rw [show g 1 0 * g 0 1 - g 1 1 * g 0 0 = -1 by linarith, abs_neg, abs_one])
      linarith
  have h2 := two_mul_le_re_div_im _ b hm
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ exp (R / 2) / 8)] at h2
  have := abs_re_div_im_le_cosh_dist ((seamMove R * realTranslation w * g) • axisPoint b) u
  linarith

/-- Along a short segment every step but the last crosses its cuff. -/
theorem IsReducedWord.gluing_of_dist_le (hR : 20 ≤ R) {p q : ℤ × Bool} {l : List (ℤ × Bool)}
    (hl : IsReducedWord (p :: q :: l)) {u b : ℝ}
    (hd : 4 * cosh (dist (axisPoint u) (wordMove R (p :: q :: l) • axisPoint b)) < exp (R / 2)) :
    p.2 = true := by
  obtain ⟨n, a⟩ := p
  cases a with
  | true => rfl
  | false =>
    obtain ⟨hp, hl'⟩ := hl
    simp only [Bool.false_eq_true, false_or] at hp
    have := exp_half_le_cosh_dist_of_isNarrow hR (isNarrow_word hR (List.cons_ne_nil q l) hl')
      (w := n * R) (by
        rw [abs_mul, abs_of_pos (by linarith : 0 < R)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)) u b
    have e : wordMove R ((n, false) :: q :: l) =
        seamMove R * realTranslation (n * R) * wordMove R (q :: l) := by
      simp [wordMove, stepMove, sideMove, mul_assoc]
    rw [e] at hd
    linarith

/-- The first crossing: a point of the first line behind the seam on the segment. -/
theorem IsReducedWord.exists_crossing (hR : 20 ≤ R) {p : ℤ × Bool} {l : List (ℤ × Bool)}
    (hl : IsReducedWord (p :: l)) {u b : ℝ}
    (hd : 4 * cosh (dist (axisPoint u) (wordMove R (p :: l) • axisPoint b)) < exp (R / 2)) :
    ∃ v, dist (axisPoint u) (seamMove R • axisPoint v) +
        dist (seamMove R • axisPoint v) (wordMove R (p :: l) • axisPoint b) =
      dist (axisPoint u) (wordMove R (p :: l) • axisPoint b) := by
  cases l with
  | nil =>
    obtain ⟨n, a⟩ := p
    obtain ⟨v, hv⟩ : ∃ v, (realTranslation (n * R) * sideMove a) • axisPoint b = axisPoint v := by
      cases a <;>
        simp [sideMove, gluingMove, mul_smul, realTranslation_smul_axisPoint, turn_smul_axisPoint]
    refine ⟨v, ?_⟩
    rw [show wordMove R [(n, a)] = seamMove R * (realTranslation (n * R) * sideMove a) by
      simp [wordMove, stepMove], mul_smul _ (realTranslation (n * R) * sideMove a), hv, dist_self,
      add_zero]
  | cons q l =>
    have hp := hl.gluing_of_dist_le hR hd
    obtain ⟨n, a⟩ := p
    obtain rfl : a = true := hp
    set z := wordMove R ((n, true) :: q :: l) • axisPoint b with hz
    have e : z = seamMove R • ((realTranslation (n * R) * gluingMove) •
        (wordMove R (q :: l) • axisPoint b)) := by
      simp [hz, wordMove, stepMove, sideMove, mul_smul]
    have hzneg : (seamMove R • z).re < 0 := by
      rw [e, ← mul_smul (seamMove R) (seamMove R), seamMove_mul_seamMove, neg_smul_eq, one_smul]
      exact re_gluing_smul_neg _
        (re_pos_of_isNarrow (by linarith) (isNarrow_word hR (List.cons_ne_nil q l) hl.tail) b)
    have hup := re_seamMove_smul_axisPoint_pos (by linarith : 0 < R) u
    obtain ⟨r, hr, hsum, -⟩ := Hyperbolic.PlaneConvexity.exists_between (x := 0)
      (lt_trans hzneg hup) hzneg.le hup.le
    refine ⟨log r.im, ?_⟩
    rw [← eq_axisPoint hr]
    have hS : ∀ w : ℍ, seamMove R • seamMove R • w = w := fun w => by
      rw [← mul_smul, seamMove_mul_seamMove, neg_smul_eq, one_smul]
    have h1 : dist (axisPoint u) (seamMove R • r) = dist (seamMove R • axisPoint u) r := by
      rw [← dist_smul (seamMove R) (axisPoint u), hS]
    have h2 : dist (seamMove R • r) z = dist r (seamMove R • z) := by
      rw [← dist_smul (seamMove R) _ z, hS]
    rw [h1, h2, ← dist_smul (seamMove R) (axisPoint u) z]
    rw [dist_comm (seamMove R • axisPoint u) r, dist_comm r (seamMove R • z),
      dist_comm (seamMove R • axisPoint u) (seamMove R • z)]
    linarith

end SurfaceSubgroups
