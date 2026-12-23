/-
Groups of the plane with infinity away from their orbits, and their highest axes.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.ClosedCase.ChordAlgebra
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# The line from infinity to its image under a hyperbolic matrix

Let `B` be a group of matrices of determinant one whose orbit of `i` is bounded in `ℂ`, so that
`∞` is away from its limit set.  A hyperbolic matrix of `B` fixes no point outside a bounded set,
and among its conjugates one has the least lower left entry.  For such a `g` with attracting factor
at least `2` the vertical line at `g ∞` starts near `i` and passes near `g i`, and no element of
`B` other than `± 1` takes one of its points to another.

## Main results

* `LowDimensionalTopology.Lerf.exists_least_conjugate`: the conjugate with the highest axis.
* `LowDimensionalTopology.Lerf.abs_fixed_le`: the bounds on the ends.
* `LowDimensionalTopology.Lerf.eq_one_or_neg_one_of_smul_verticalLine`: the line has no crossing translate.
-/

open Set Filter Topology Matrix
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- The vertical line over `u`, parametrised by the logarithm of the height. -/
def verticalLine (u t : ℝ) : ℍ := UpperHalfPlane.mk ⟨u, Real.exp t⟩ (Real.exp_pos t)

/-- The real part along a vertical line. -/
@[simp]
theorem re_verticalLine (u t : ℝ) : (verticalLine u t).re = u := rfl

/-- The height along a vertical line. -/
@[simp]
theorem im_verticalLine (u t : ℝ) : (verticalLine u t).im = Real.exp t := rfl

/-- A vertical line is parametrised by arc length. -/
theorem dist_verticalLine (u s t : ℝ) : dist (verticalLine u s) (verticalLine u t) = |s - t| :=
  ((UpperHalfPlane.isometry_vertical_line u).dist_eq s t).trans (Real.dist_eq s t)

/-- A vertical line starts within its abscissa of `i`. -/
theorem dist_verticalLine_zero_I (u : ℝ) : dist (verticalLine u 0) UpperHalfPlane.I ≤ |u| := by
  have h := UpperHalfPlane.sinh_half_dist (verticalLine u 0) UpperHalfPlane.I
  have h1 : dist ((verticalLine u 0 : ℍ) : ℂ) UpperHalfPlane.I = |u| := by
    rw [Complex.dist_eq,
      show ((verticalLine u 0 : ℍ) : ℂ) - (UpperHalfPlane.I : ℍ) = (u : ℂ) from
        Complex.ext (by simp [verticalLine]) (by simp [verticalLine]),
      Complex.norm_real, Real.norm_eq_abs]
  rw [h1, im_verticalLine, UpperHalfPlane.I_im, Real.exp_zero, mul_one, Real.sqrt_one,
    mul_one] at h
  have h2 := Real.self_le_sinh_iff.2 (div_nonneg
      (dist_nonneg (x := verticalLine u 0) (y := UpperHalfPlane.I)) two_pos.le)
  linarith

/-- Real and imaginary part of a moved point. -/
theorem re_im_smul (Q : SL(2, ℝ)) (w : ℍ) :
    (Q • w).re = ((Q 0 0 * w.re + Q 0 1) * (Q 1 0 * w.re + Q 1 1) + Q 0 0 * Q 1 0 * w.im ^ 2) /
        ((Q 1 0 * w.re + Q 1 1) ^ 2 + Q 1 0 ^ 2 * w.im ^ 2) ∧
      (Q • w).im = w.im / ((Q 1 0 * w.re + Q 1 1) ^ 2 + Q 1 0 ^ 2 * w.im ^ 2) := by
  have hc : ((Q • w : ℍ) : ℂ) = ((Q 0 0 : ℂ) * w + Q 0 1) / ((Q 1 0 : ℂ) * w + Q 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
  have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact Q.2
  constructor
  all_goals first
    | rw [← UpperHalfPlane.coe_re (Q • w), hc, Complex.div_re, ← add_div]
    | rw [← UpperHalfPlane.coe_im (Q • w), hc, Complex.div_im, ← sub_div]
  all_goals
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
      sub_zero, add_zero]
  · congr 1 <;> ring
  · congr 1
    · linear_combination w.im * hdet
    · ring

variable {B : Subgroup SL(2, ℝ)} {M : ℝ} {g P : SL(2, ℝ)} {L : ℝ}

/-- Where the orbit of `i` is bounded the first row is bounded by the second. -/
theorem row_sq_le (hM : ∀ x ∈ B, Complex.normSq ((x • UpperHalfPlane.I : ℍ) : ℂ) ≤ M ^ 2)
    {x : SL(2, ℝ)} (hx : x ∈ B) :
    x 0 0 ^ 2 + x 0 1 ^ 2 ≤ M ^ 2 * (x 1 0 ^ 2 + x 1 1 ^ 2) := by
  have h := hM x hx
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, map_div₀] at h
  simp only [Complex.normSq_apply, UpperHalfPlane.coe_I, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
  rw [div_le_iff₀ ?_] at h
  · ring_nf at h ⊢
    linarith
  · have hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact x.2
    rcases eq_or_ne (x 1 0) 0 with hc | hc
    · have h' : x 1 1 ≠ 0 := fun h' => by simp [hc, h'] at hdet
      nlinarith [mul_self_pos.2 h']
    · nlinarith [mul_self_pos.2 hc]

/-- The distance from `i` to its image in the entries. -/
theorem cosh_dist_smul_I (x : SL(2, ℝ)) :
    Real.cosh (dist (x • UpperHalfPlane.I) UpperHalfPlane.I) =
      (x 0 0 ^ 2 + x 0 1 ^ 2 + x 1 0 ^ 2 + x 1 1 ^ 2) / 2 := by
  have hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact x.2
  have hn : x 1 0 ^ 2 + x 1 1 ^ 2 ≠ 0 := by
    intro h
    have h1 : x 1 0 = 0 := by nlinarith
    have h2 : x 1 1 = 0 := by nlinarith
    simp [h1, h2] at hdet
  obtain ⟨hre, him⟩ := re_im_smul x UpperHalfPlane.I
  rw [UpperHalfPlane.cosh_dist', hre, him, UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  simp only [mul_zero, zero_add, mul_one, one_pow, sub_zero, add_comm (x 1 1 ^ 2)]
  field_simp
  linear_combination (-(x 0 0 * x 1 1 - x 0 1 * x 1 0 + 1)) * hdet

/-- The fixed point at infinity of a frame is bounded. -/
theorem abs_frame_le (hM : ∀ x ∈ B, Complex.normSq ((x • UpperHalfPlane.I : ℍ) : ℂ) ≤ M ^ 2)
    (hM0 : 0 ≤ M) (hg : g ∈ B) (hL : 1 < |L|)
    (hD : ((P⁻¹ * g * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![L, 0; 0, L⁻¹]) :
    |P 0 0| ≤ M * |P 1 0| ∧ |P 0 1| ≤ M * |P 1 1| := by
  have hL0 : L ≠ 0 := fun h => by simp [h] at hL; linarith
  have hpow : ∀ n : ℕ, ((P⁻¹ * g ^ n * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![L ^ n, 0; 0, (L ^ n)⁻¹] := by
    intro n
    induction n with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [show P⁻¹ * g ^ (k + 1) * P = (P⁻¹ * g ^ k * P) * (P⁻¹ * g * P) by
        rw [pow_succ]; group, Matrix.SpecialLinearGroup.coe_mul, ih, hD]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply_two, pow_succ, mul_comm]
  -- the rows of the powers, divided by the growing factor
  have key : ∀ (s : ℕ → SL(2, ℝ)) (p p' q q' : ℝ), (∀ n, s n ∈ B) →
      (∀ n, ∃ e : ℝ, e ^ 2 = (L ^ n) ^ 2 ∧
        s n 0 0 = p * q' * e - p' * q * e⁻¹ ∧ s n 0 1 = p * p' * (e⁻¹ - e) ∧
        s n 1 0 = q * q' * (e - e⁻¹) ∧ s n 1 1 = p * q' * e⁻¹ - p' * q * e) →
      p' ^ 2 + q' ^ 2 ≠ 0 → |p| ≤ M * |q| := by
    intro s p p' q q' hs he hne
    have hlim : Tendsto (fun n => ((L ^ n) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : |(L ^ 2)⁻¹| < 1 := by
        rw [abs_inv, abs_pow]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hL two_ne_zero)
      refine (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1).congr fun n => ?_
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    have hle : ∀ n, (p * q' - p' * q * ((L ^ n) ^ 2)⁻¹) ^ 2 +
        (p * p' * (((L ^ n) ^ 2)⁻¹ - 1)) ^ 2 ≤ M ^ 2 * ((q * q' * (1 - ((L ^ n) ^ 2)⁻¹)) ^ 2 +
          (p * q' * ((L ^ n) ^ 2)⁻¹ - p' * q) ^ 2) := by
      intro n
      obtain ⟨e, he2, h00, h01, h10, h11⟩ := he n
      have h := row_sq_le hM (hs n)
      rw [h00, h01, h10, h11] at h
      have he0 : e ≠ 0 := fun h0 =>
        pow_ne_zero 2 (pow_ne_zero n hL0) (by rw [← he2, h0]; ring)
      rw [← he2]
      refine le_of_mul_le_mul_left ?_ (pow_two_pos_of_ne_zero he0)
      refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
      · field_simp
      · field_simp
    have h := le_of_tendsto_of_tendsto'
      ((((tendsto_const_nhds (x := p * q')).sub ((tendsto_const_nhds (x := p' * q)).mul hlim)).pow
        2).add (((tendsto_const_nhds (x := p * p')).mul (hlim.sub_const 1)).pow 2))
      ((tendsto_const_nhds (x := M ^ 2)).mul
        ((((tendsto_const_nhds (x := q * q')).mul (tendsto_const_nhds.sub hlim)).pow 2).add
          ((((tendsto_const_nhds (x := p * q')).mul hlim).sub
            (tendsto_const_nhds (x := p' * q))).pow 2))) hle
    have h2 : p ^ 2 ≤ (M * q) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (by positivity) hne.symm)
      linarith
    rw [← abs_of_nonneg hM0, ← abs_mul]
    exact sq_le_sq.1 h2
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact P.2
  have hent : ∀ n : ℕ, ((g ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![P 0 0 * P 1 1 * L ^ n -
      P 0 1 * P 1 0 * (L ^ n)⁻¹, P 0 0 * P 0 1 * ((L ^ n)⁻¹ - L ^ n);
      P 1 0 * P 1 1 * (L ^ n - (L ^ n)⁻¹),
      P 0 0 * P 1 1 * (L ^ n)⁻¹ - P 0 1 * P 1 0 * L ^ n] := fun n => by
    conv_lhs => rw [show g ^ n = P * (P⁻¹ * g ^ n * P) * P⁻¹ by group]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hpow, coe_inv_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply_two] <;> ring
  refine ⟨key (fun n => g ^ n) (P 0 0) (P 0 1) (P 1 0) (P 1 1) (fun n => B.pow_mem hg n)
    (fun n => ⟨L ^ n, rfl, ?_⟩) ?_,
    key (fun n => (g ^ n)⁻¹) (P 0 1) (P 0 0) (P 1 1) (P 1 0)
      (fun n => B.inv_mem (B.pow_mem hg n)) (fun n => ⟨-(L ^ n), by ring, ?_⟩)
      ?_⟩
  · simp only [hent n]; simp
  · intro h
    have h1 : P 0 1 = 0 := by nlinarith
    have h2 : P 1 1 = 0 := by nlinarith
    simp [h1, h2] at hdet
  · simp only [coe_inv_two, hent n]
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro h
    have h1 : P 0 0 = 0 := by nlinarith
    have h2 : P 1 0 = 0 := by nlinarith
    simp [h1, h2] at hdet

/-- The lower left entry is nonzero, and the diagonal ones are bounded by it once the attracting
factor is at least two. -/
theorem abs_fixed_le (hM : ∀ x ∈ B, Complex.normSq ((x • UpperHalfPlane.I : ℍ) : ℂ) ≤ M ^ 2)
    (hM0 : 0 ≤ M) (hg : g ∈ B) (hL : 1 < |L|)
    (hD : ((P⁻¹ * g * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![L, 0; 0, L⁻¹]) :
    g 1 0 ≠ 0 ∧ (2 ≤ |L| → |g 0 0 / g 1 0| ≤ 2 * M ∧ |g 1 1 / g 1 0| ≤ 2 * M) := by
  obtain ⟨h1, h2⟩ := abs_frame_le hM hM0 hg hL hD
  have hL0 : L ≠ 0 := fun h => by simp [h] at hL; linarith
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact P.2
  have hh : P 1 0 ≠ 0 := fun h => by
    have : P 0 0 = 0 := abs_nonpos_iff.1 (by simpa [h] using h1)
    simp [h, this] at hdet
  have hk : P 1 1 ≠ 0 := fun h => by
    have : P 0 1 = 0 := abs_nonpos_iff.1 (by simpa [h] using h2)
    simp [h, this] at hdet
  have e : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * !![L, 0; 0, L⁻¹] * !![P 1 1, -P 0 1; -P 1 0, P 0 0] := by
    rw [← coe_inv_two, ← hD, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg Subtype.val (show g = P * (P⁻¹ * g * P) * P⁻¹ by group)
  have e00 : g 0 0 = P 0 0 * L * P 1 1 - P 0 1 * L⁻¹ * P 1 0 := by
    rw [e]; simp [mul_apply_two]; ring
  have e11 : g 1 1 = P 0 0 * L⁻¹ * P 1 1 - P 0 1 * L * P 1 0 := by
    rw [e]; simp [mul_apply_two]; ring
  have e10 : g 1 0 = P 1 0 * P 1 1 * (L - L⁻¹) := by
    rw [e]; simp [mul_apply_two]; ring
  have hLL : 0 < |L| - |L|⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hL
    linarith
  have hne : L - L⁻¹ ≠ 0 := fun h => by
    have h' := congrArg abs (sub_eq_zero.1 h)
    rw [abs_inv] at h'
    linarith
  refine ⟨by rw [e10]; exact mul_ne_zero (mul_ne_zero hh hk) hne, fun hL2 => ?_⟩
  have hle : |L| + |L|⁻¹ ≤ 2 * (|L| - |L|⁻¹) := by
    have : |L|⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hL2
    linarith
  have hden : |L| - |L|⁻¹ ≤ |L - L⁻¹| := by
    rw [← abs_inv]; exact abs_sub_abs_le_abs_sub _ _
  have hbound : ∀ r r' : ℝ, |r| ≤ |P 0 0 * P 1 1| * |L| + |P 0 1 * P 1 0| * |L|⁻¹ ∨
      |r| ≤ |P 0 0 * P 1 1| * |L|⁻¹ + |P 0 1 * P 1 0| * |L| →
      |r / g 1 0| ≤ 2 * M := fun r _ hr => by
    rw [abs_div, div_le_iff₀ (abs_pos.2 (by rw [e10]; exact mul_ne_zero (mul_ne_zero hh hk) hne)),
      e10, abs_mul]
    have b1 : |P 0 0 * P 1 1| ≤ M * |P 1 0 * P 1 1| := by
      rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have b2 : |P 0 1 * P 1 0| ≤ M * |P 1 0 * P 1 1| := by
      rw [abs_mul, abs_mul, mul_comm |P 1 0| |P 1 1|, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have hi : (0 : ℝ) ≤ |L|⁻¹ := inv_nonneg.2 (abs_nonneg L)
    have h0 : 0 ≤ M * |P 1 0 * P 1 1| := mul_nonneg hM0 (abs_nonneg _)
    have h3 : M * |P 1 0 * P 1 1| * (|L| + |L|⁻¹) ≤
        M * |P 1 0 * P 1 1| * (2 * |L - L⁻¹|) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    rcases hr with hr | hr <;>
      nlinarith [mul_le_mul_of_nonneg_right b1 (abs_nonneg L), mul_le_mul_of_nonneg_right b1 hi,
        mul_le_mul_of_nonneg_right b2 (abs_nonneg L), mul_le_mul_of_nonneg_right b2 hi]
  refine ⟨hbound _ 0 (Or.inl ?_), hbound _ 0 (Or.inr ?_)⟩
  · rw [e00, ← abs_inv, ← abs_mul, ← abs_mul]
    refine le_trans (abs_sub _ _) (le_of_eq ?_)
    congr 2 <;> ring
  · rw [e11, ← abs_inv, ← abs_mul, ← abs_mul]
    refine le_trans (abs_sub _ _) (le_of_eq ?_)
    congr 2 <;> ring

/-- For given trace and bound on the lower left entry all entries are bounded, when the first row
is bounded by the second. -/
theorem exists_entry_bound (τ C M : ℝ) : ∃ E : ℝ, ∀ a b c d : ℝ, a * d - b * c = 1 → a + d = τ →
    |c| ≤ C → a ^ 2 + b ^ 2 ≤ M ^ 2 * (c ^ 2 + d ^ 2) →
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ E := by
  set K := C ^ 2 * M ^ 2 with hK
  set A := 2 * |τ| + 2 + |C| + 20 * K with hA
  refine ⟨(M ^ 2 + 1) * (C ^ 2 + 2 * A ^ 2 + 2 * τ ^ 2), fun a b c d hdet htr hc hrow => ?_⟩
  have hτ := abs_nonneg τ
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg C) (sq_nonneg M)
  have hc2 : c ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hd : d = τ - a := by linarith
  have ha : |a| ≤ A := by
    by_contra hlt
    rw [not_le, hA] at hlt
    have hC0 : |C| ≤ |a| := by linarith
    have hbc : (a * d - 1) ^ 2 ≤ K * (C ^ 2 + d ^ 2) := by
      rw [show a * d - 1 = b * c by linarith, mul_pow, hK]
      refine le_trans (mul_le_mul (show b ^ 2 ≤ M ^ 2 * (c ^ 2 + d ^ 2) by linarith [sq_nonneg a])
        hc2 (sq_nonneg c) (by positivity)) ?_
      rw [show C ^ 2 * M ^ 2 * (C ^ 2 + d ^ 2) = M ^ 2 * (C ^ 2 + d ^ 2) * C ^ 2 by ring]
      gcongr
    have h1 : a ^ 2 / 2 ≤ |a * d - 1| := by
      have e1 : a * d - 1 = -(a ^ 2 - a * τ + 1) := by rw [hd]; ring
      rw [e1, abs_neg]
      refine le_trans ?_ (le_abs_self _)
      have := mul_le_mul_of_nonneg_left (show 2 * |τ| ≤ |a| by linarith [abs_nonneg C])
        (abs_nonneg a)
      linarith [abs_mul_abs_self a, le_abs_self (a * τ), abs_mul a τ, sq a]
    have h2 : d ^ 2 ≤ 4 * a ^ 2 := by
      rw [hd, ← sq_abs, ← sq_abs a]
      have h := pow_le_pow_left₀ (abs_nonneg (τ - a))
        (show |τ - a| ≤ 2 * |a| by linarith [abs_sub τ a, abs_nonneg C]) 2
      linarith [mul_pow (2 : ℝ) |a| 2]
    have h3 : C ^ 2 ≤ a ^ 2 := sq_le_sq.2 hC0
    have h4 : a ^ 2 * a ^ 2 ≤ a ^ 2 * (20 * K) := by
      have h := pow_le_pow_left₀ (by positivity) h1 2
      rw [sq_abs] at h
      linarith [mul_le_mul_of_nonneg_left (show C ^ 2 + d ^ 2 ≤ 5 * a ^ 2 by linarith) hK0]
    have h5 : 1 < |a| := by linarith [abs_nonneg C]
    have h6 := le_of_mul_le_mul_left h4 (by rw [← sq_abs a]; positivity)
    have h7 : |a| ≤ |a| ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (abs_nonneg a) h5.le
    linarith [sq_abs a, abs_nonneg C]
  have ha2 : a ^ 2 ≤ A ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hd2 : d ^ 2 ≤ 2 * A ^ 2 + 2 * τ ^ 2 := by rw [hd]; nlinarith [sq_nonneg (τ + a)]
  have h8 := mul_le_mul_of_nonneg_left (add_le_add hc2 hd2) (sq_nonneg M)
  linarith

/-- Among the conjugates of a matrix of `B` one has the least lower left entry. -/
theorem exists_least_conjugate
    (hM : ∀ x ∈ B, Complex.normSq ((x • UpperHalfPlane.I : ℍ) : ℂ) ≤ M ^ 2)
    (hfin : ∀ r : ℝ,
      {x : SL(2, ℝ) | x ∈ B ∧ dist (x • UpperHalfPlane.I) UpperHalfPlane.I ≤ r}.Finite)
    (hg : g ∈ B) :
    ∃ c ∈ B, ∀ x ∈ B, |(c * g * c⁻¹ : SL(2, ℝ)) 1 0| ≤
      |(x * g * x⁻¹ : SL(2, ℝ)) 1 0| := by
  set C := |g 1 0|
  set τ := (g : Matrix (Fin 2) (Fin 2) ℝ).trace
  obtain ⟨E, hE⟩ := exists_entry_bound τ C M
  have hS := hfin E
  have hbound : ∀ h ∈ B, (h : Matrix (Fin 2) (Fin 2) ℝ).trace = τ → |h 1 0| ≤ C →
      dist (h • UpperHalfPlane.I) UpperHalfPlane.I ≤ E := by
    intro h hh htr hc
    have h1 := hE _ _ _ _ (by rw [← Matrix.det_fin_two]; exact h.2)
      (by rw [← htr, Matrix.trace_fin_two]) hc (row_sq_le hM hh)
    have hcosh := cosh_dist_smul_I h
    set d := dist (h • UpperHalfPlane.I) UpperHalfPlane.I
    have h2 := Real.self_le_sinh_iff.2 (dist_nonneg (x := h • UpperHalfPlane.I)
      (y := UpperHalfPlane.I))
    have h3 := (Real.sinh_lt_cosh d).le
    linarith [Real.cosh_pos d]
  have hfin' : ({h : SL(2, ℝ) | ∃ x ∈ B, h = x * g * x⁻¹ ∧ |h 1 0| ≤ C}).Finite :=
    hS.subset fun h ⟨x, hx, he, hle⟩ =>
        ⟨by rw [he]; exact B.mul_mem (B.mul_mem hx hg) (B.inv_mem hx),
      hbound h (by rw [he]; exact B.mul_mem (B.mul_mem hx hg) (B.inv_mem hx)) (by
        rw [he, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]) hle⟩
  obtain ⟨h, ⟨c, hc, rfl, hle⟩, hmin⟩ := Set.exists_min_image _ (fun h : SL(2, ℝ) => |h 1 0|)
    hfin' ⟨g, 1, B.one_mem, by simp, le_rfl⟩
  refine ⟨c, hc, fun x hx => ?_⟩
  rcases le_total |(x * g * x⁻¹ : SL(2, ℝ)) 1 0| C with h1 | h1
  · exact hmin _ ⟨x, hx, rfl, h1⟩
  · exact hle.trans h1

/-- The line at `g ∞` over a hyperbolic `g` carries no crossing translate. -/
theorem eq_one_or_neg_one_of_smul_verticalLine
    (hne : ∀ x ∈ B, x = 1 ∨ x = -1 ∨ x 1 0 ≠ 0) (hg : g ∈ B) (hc : g 1 0 ≠ 0)
    (htr : (g : Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 0)
    (hfour : ∀ b ∈ B, 0 ≤ b 1 0 * (b * g : SL(2, ℝ)) 1 0 *
      ((g⁻¹ * b : SL(2, ℝ)) 1 0 * (g⁻¹ * b * g : SL(2, ℝ)) 1 0))
    {b : SL(2, ℝ)} (hb : b ∈ B) {s t : ℝ}
    (h : b • verticalLine (g 0 0 / g 1 0) s = verticalLine (g 0 0 / g 1 0) t) :
    b = 1 ∨ b = -1 := by
  set u := g 0 0 / g 1 0 with hu
  set y := Real.exp s
  have hy : 0 < y := Real.exp_pos s
  have hre := congrArg UpperHalfPlane.re h
  rw [(re_im_smul b _).1, re_verticalLine, re_verticalLine, im_verticalLine,
    div_eq_iff] at hre
  swap
  · intro h0
    have h1 : b 1 0 = 0 := by
      by_contra hb0
      nlinarith [mul_pos (mul_self_pos.2 hb0) (pow_pos (Real.exp_pos s) 2),
        sq_nonneg (b 1 0 * u + b 1 1)]
    have hdet : b 0 0 * b 1 1 - b 0 1 * b 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact b.2
    have h2 : b 1 1 = 0 := by rw [h1] at h0; nlinarith
    simp [h1, h2] at hdet
  have hdetg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  set S := b 1 0 with hS
  set F2 := (b * g : SL(2, ℝ)) 1 0 with hF2
  set F3 := (g⁻¹ * b : SL(2, ℝ)) 1 0 with hF3
  set F4 := (g⁻¹ * b * g : SL(2, ℝ)) 1 0 with hF4
  have key : F2 * F4 + g 1 0 ^ 2 * y ^ 2 * (S * F3) = 0 := by
    simp only [hS, hF2, hF3, hF4, Matrix.SpecialLinearGroup.coe_mul, coe_inv_two, mul_apply_two]
    simp
    rw [show g 0 0 = u * g 1 0 by rw [hu, div_mul_cancel₀ _ hc]]
    linear_combination (-g 1 0 ^ 3) * hre
  have h0 := hfour b hb
  have hzero : S * F3 = 0 ∧ F2 * F4 = 0 := by
    have e : F2 * F4 = -(g 1 0 ^ 2 * y ^ 2 * (S * F3)) := by linarith
    have h1 : S * F3 = 0 := by
      by_contra hne'
      have hc2 : 0 < g 1 0 ^ 2 * y ^ 2 * (S * F3) ^ 2 :=
        mul_pos (mul_pos (pow_two_pos_of_ne_zero hc) (pow_pos hy 2)) (pow_two_pos_of_ne_zero hne')
      have e' : S * F2 * (F3 * F4) = -(g 1 0 ^ 2 * y ^ 2 * (S * F3) ^ 2) := by
        linear_combination (S * F3) * e
      linarith
    exact ⟨h1, by rw [e, h1]; ring⟩
  rcases mul_eq_zero.1 hzero.1 with h1 | h1
  · rcases hne b hb with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h1 h'
  exfalso
  rcases mul_eq_zero.1 hzero.2 with h2 | h2 <;>
    rcases hne _ (B.mul_mem (B.inv_mem hg) hb) with h' | h' | h'
  all_goals first | exact h' h1 | skip
  · obtain rfl := inv_mul_eq_one.1 h'
    rw [hF2, Matrix.SpecialLinearGroup.coe_mul, mul_apply_two] at h2
    exact mul_ne_zero hc htr (by rw [Matrix.trace_fin_two]; linarith)
  · obtain rfl : b = -g := by rw [inv_mul_eq_iff_eq_mul] at h'; simpa using h'
    rw [hF2] at h2
    simp [mul_apply_two] at h2
    exact mul_ne_zero hc htr (by rw [Matrix.trace_fin_two]; linarith)
  · rw [hF4, h', one_mul] at h2
    exact hc h2
  · rw [hF4, h', neg_one_mul] at h2
    exact hc (by simpa using h2)

end LowDimensionalTopology.Lerf
