/-
The angle defect of a hyperbolic triangle in terms of the hyperbolic cosines of its sides.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The angle defect of a hyperbolic triangle

Let `a`, `b`, `c` be the hyperbolic cosines of the sides of a triangle, opposite the vertices `A`,
`B`, `C`, let `d` be the square root of `1 + 2abc - a² - b² - c²` and `S = 1 + a + b + c`. Then
`π` minus the sum of the three angles is `2 arctan (d / S)`: the product of the numbers
`bc - a + d i` for the three angles is a negative multiple of `(S - d i)²`. This defect is
additive when a side is halved: the numbers `S + d i` of the two halves multiply to a positive
multiple of that of the whole.

## Main definitions

* `LowDimensionalTopology.HyperbolicTriangle.gram`: the quantity `1 + 2abc - a² - b² - c²`.
* `LowDimensionalTopology.HyperbolicTriangle.defect`: the angle `2 arctan (√gram / (1 + a + b + c))`.
* `LowDimensionalTopology.HyperbolicTriangle.angle`: the angle opposite `a`, by the law of cosines.

## Main results

* `LowDimensionalTopology.HyperbolicTriangle.pi_sub_angle_sum`: `π` minus the angle sum is the defect.
* `LowDimensionalTopology.HyperbolicTriangle.defect_bisect`: additivity when a side is halved.
* `LowDimensionalTopology.HyperbolicTriangle.sqrt_gram_le_defect`: for short sides the root of `gram` is at
  most a multiple of the defect.
-/

open Real

noncomputable section

namespace LowDimensionalTopology.HyperbolicTriangle

/-- Minus the Lorentz Gram determinant of three points at mutual `cosh` distances `a`, `b`, `c`. -/
def gram (a b c : ℝ) : ℝ := 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2

/-- The defect of a triangle with `cosh` side lengths `a`, `b`, `c`. -/
def defect (a b c : ℝ) : ℝ := 2 * arctan (√(gram a b c) / (1 + a + b + c))

/-- The angle opposite `a` in a triangle with `cosh` side lengths `a`, `b`, `c`. -/
def angle (a b c : ℝ) : ℝ := arccos ((b * c - a) / (√(b ^ 2 - 1) * √(c ^ 2 - 1)))

theorem gram_rotate (a b c : ℝ) : gram b c a = gram a b c := by
  simp only [gram]; ring

theorem gram_swap (a b c : ℝ) : gram a c b = gram a b c := by
  simp only [gram]; ring

theorem defect_rotate (a b c : ℝ) : defect b c a = defect a b c := by
  simp only [defect, gram_rotate, show 1 + b + c + a = 1 + a + b + c by ring]

theorem defect_swap (a b c : ℝ) : defect a c b = defect a b c := by
  simp only [defect, gram_swap, show 1 + a + c + b = 1 + a + b + c by ring]

/-- The square of `1 + a + b + c` and the Gram quantity add up to `2 (1+a) (1+b) (1+c)`. -/
theorem sq_add_gram (a b c : ℝ) :
    (1 + a + b + c) ^ 2 + gram a b c = 2 * (1 + a) * (1 + b) * (1 + c) := by
  simp only [gram]; ring

theorem defect_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ defect a b c :=
  mul_nonneg zero_le_two (arctan_nonneg.2 (div_nonneg (sqrt_nonneg _) (by linarith)))

/-- The Gram quantity of a half of a triangle cut along a median. -/
theorem gram_bisect {a b c s : ℝ} (hs : s ≠ 0) (h : s ^ 2 = 2 * (1 + a)) :
    gram (s / 2) ((b + c) / s) c = gram a b c / s ^ 2 := by
  simp only [gram]
  field_simp
  rw [h]
  ring

/-- **The defect is additive when a side is halved.** With `s² = 2 (1 + a)` the halves have sides
`s/2`, `(b+c)/s`, `c` and `s/2`, `(b+c)/s`, `b`. -/
theorem defect_bisect {a b c s : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hg : 0 ≤ gram a b c) (hs : 0 < s) (h : s ^ 2 = 2 * (1 + a)) :
    defect (s / 2) ((b + c) / s) c + defect (s / 2) ((b + c) / s) b = defect a b c := by
  set S := 1 + a + b + c with hS
  set d := √(gram a b c) with hd
  have hd2 : d ^ 2 = gram a b c := sq_sqrt hg
  have key : ∀ x y : ℝ, x + y = b + c → gram a x y = gram a b c → 0 ≤ y →
      √(gram (s / 2) ((x + y) / s) y) / (1 + s / 2 + (x + y) / s + y) =
        d / (S + s * (1 + y)) := by
    intro x y hxy hxyg hy
    rw [gram_bisect hs.ne' h, hxyg, sqrt_div' _ (sq_nonneg s), sqrt_sq hs.le, ← hd, hxy, div_div]
    congr 1
    rw [hS]
    field_simp
    linarith
  have e1 := key b c rfl rfl (by linarith)
  have e2 := key c b (add_comm c b) (gram_swap a b c) (by linarith)
  rw [add_comm c b] at e2
  have hS0 : 0 < S := by rw [hS]; linarith
  have hu : 0 < S + s * (1 + c) := by positivity
  have hv : 0 < S + s * (1 + b) := by positivity
  have hden : (S + s * (1 + c)) * (S + s * (1 + b)) - d ^ 2 =
      S * (2 * S + s * ((1 + b) + (1 + c))) := by
    have h1 := sq_add_gram a b c
    rw [← hd2, ← hS] at h1
    linear_combination (-1 : ℝ) * h1 + (1 + b) * (1 + c) * h
  have hlt : d / (S + s * (1 + c)) * (d / (S + s * (1 + b))) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity), ← sub_pos, ← sq, hden]
    positivity
  simp only [defect]
  rw [e1, e2, ← mul_add, arctan_add hlt, ← hd, ← hS]
  congr 2
  rw [div_mul_div_comm, div_add_div _ _ hu.ne' hv.ne',
    one_sub_div (mul_pos hu hv).ne', ← sq, hden]
  field_simp
  ring

/-- `x / (1 + x²) ≤ arctan x` for `x ≥ 0`. -/
theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x := by
  have h1 : x / (1 + x ^ 2) = sin (arctan x) * cos (arctan x) := by
    rw [sin_arctan, cos_arctan, div_mul_div_comm, mul_one, mul_self_sqrt (by positivity)]
  have h0 : 0 ≤ arctan x := arctan_nonneg.2 hx
  rw [h1]
  exact (mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi h0
    (by linarith [arctan_lt_pi_div_two x, pi_pos])) (cos_le_one _)).trans (Real.sin_le h0)

/-- For sides with `cosh` at most two the root of `gram` is at most fourteen times the defect. -/
theorem sqrt_gram_le_defect {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ha' : a ≤ 2)
    (hb' : b ≤ 2) (hc' : c ≤ 2) (hg : 0 ≤ gram a b c) :
    √(gram a b c) ≤ 14 * defect a b c := by
  set S := 1 + a + b + c with hS
  set d := √(gram a b c) with hd
  have hd0 : 0 ≤ d := sqrt_nonneg _
  have hS4 : 4 ≤ S := by rw [hS]; linarith
  have hS7 : S ≤ 7 := by rw [hS]; linarith
  have hbound : S ^ 2 + d ^ 2 ≤ 4 * S ^ 2 := by
    have h1 := sq_add_gram a b c
    rw [← hS] at h1
    rw [hd, sq_sqrt hg, h1]
    have h54 : 2 * (1 + a) * (1 + b) * (1 + c) ≤ 2 * 3 * 3 * 3 := by
      gcongr <;> linarith
    nlinarith
  have hθ : d / (4 * S) ≤ arctan (d / S) := by
    refine le_trans ?_ (div_one_add_sq_le_arctan (by positivity))
    rw [div_pow, one_add_div (by positivity), div_div_div_eq, div_le_div_iff₀ (by positivity)
      (by positivity)]
    calc d * (S * (S ^ 2 + d ^ 2)) ≤ d * (S * (4 * S ^ 2)) := by gcongr
      _ = d * S ^ 2 * (4 * S) := by ring
  simp only [defect, ← hd, ← hS]
  rw [div_le_iff₀ (by positivity)] at hθ
  nlinarith [arctan_nonneg.2 (div_nonneg hd0 (by linarith : (0 : ℝ) ≤ S))]

private theorem sqrt_sq_sub_one_pos {b : ℝ} (hb : 1 < b) : 0 < √(b ^ 2 - 1) :=
  sqrt_pos.2 (by nlinarith)

/-- The cosine and the sine of the angle opposite `a`. -/
theorem cos_sin_angle {a b c : ℝ} (hb : 1 < b) (hc : 1 < c) (hg : 0 ≤ gram a b c) :
    cos (angle a b c) = (b * c - a) / (√(b ^ 2 - 1) * √(c ^ 2 - 1)) ∧
      sin (angle a b c) = √(gram a b c) / (√(b ^ 2 - 1) * √(c ^ 2 - 1)) := by
  set r := √(b ^ 2 - 1) * √(c ^ 2 - 1) with hr
  have hr0 : 0 < r := mul_pos (sqrt_sq_sub_one_pos hb) (sqrt_sq_sub_one_pos hc)
  have hr2 : r ^ 2 = (b * c - a) ^ 2 + gram a b c := by
    rw [hr, mul_pow, sq_sqrt (by nlinarith : 0 ≤ b ^ 2 - 1),
      sq_sqrt (by nlinarith : 0 ≤ c ^ 2 - 1)]
    simp only [gram]; ring
  have habs : |b * c - a| ≤ r := abs_le_of_sq_le_sq (by linarith) hr0.le
  obtain ⟨h1, h2⟩ := abs_le.1 habs
  refine ⟨cos_arccos ?_ ?_, ?_⟩
  · rw [le_div_iff₀ hr0]; linarith
  · rw [div_le_iff₀ hr0]; linarith
  · rw [angle, sin_arccos, ← hr, div_pow, one_sub_div (by positivity), hr2,
      add_sub_cancel_left, ← hr2, sqrt_div hg, sqrt_sq hr0.le]

/-- Two angles add up to at most `π`. -/
theorem angle_add_angle_le {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hg : 0 ≤ gram a b c) : angle a b c + angle b c a ≤ π := by
  obtain ⟨hA, -⟩ := cos_sin_angle hb hc hg
  obtain ⟨hB, -⟩ := cos_sin_angle hc ha (by rwa [gram_rotate])
  have hsa := sqrt_sq_sub_one_pos ha
  have hsb := sqrt_sq_sub_one_pos hb
  have hsc := sqrt_sq_sub_one_pos hc
  have key : ∀ a b : ℝ, 1 < a → 1 < b → 0 ≤ gram a b c → b * c - a < 0 →
      0 ≤ (b * c - a) * √(a ^ 2 - 1) + (c * a - b) * √(b ^ 2 - 1) := by
    intro a b ha hb hg hn
    have hba : b ≤ a := by nlinarith
    have hp : 0 ≤ c * a - b := by nlinarith
    have hsq : (-(b * c - a) * √(a ^ 2 - 1)) ^ 2 ≤ ((c * a - b) * √(b ^ 2 - 1)) ^ 2 := by
      have e : (c * a - b) ^ 2 * (b ^ 2 - 1) - (b * c - a) ^ 2 * (a ^ 2 - 1) =
          gram a b c * (a ^ 2 - b ^ 2) := by
        simp only [gram]; ring
      rw [mul_pow, mul_pow, sq_sqrt (by nlinarith : 0 ≤ a ^ 2 - 1),
        sq_sqrt (by nlinarith : 0 ≤ b ^ 2 - 1), neg_sq]
      nlinarith [mul_nonneg hg (by nlinarith : 0 ≤ a ^ 2 - b ^ 2)]
    nlinarith [(abs_le_of_sq_le_sq' hsq (mul_nonneg hp (sqrt_nonneg _))).2]
  have hsum : 0 ≤ (b * c - a) * √(a ^ 2 - 1) + (c * a - b) * √(b ^ 2 - 1) := by
    rcases lt_or_ge (b * c - a) 0 with h | h
    · exact key a b ha hb hg h
    rcases lt_or_ge (c * a - b) 0 with h' | h'
    · have := key b a hb ha (by rwa [show gram b a c = gram a b c by simp only [gram]; ring])
        (by linarith [mul_comm c a])
      linarith [mul_comm c a, mul_comm c b, mul_comm (√(a ^ 2 - 1)) (b * c - a)]
    · positivity
  have hcos : 0 ≤ cos (angle a b c) + cos (angle b c a) := by
    rw [hA, hB]
    have e : (b * c - a) / (√(b ^ 2 - 1) * √(c ^ 2 - 1)) +
        (c * a - b) / (√(c ^ 2 - 1) * √(a ^ 2 - 1)) =
        ((b * c - a) * √(a ^ 2 - 1) + (c * a - b) * √(b ^ 2 - 1)) /
          (√(a ^ 2 - 1) * √(b ^ 2 - 1) * √(c ^ 2 - 1)) := by
      field_simp
    rw [e]
    positivity
  by_contra hlt
  have h1 : cos (angle a b c) < cos (π - angle b c a) :=
    cos_lt_cos_of_nonneg_of_le_pi (sub_nonneg.2 (arccos_le_pi _)) (arccos_le_pi _)
      (by linarith)
  rw [cos_pi_sub] at h1
  linarith

open Complex in
/-- **The defect is `π` minus the angle sum.** -/
theorem pi_sub_angle_sum {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hg : 0 ≤ gram a b c) :
    π - (angle a b c + angle b c a + angle c a b) = defect a b c := by
  set d := √(gram a b c) with hd
  have hd2 : d ^ 2 = gram a b c := sq_sqrt hg
  set S := 1 + a + b + c with hS
  have hS0 : 0 < S := by rw [hS]; linarith
  set t := arctan (d / S) with ht
  set σ := angle a b c + angle b c a + angle c a b with hσ
  have hsa := sqrt_sq_sub_one_pos ha
  have hsb := sqrt_sq_sub_one_pos hb
  have hsc := sqrt_sq_sub_one_pos hc
  -- the three unit complex numbers
  have hexp : ∀ x y z : ℝ, 1 < y → 1 < z → gram x y z = gram a b c →
      Complex.exp (angle x y z * I) =
        ((y * z - x : ℝ) + (d : ℝ) * I) / ((√(y ^ 2 - 1) * √(z ^ 2 - 1) : ℝ) : ℂ) := by
    intro x y z hy hz hxyz
    obtain ⟨h1, h2⟩ := cos_sin_angle hy hz (hxyz ▸ hg)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2, hxyz, ← hd]
    push_cast
    ring
  have hprod : ((b * c - a : ℝ) + (d : ℝ) * I) * ((c * a - b : ℝ) + (d : ℝ) * I) *
      ((a * b - c : ℝ) + (d : ℝ) * I) =
      (-((a - 1) * (b - 1) * (c - 1) / 2) : ℝ) * ((S : ℝ) - (d : ℝ) * I) ^ 2 := by
    set K := (a - 1) * (b - 1) * (c - 1) / 2 with hK
    rw [sq]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      simp only [gram] at hd2
    · rw [hK, hS]
      linear_combination
        (-((b * c - a) + (c * a - b) + (a * b - c)) - (a - 1) * (b - 1) * (c - 1) / 2) * hd2
    · rw [hK, hS]
      linear_combination (-d) * hd2
  have hZ : ∀ x : ℝ, x = d / S → ((S : ℝ) - (d : ℝ) * I : ℂ) =
      (S * √(1 + x ^ 2) : ℝ) * Complex.exp ((-arctan x : ℝ) * I) := by
    intro x hx
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      cos_arctan, sin_arctan]
    have h1 : √(1 + x ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    have h2 : (x : ℂ) * S = d := by
      rw [← Complex.ofReal_mul, hx, div_mul_cancel₀ _ hS0.ne']
    have h1' : ((√(1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
    push_cast
    field_simp
    linear_combination I * h2
  set K := (a - 1) * (b - 1) * (c - 1) / 2 * (S * √(1 + (d / S) ^ 2)) ^ 2 /
    ((√(b ^ 2 - 1) * √(c ^ 2 - 1)) * (√(c ^ 2 - 1) * √(a ^ 2 - 1)) *
      (√(a ^ 2 - 1) * √(b ^ 2 - 1))) with hK
  have hK0 : 0 < K := by
    have : 0 < a - 1 := by linarith
    have : 0 < b - 1 := by linarith
    have : 0 < c - 1 := by linarith
    positivity
  have hmain : Complex.exp ((σ + 2 * t : ℝ) * I) = ((-K : ℝ) : ℂ) := by
    have e : Complex.exp ((σ : ℝ) * I) =
        ((-K : ℝ) : ℂ) * Complex.exp ((-(2 * t) : ℝ) * I) := by
      rw [hσ]
      push_cast
      rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, hexp a b c hb hc rfl,
        hexp b c a hc ha (gram_rotate a b c),
        hexp c a b ha hb (by rw [gram_rotate, gram_rotate]), div_mul_div_comm, div_mul_div_comm,
        hprod, hZ _ rfl, mul_pow, ← Complex.exp_nat_mul, hK]
      push_cast
      ring_nf
      rw [ht]
      ring_nf
    push_cast at e ⊢
    rw [add_mul, Complex.exp_add, e, mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hmain
  simp only [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos hK0] at hnorm
  rw [← hnorm] at hmain
  have hcos : Real.cos (σ + 2 * t) = -1 := by
    have h := congrArg Complex.re hmain
    rw [Complex.exp_ofReal_mul_I_re] at h
    simpa using h
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hcos
  have ht0 : 0 ≤ t := arctan_nonneg.2 (by positivity)
  have ht1 : t < π / 2 := arctan_lt_pi_div_two _
  have hlow : 0 ≤ σ := by
    rw [hσ]; exact add_nonneg (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) (arccos_nonneg _)
  have hup : σ ≤ 2 * π := by
    have := angle_add_angle_le ha hb hc hg
    have : angle c a b ≤ π := arccos_le_pi _
    rw [hσ]; linarith
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < (k : ℝ) := by
      by_contra h
      nlinarith [not_lt.1 h, pi_pos]
    have h2 : (k : ℝ) < 1 := by
      by_contra h
      nlinarith [not_lt.1 h, pi_pos]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  simp only [defect, ← hd, ← hS, ← ht]
  linarith

end LowDimensionalTopology.HyperbolicTriangle
