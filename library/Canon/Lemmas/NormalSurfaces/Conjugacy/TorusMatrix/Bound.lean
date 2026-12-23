/-
Short vectors in an orbit of an invertible two by two integer matrix.
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short vectors of invertible two by two integer matrices

For a matrix `N` with rows `(a, b)`, `(c, e)` and a vector `v` no longer than `N v` and
`(t - N) v`, `t` the trace, the entries of `v` are bounded by `det (v, N v)`, unless that
vanishes.  For `t = ±2` this is by the identity of Lagrange; for `|t| < 2` or `N` an involution the
form `det (v, N v)` is definite or a product of two linear factors; otherwise the components of
`N v` and of `(t - N) v` along `v` would add up to `t` times that of `v`, have product about
`det N` times its square and be at least as large as it, which is impossible.

## Main results

* `NormalSurfaces.Conjugacy.vector_bound`: the bound on a shortest vector of an orbit.
-/

namespace NormalSurfaces.Conjugacy

section Bound

variable {a b c e x y p q m L : ℤ}

/-- An integer is at most its square in absolute value. -/
theorem abs_le_sq (z : ℤ) : |z| ≤ z ^ 2 := by
  rw [← sq_abs]; exact Int.le_self_sq _

/-- Two numbers of size at least about `V`, with product about `d * V ^ 2`, do not add up to
three times `V` if `d = 1`, nor to `V` if `d = -1`. -/
theorem spread_false {A B V R d : ℤ} (hR : 0 ≤ R) (hV : 4 * R < V) (hA : V - R ≤ |A|)
    (hB : V - R ≤ |B|) (hlo : d * V ^ 2 - R * V ≤ A * B) (hhi : A * B ≤ d * V ^ 2 + R * V)
    (h : d = 1 ∧ 3 * V ≤ |A + B| ∨ d = -1 ∧ V ≤ |A + B|) : False := by
  have hVR : 0 ≤ V - R := by linarith
  have h4 : 4 * R * V < V * V := mul_lt_mul_of_pos_right hV (by linarith)
  have hRR : R * R ≤ R * V := mul_le_mul_of_nonneg_left (by linarith) hR
  have hRV : 0 ≤ R * V := mul_nonneg hR (by linarith)
  have hprod : 0 ≤ (|A| - (V - R)) * (|B| - (V - R)) :=
    mul_nonneg (by linarith) (by linarith)
  rcases h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · have hpos : 0 ≤ A * B := by nlinarith
    rw [← abs_of_nonneg hpos, abs_mul] at hhi
    have h3 := mul_le_mul_of_nonneg_left (hs.trans (abs_add_le A B)) hVR
    nlinarith
  · have hneg : A * B ≤ 0 := by nlinarith
    have hd' : |A + B| = |(|A| - |B|)| := by
      rcases mul_nonpos_iff.1 hneg with ⟨u, w⟩ | ⟨u, w⟩
      · rw [abs_of_nonneg u, abs_of_nonpos w, sub_neg_eq_add]
      · rw [abs_of_nonpos u, abs_of_nonneg w, ← neg_add', abs_neg]
    rw [hd'] at hs
    have hab : |A| * |B| = -(A * B) := by rw [← abs_mul, abs_of_nonpos hneg]
    rcases le_abs.1 hs with hs | hs
    · have h5 : (2 * V - R) * (V - R) ≤ |A| * |B| :=
        mul_le_mul (by linarith) hB hVR (abs_nonneg A)
      nlinarith
    · have h5 : (V - R) * (2 * V - R) ≤ |A| * |B| :=
        mul_le_mul hA (by linarith) (by linarith) (abs_nonneg A)
      nlinarith

/-- A hyperbolic matrix: a vector not longer than its two neighbours in the orbit is short. -/
theorem hyperbolic_bound (hd : a * e - b * c = 1 ∨ a * e - b * c = -1)
    (ht1 : a * e - b * c = 1 → 3 ≤ |a + e|) (ht2 : a * e - b * c = -1 → a + e ≠ 0)
    (hp : p = a * x + b * y) (hq : q = c * x + e * y) (hm : m = x * q - y * p)
    (hL : |a| + |b| + |c| + |e| ≤ L)
    (h1 : x * x + y * y ≤ p * p + q * q)
    (h2 : x * x + y * y ≤
      ((a + e) * x - p) * ((a + e) * x - p) + ((a + e) * y - q) * ((a + e) * y - q)) :
    x * x + y * y ≤ 4 * (|m| * (L + 1)) := by
  obtain ⟨ha, hb, hc, he⟩ : 0 ≤ |a| ∧ 0 ≤ |b| ∧ 0 ≤ |c| ∧ 0 ≤ |e| :=
    ⟨abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e⟩
  have hxx := mul_self_nonneg x
  have hyy := mul_self_nonneg y
  have hxy : |x * y| ≤ x * x + y * y := abs_le.2 ⟨by nlinarith only [mul_self_nonneg (x + y),
    hxx, hyy], by nlinarith only [mul_self_nonneg (x - y), hxx, hyy]⟩
  have hh : |x * (-a * y + b * x) + y * (-c * y + e * x)| ≤ L * (x * x + y * y) := by
    rw [show x * (-a * y + b * x) + y * (-c * y + e * x) =
      b * (x * x) + (e - a) * (x * y) + (-c) * (y * y) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul (e - a), abs_mul (-c), abs_of_nonneg hxx, abs_of_nonneg hyy, abs_neg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (add_nonneg hxx hyy))
    have u1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hyy : x * x ≤ x * x + y * y) hb
    have u2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hxx : y * y ≤ x * x + y * y) hc
    have u3 := mul_le_mul (abs_sub e a) hxy (abs_nonneg (x * y)) (add_nonneg he ha)
    linarith
  have key : (x * p + y * q) * ((a + e) * (x * x + y * y) - (x * p + y * q)) -
      (a * e - b * c) * (x * x + y * y) ^ 2 =
      m * (x * (-a * y + b * x) + y * (-c * y + e * x)) := by rw [hm, hp, hq]; ring
  have hmh := mul_le_mul_of_nonneg_left hh (abs_nonneg m)
  rw [← abs_mul, ← key, abs_le] at hmh
  by_contra hbig
  rw [not_le] at hbig
  have hL0 : 0 ≤ L := by linarith
  have hmR : |m| ≤ |m| * (L + 1) := le_mul_of_one_le_right (abs_nonneg m) (by linarith)
  have hR : 0 ≤ |m| * (L + 1) := mul_nonneg (abs_nonneg m) (by linarith)
  have big : ∀ Z P, P * (x * x + y * y) = Z ^ 2 + m ^ 2 → x * x + y * y ≤ P →
      x * x + y * y - |m| * (L + 1) ≤ |Z| := fun Z P hP hVP => by
    have hVm : |m| ≤ x * x + y * y := by linarith
    have h3 := mul_le_mul_of_nonneg_right hVP (add_nonneg hxx hyy)
    have h4 : (x * x + y * y - |m|) ^ 2 ≤ Z ^ 2 := by
      nlinarith only [h3, hP, hVm, sq_abs m, abs_nonneg m]
    have := sq_le_sq.1 h4
    rw [abs_of_nonneg (sub_nonneg.2 hVm)] at this
    linarith
  refine spread_false hR hbig
    (big (x * p + y * q) _ (by rw [hm]; ring) h1)
    (big ((a + e) * (x * x + y * y) - (x * p + y * q)) _ (by rw [hm]; ring) h2)
    (d := a * e - b * c) (by nlinarith only [hmh.1, abs_nonneg m, hxx, hyy])
    (by nlinarith only [hmh.2, abs_nonneg m, hxx, hyy]) ?_
  rw [add_sub_cancel, abs_mul, abs_of_nonneg (add_nonneg hxx hyy)]
  rcases hd with hd | hd
  · exact Or.inl ⟨hd, mul_le_mul_of_nonneg_right (ht1 hd) (add_nonneg hxx hyy)⟩
  · exact Or.inr ⟨hd, le_mul_of_one_le_left (add_nonneg hxx hyy) (Int.one_le_abs (ht2 hd))⟩

/-- An elliptic matrix: its form is definite. -/
theorem elliptic_bound (hd : a * e - b * c = 1) (ht : |a + e| < 2) (hm : m = c * (x * x) +
    (e - a) * (x * y) - b * (y * y)) (hm' : |m| ≤ 2 * L) (hL : |a| + |b| + |c| + |e| ≤ L) :
    |x| ≤ 25 * L ^ 3 ∧ |y| ≤ 25 * L ^ 3 := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_zero] at hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ht
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  have key : (2 * c * x + (e - a) * y) ^ 2 + (4 - (a + e) ^ 2) * y ^ 2 = 4 * c * m := by
    rw [hm]; linear_combination (4 * y ^ 2) * (-hd)
  have hD : 1 ≤ 4 - (a + e) ^ 2 := by nlinarith
  have hc0 : |c| ≤ L := by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg e]
  have hL1 : 1 ≤ L := le_trans (Int.one_le_abs hc) hc0
  have hcm : 4 * c * m ≤ 8 * L ^ 2 := by
    nlinarith [le_abs_self (c * m), abs_mul c m,
      mul_le_mul hc0 hm' (abs_nonneg m) (by linarith)]
  have hy : |y| ≤ 8 * L ^ 2 := by
    nlinarith [abs_le_sq y, sq_nonneg (2 * c * x + (e - a) * y), sq_nonneg y]
  have hz : |2 * c * x + (e - a) * y| ≤ 8 * L ^ 2 := by
    nlinarith [abs_le_sq (2 * c * x + (e - a) * y), sq_nonneg y]
  have hea : |e - a| ≤ L := (abs_sub e a).trans (by linarith [abs_nonneg b, abs_nonneg c])
  have h2 : 2 * |x| ≤ |2 * c * x| := by
    rw [abs_mul, abs_mul, abs_two]; nlinarith [Int.one_le_abs hc, abs_nonneg x]
  have h3 : |2 * c * x| ≤ |2 * c * x + (e - a) * y| + |(e - a) * y| := by
    simpa using abs_sub (2 * c * x + (e - a) * y) ((e - a) * y)
  rw [abs_mul (e - a)] at h3
  have h4 := mul_le_mul hea hy (abs_nonneg y) (by linarith)
  constructor <;> nlinarith [abs_nonneg x]

/-- An involution: its form is a product of two linear factors. -/
theorem involution_bound (hd : a * e - b * c = -1) (ht : a + e = 0) (hm : m = c * (x * x) +
    (e - a) * (x * y) - b * (y * y)) (hm0 : m ≠ 0) (hm' : |m| ≤ 2 * L)
    (hL : |a| + |b| + |c| + |e| ≤ L) :
    |x| ≤ 25 * L ^ 3 ∧ |y| ≤ 25 * L ^ 3 := by
  obtain rfl : e = -a := by linarith
  rw [abs_neg] at hL
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hL1 : 1 ≤ L := by nlinarith [Int.one_le_abs hm0]
  by_cases hc0 : c = 0
  · subst hc0
    have hm2 : m = y * (-2 * a * x - b * y) := by rw [hm]; ring
    have hy1 := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ hm2.symm)
    have hy2 := Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm2.symm)
    have hy : |y| ≤ |m| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hm0) hy1
    have hz : |-2 * a * x - b * y| ≤ |m| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hm0) hy2
    have haa : 1 ≤ |a| := Int.one_le_abs (by rintro rfl; simp at hd)
    have h2 : 2 * |x| ≤ |2 * a * x| := by
      rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg x]
    have h3 : |2 * a * x| ≤ |-2 * a * x - b * y| + |b * y| := by
      have := abs_add_le (-2 * a * x - b * y) (b * y)
      rwa [sub_add_cancel, show -2 * a * x = -(2 * a * x) by ring, abs_neg,
        show -(2 * a * x) - b * y = -2 * a * x - b * y by ring] at this
    rw [abs_mul b] at h3
    have h4 := mul_le_mul (show |b| ≤ L by linarith) hy (abs_nonneg y) (by linarith)
    have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left hm' (show (0 : ℤ) ≤ L by linarith)
    constructor <;> linarith
  · have key : (c * x - a * y - y) * (c * x - a * y + y) = c * m := by
      rw [hm]; linear_combination (-(y ^ 2)) * hd
    have hcm : c * m ≠ 0 := mul_ne_zero hc0 hm0
    have u1 : |c * x - a * y - y| ≤ |c * m| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hcm)
        (Int.natAbs_dvd_natAbs.2 (Dvd.intro _ key))
    have u2 : |c * x - a * y + y| ≤ |c * m| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hcm)
        (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ key))
    have hcmL : |c * m| ≤ 2 * L ^ 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul (show |c| ≤ L by linarith) hm' (abs_nonneg m)
        (by linarith)]
    obtain ⟨u1l, u1r⟩ := abs_le.1 (u1.trans hcmL)
    obtain ⟨u2l, u2r⟩ := abs_le.1 (u2.trans hcmL)
    have hy : |y| ≤ 2 * L ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hw : |c * x - a * y| ≤ 2 * L ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : |c * x| ≤ |c * x - a * y| + |a * y| := by
      simpa using abs_add_le (c * x - a * y) (a * y)
    have h2 : |x| ≤ |c * x| := by
      rw [abs_mul]; nlinarith [Int.one_le_abs hc0, abs_nonneg x]
    rw [abs_mul a] at h3
    have h4 := mul_le_mul (show |a| ≤ L by linarith) hy (abs_nonneg y) (by linarith)
    constructor <;> nlinarith [abs_nonneg x]

/-- A parabolic matrix `s + n`, with `n` nilpotent: a vector not longer than `v + n v` and
`v - n v` is short. -/
theorem parabolic_bound (hnil : a * a + b * c = 0) (hp : p = a * x + b * y)
    (hq : q = c * x - a * y) (hm : m = x * q - y * p) (hm0 : m ≠ 0) (hm' : |m| ≤ 2 * L)
    (hL : |a| + |b| + |c| ≤ L)
    (h1 : x * x + y * y ≤ (x + p) * (x + p) + (y + q) * (y + q))
    (h2 : x * x + y * y ≤ (x - p) * (x - p) + (y - q) * (y - q)) :
    x * x + y * y ≤ 100 * L ^ 6 := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hL1 : 1 ≤ L := by nlinarith [Int.one_le_abs hm0]
  have hcm : ∀ z : ℤ, |z| ≤ L → |z * m| ≤ 2 * L ^ 2 := fun z hz => by
    rw [abs_mul]
    have := mul_le_mul hz hm' (abs_nonneg m) (by linarith)
    linarith
  have hn : p * p + q * q ≤ 4 * L ^ 4 + 4 * L ^ 2 := by
    by_cases hc0 : c = 0
    · subst hc0
      obtain rfl : a = 0 := by simpa [mul_self_eq_zero] using hnil
      have e1 : p * p + q * q = -(b * m) := by rw [hm, hp, hq]; ring
      rw [e1]
      have := neg_le_abs (b * m)
      have := hcm b (by linarith)
      have h4 : (0 : ℤ) ≤ L ^ 4 := by positivity
      have h2' : (0 : ℤ) ≤ L ^ 2 := by positivity
      linarith
    · have e2 : q * q = c * m := by rw [hm, hp, hq]; linear_combination (y ^ 2) * hnil
      have e3 : c * p = a * q := by rw [hp, hq]; linear_combination y * hnil
      have hq2 : q * q ≤ 2 * L ^ 2 := by
        rw [e2]; exact (le_abs_self _).trans (hcm c (by linarith))
      have h5 : p * p ≤ (a * q) * (a * q) := by
        rw [← e3]
        have hc1 : 1 ≤ c * c := by
          rw [← abs_mul_abs_self c]; nlinarith only [Int.one_le_abs hc0]
        nlinarith only [mul_le_mul_of_nonneg_right hc1 (mul_self_nonneg p)]
      have haL : a * a ≤ L ^ 2 := by
        rw [← abs_mul_abs_self a, sq]; exact mul_le_mul (by linarith) (by linarith) ha (by linarith)
      have h6 := mul_le_mul haL hq2 (mul_self_nonneg q) (sq_nonneg L)
      have h7 : (0 : ℤ) ≤ L ^ 4 := by positivity
      nlinarith only [h5, h6, h7, hq2, sq_nonneg L]
  have lag : (x * x + y * y) * (p * p + q * q) = (x * p + y * q) ^ 2 + m ^ 2 := by rw [hm]; ring
  have hR : 1 ≤ p * p + q * q := by
    by_contra h0
    have hp0 : p * p = 0 := by linarith [mul_self_nonneg q, mul_self_nonneg p]
    have hq0 : q * q = 0 := by linarith [mul_self_nonneg q, mul_self_nonneg p]
    exact hm0 (by rw [hm, mul_self_eq_zero.1 hp0, mul_self_eq_zero.1 hq0]; ring)
  have hm2 : m ^ 2 ≤ 4 * L ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg m) hm' 2).trans_eq ?_
    ring
  have hV : x * x + y * y ≤ (p * p + q * q) + m ^ 2 := by
    have u1 : -(p * p + q * q) ≤ 2 * (x * p + y * q) := by linarith
    have u2 : 2 * (x * p + y * q) ≤ p * p + q * q := by linarith
    have h8 : 4 * (x * p + y * q) ^ 2 ≤ (p * p + q * q) ^ 2 := by
      nlinarith only [mul_nonneg (neg_le_iff_add_nonneg'.1 u1) (sub_nonneg.2 u2)]
    refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hR)
    nlinarith only [lag, h8, mul_le_mul_of_nonneg_left hR (sq_nonneg m), sq_nonneg (x * p + y * q)]
  have hL2 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL4 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  linarith

/-- **A short vector.**  A vector that is not longer than its images by the matrix and by the
matrix subtracted from its trace, and has nonzero area with its image, is short. -/
theorem vector_bound (hd : a * e - b * c = 1 ∨ a * e - b * c = -1)
    (hp : p = a * x + b * y) (hq : q = c * x + e * y) (hm : m = x * q - y * p) (hm0 : m ≠ 0)
    (hm' : |m| ≤ 2 * L) (hL : |a| + |b| + |c| + |e| + 2 ≤ L)
    (h1 : x * x + y * y ≤ p * p + q * q)
    (h2 : x * x + y * y ≤
      ((a + e) * x - p) * ((a + e) * x - p) + ((a + e) * y - q) * ((a + e) * y - q)) :
    |x| ≤ 100 * L ^ 6 ∧ |y| ≤ 100 * L ^ 6 := by
  have hm1 : m = c * (x * x) + (e - a) * (x * y) - b * (y * y) := by rw [hm, hp, hq]; ring
  have hL1 : 1 ≤ L := by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]
  have hL3 : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL6 : 0 ≤ L ^ 6 := by positivity
  have fromSq : x * x + y * y ≤ 100 * L ^ 6 → |x| ≤ 100 * L ^ 6 ∧ |y| ≤ 100 * L ^ 6 := fun h =>
    ⟨by nlinarith [abs_le_sq x, mul_self_nonneg y],
      by nlinarith [abs_le_sq y, mul_self_nonneg x]⟩
  have hyp : (a * e - b * c = 1 → 3 ≤ |a + e|) → (a * e - b * c = -1 → a + e ≠ 0) →
      |x| ≤ 100 * L ^ 6 ∧ |y| ≤ 100 * L ^ 6 := fun t1 t2 => by
    refine fromSq ((hyperbolic_bound (L := L) hd t1 t2 hp hq hm (by linarith) h1 h2).trans ?_)
    have hL2 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have hL16 : L ≤ L ^ 6 := le_self_pow₀ hL1 (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right hm' (show (0 : ℤ) ≤ L + 1 by linarith)
    linarith
  rcases hd with hd' | hd'
  · rcases lt_trichotomy |a + e| 2 with h | h | h
    · obtain ⟨u, w⟩ := elliptic_bound hd' h hm1 hm' (by linarith)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨s, hs, hss⟩ : ∃ s : ℤ, a + e = 2 * s ∧ (s = 1 ∨ s = -1) := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.1 h with h | h
        · exact ⟨1, by omega, Or.inl rfl⟩
        · exact ⟨-1, by omega, Or.inr rfl⟩
      obtain rfl : e = 2 * s - a := by linarith
      refine fromSq (parabolic_bound (a := a - s) (b := b) (c := c) (p := p - s * x)
        (q := q - s * y) (m := m) (L := L) ?_ (by rw [hp]; ring) (by rw [hq]; ring)
        (by rw [hm]; ring) hm0 hm' ?_ ?_ ?_)
      · rcases hss with rfl | rfl <;> linarith
      · have := abs_sub a s
        have : |s| ≤ 2 := by rcases hss with rfl | rfl <;> simp
        linarith [abs_nonneg (2 * s - a)]
      all_goals rcases hss with rfl | rfl <;> linarith
    · exact hyp (fun _ => by omega) fun h' => absurd (hd'.symm.trans h') (by norm_num)
  · by_cases h : a + e = 0
    · obtain ⟨u, w⟩ := involution_bound hd' h hm1 hm0 hm' (by linarith)
      exact ⟨by linarith, by linarith⟩
    · exact hyp (fun h' => absurd (hd'.symm.trans h') (by norm_num)) fun _ => h

end Bound

end NormalSurfaces.Conjugacy
