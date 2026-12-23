import Canon.Lemmas.LowRank.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Modular data of rank five: no Galois permutation is a transposition through the unit

Let `N, S, d, θ` be modular data with Galois symmetry (`ModularData.IsCongruenceData`) on five
labels, of which only the unit is invertible.  Then no field automorphism `σ` of `ℂ` has a Galois
permutation `π` that exchanges the unit with a label `x` and fixes the three other labels
(`ModularData.IsCongruenceData.false_of_card_eq_five_of_swap`).

Indeed, the row of `x` in the `S`-matrix is then `(d x, S x x, s_a d a, s_b d b, s_c d c)` with
signs `s_a`, `s_b`, `s_c`, and `S r r' = 0` for two of the fixed labels with different signs.

* If the three signs are a common sign `s`, the orthogonality of the rows of the unit and of `x`
  gives `S x x = 1` and `d a ^ 2 + d b ^ 2 + d c ^ 2 = -2 s d x`, the global dimension is
  `(d x - s) ^ 2`, and the Verlinde formula gives `(N x r r - s) d x = d r ^ 2` for the three
  fixed labels `r`.  Adding up, `N x a a + N x b b + N x c c = s`, which is absurd for `s = -1`
  and makes some `d r` zero for `s = 1` (`false_of_swap_of_sign_eq`).
* Otherwise the signs are `s`, `s`, `-s` at, say, `a`, `b`, `c`.  Then `S c c = s d x - 1`,
  `S x x = 1`, and the Verlinde formula expresses the integers `P = N x a a - s`,
  `Q = N x b b - s`, `N x a b`, `K = N c a a` by the dimensions; in particular
  `P Q = (N x a b) ^ 2` and `P d c = K (d x - s)`.  The relation `s t s = t⁻¹ s t⁻¹` of the
  modular group at the entries `(1, c)` and `(x, c)` shows that `θ x = 1` or
  `θ c (1 - s d x) = 1 + θ x`.  In the second case this equation and its image under `σ` bound
  `s d x` between `1 / 3` and `3`, against the value of `d x + 1 / d x` (`false_of_abs_le`).  In
  the first case the entries `(1, 1)` and `(1, x)` give `θ c + 1 / θ c = 1 - 2 K ^ 2 / P ^ 2`;
  this is an integer between `-2` and `2`, so `K ^ 2 = P ^ 2` and `θ c` is a primitive cube root
  of unity; then the norm of `P θ a + Q θ b` is known, `θ a / θ b + θ b / θ a` is again an
  integer between `-2` and `2`, and the only possibility, `P = Q = -s`, makes `d x = -s`, so
  that `x` is invertible (`false_of_twist_eq_one`).
-/

/-- A root of unity `ζ` for which `ζ + ζ⁻¹` is a rational number `q`: then `q` is an integer
between `-2` and `2`. -/
theorem Complex.exists_int_eq_add_inv_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1)
    {q : ℚ} (hq : ζ + ζ⁻¹ = q) : ∃ n : ℤ, q = n ∧ -2 ≤ n ∧ n ≤ 2 := by
  have hint : IsIntegral ℤ ζ := IsIntegral.of_pow hm (by rw [hζ]; exact isIntegral_one)
  have hinv : ζ⁻¹ = ζ ^ (m - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel hm, hζ]
  have hsum : IsIntegral ℤ (q : ℂ) := by
    rw [← hq, hinv]
    exact hint.add (hint.pow _)
  obtain ⟨n, hn⟩ := Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv hsum
    fun σ => map_ratCast σ q
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hm.ne'
  have hle : ‖(n : ℂ)‖ ≤ 2 := by
    rw [← hn, ← hq]
    calc ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ⁻¹‖ := norm_add_le _ _
      _ = 2 := by rw [norm_inv, hnorm]; norm_num
  rw [Complex.norm_intCast] at hle
  have h2 := abs_le.mp hle
  refine ⟨n, by exact_mod_cast hn, by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

/-- The only positive integers `p`, `q` with `m p q + 2 = 3 (p + q)` for some `m ≤ 4` whose
product is a square are `p = q = 1`. -/
private theorem eq_one_of_mul_add_two_eq {m p q k : ℕ} (hm : m ≤ 4) (hp : 0 < p) (hq : 0 < q)
    (h : m * p * q + 2 = 3 * (p + q)) (hk : p * q = k * k) : p = 1 ∧ q = 1 := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · omega
    · exact h'
  have hle : p * q + 2 ≤ 3 * (p + q) := by
    rw [← h]
    have := Nat.mul_le_mul_right (p * q) hm1
    rw [one_mul, ← mul_assoc] at this
    omega
  have hp10 : p ≤ 10 := by
    by_contra hcon
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 11 := ⟨p - 11, by omega⟩
    rcases Nat.lt_or_ge q 4 with hq4 | hq4
    · interval_cases q <;> interval_cases m <;> omega
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 4 := ⟨q - 4, by omega⟩
      nlinarith [Nat.zero_le (p' * q')]
  have hq10 : q ≤ 10 := by
    by_contra hcon
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 11 := ⟨q - 11, by omega⟩
    rcases Nat.lt_or_ge p 4 with hp4 | hp4
    · interval_cases p <;> interval_cases m <;> omega
    · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 4 := ⟨p - 4, by omega⟩
      nlinarith [Nat.zero_le (p' * q')]
  have hk10 : k ≤ 10 := by
    by_contra hcon
    have h1 : 11 * 11 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    have h2 : p * q ≤ 10 * 10 := Nat.mul_le_mul hp10 hq10
    omega
  interval_cases m <;> interval_cases p <;> interval_cases q <;> first
    | omega
    | (interval_cases k <;> omega)

/-- The relations between the numbers of `false_of_swap_mixed`, with `P` and `Q` for the integers
`nxa - s` and `nxb - s` and `K` for `nca`: `P c = K (x - s)`, `(2 K² + P²) x = P a²`,
`(2 K² + P²) Q x = P² b²`, `K² (x - s)² = x ((2 K² + P²) (P + Q) + 2 s P²)` and `P Q = nab²`. -/
private theorem swap_mixed_relations {s : ℤ} (hs : s = 1 ∨ s = -1) {x a b c E : ℝ}
    {nxa nxb nab nca : ℕ}
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx1 : x ^ 2 ≠ 1) (hE : 0 < E)
    (hEc : E = 2 * c ^ 2 + (x - s) ^ 2) (hab : a ^ 2 + b ^ 2 = c ^ 2 - 2 * s * x)
    (h1 : E * (nxa - s) * x = a ^ 2 * (x - s) ^ 2)
    (h2 : E * (nxb - s) * x = b ^ 2 * (x - s) ^ 2)
    (h3 : E * nab * x = a * b * (x - s) ^ 2)
    (h4 : E * nca * x = c * a ^ 2 * (x - s)) :
    x - s ≠ 0 ∧ ((nxa : ℤ) - s) ≠ 0 ∧ nca ≠ 0 ∧ nab ≠ 0 ∧
      (((nxa : ℤ) - s : ℤ) : ℝ) * c = nca * (x - s) ∧
      (2 * (nca : ℝ) ^ 2 + (((nxa : ℤ) - s : ℤ) : ℝ) ^ 2) * x = (((nxa : ℤ) - s : ℤ) : ℝ) * a ^ 2 ∧
      (2 * (nca : ℝ) ^ 2 + (((nxa : ℤ) - s : ℤ) : ℝ) ^ 2) * (((nxb : ℤ) - s : ℤ) : ℝ) * x
        = (((nxa : ℤ) - s : ℤ) : ℝ) ^ 2 * b ^ 2 ∧
      (nca : ℝ) ^ 2 * (x - s) ^ 2 = x * ((2 * (nca : ℝ) ^ 2 + (((nxa : ℤ) - s : ℤ) : ℝ) ^ 2)
        * ((((nxa : ℤ) - s : ℤ) : ℝ) + (((nxb : ℤ) - s : ℤ) : ℝ))
        + 2 * s * (((nxa : ℤ) - s : ℤ) : ℝ) ^ 2) ∧
      ((nxa : ℤ) - s) * ((nxb : ℤ) - s) = (nab : ℤ) ^ 2 := by
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hxs : x - s ≠ 0 := by
    intro h0
    apply hx1
    have h' : x = s := by linarith
    rw [h', hs2]
  have hX : (x - s) ^ 2 ≠ 0 := pow_ne_zero 2 hxs
  have hE0 : E ≠ 0 := hE.ne'
  set P : ℤ := (nxa : ℤ) - s with hP
  set Q : ℤ := (nxb : ℤ) - s with hQ
  have hPc : (P : ℝ) = nxa - s := by rw [hP]; push_cast; ring
  have hQc : (Q : ℝ) = nxb - s := by rw [hQ]; push_cast; ring
  rw [← hPc] at h1
  rw [← hQc] at h2
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp only [Int.cast_zero, mul_zero, zero_mul] at h1
    exact mul_ne_zero (pow_ne_zero 2 ha) hX h1.symm
  have hP0' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0
  have hK0 : nca ≠ 0 := by
    rintro h0
    rw [h0] at h4
    simp only [Nat.cast_zero, mul_zero, zero_mul] at h4
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 ha)) hxs h4.symm
  have hnab0 : nab ≠ 0 := by
    rintro h0
    rw [h0] at h3
    simp only [Nat.cast_zero, mul_zero, zero_mul] at h3
    exact mul_ne_zero (mul_ne_zero ha hb) hX h3.symm
  have hR1 : (P : ℝ) * c = nca * (x - s) := by
    have h' : E * x * ((P : ℝ) * c - nca * (x - s)) = 0 := by
      linear_combination c * h1 - (x - s) * h4
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hE0 hx)
    linarith
  have hPE : (P : ℝ) ^ 2 * E = (2 * (nca : ℝ) ^ 2 + (P : ℝ) ^ 2) * (x - s) ^ 2 := by
    rw [hEc]
    linear_combination 2 * ((P : ℝ) * c + nca * (x - s)) * hR1
  have hR3a : (2 * (nca : ℝ) ^ 2 + (P : ℝ) ^ 2) * x = P * a ^ 2 := by
    have h' : (x - s) ^ 2 * P * ((2 * (nca : ℝ) ^ 2 + (P : ℝ) ^ 2) * x - P * a ^ 2) = 0 := by
      linear_combination (P : ℝ) ^ 2 * h1 - P * x * hPE
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hX hP0')
    linarith
  have hR3b : (2 * (nca : ℝ) ^ 2 + (P : ℝ) ^ 2) * Q * x = (P : ℝ) ^ 2 * b ^ 2 := by
    have h' : (x - s) ^ 2 * ((2 * (nca : ℝ) ^ 2 + (P : ℝ) ^ 2) * Q * x - (P : ℝ) ^ 2 * b ^ 2)
        = 0 := by
      linear_combination (P : ℝ) ^ 2 * h2 - Q * x * hPE
    have h'' := (mul_eq_zero.mp h').resolve_left hX
    linarith
  have hR4 : (nca : ℝ) ^ 2 * (x - s) ^ 2 = x * ((2 * (nca : ℝ) ^ 2 + (P : ℝ) ^ 2)
      * ((P : ℝ) + (Q : ℝ)) + 2 * s * (P : ℝ) ^ 2) := by
    linear_combination (-((P : ℝ) * c + nca * (x - s))) * hR1 - (P : ℝ) * hR3a - hR3b
      - (P : ℝ) ^ 2 * hab
  have hPQ : P * Q = (nab : ℤ) ^ 2 := by
    have h' : (E * x) ^ 2 * ((P : ℝ) * Q - (nab : ℝ) ^ 2) = 0 := by
      linear_combination (E * Q * x) * h1 + a ^ 2 * (x - s) ^ 2 * h2
        - (E * nab * x + a * b * (x - s) ^ 2) * h3
    have h'' := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 (mul_ne_zero hE0 hx))
    have h3' : (P : ℝ) * Q = (nab : ℝ) ^ 2 := by linarith
    exact_mod_cast h3'
  exact ⟨hxs, hP0, hK0, hnab0, hR1, hR3a, hR3b, hR4, hPQ⟩

/-- The real numbers of a modular datum whose Galois permutation exchanges the unit with a label
`x` of twist other than one: there are none. -/
private theorem false_of_abs_le {s : ℤ} (hs : s = 1 ∨ s = -1) {x : ℝ} {P Q : ℤ} {K : ℕ}
    (hx : x ≠ 0) (hx1 : x ^ 2 ≠ 1) (hK0 : K ≠ 0) (hPs : 0 ≤ P + s)
    (hPx : 0 < (P : ℝ) * x) (hQx : 0 < (Q : ℝ) * x)
    (hR4 : (K : ℝ) ^ 2 * (x - s) ^ 2 = x * ((2 * (K : ℝ) ^ 2 + (P : ℝ) ^ 2)
        * ((P : ℝ) + (Q : ℝ)) + 2 * s * (P : ℝ) ^ 2))
    (hb1 : |1 - s * x| ≤ 2) (hb2 : |s - x| ≤ 2 * |x|) : False := by
  rcases hs with rfl | rfl
  · -- `s = 1`
    simp only [Int.cast_one, one_mul, mul_one] at hb1 hb2 hR4
    have hxpos : 0 < x := by
      by_contra hneg
      have hx' : x < 0 := lt_of_le_of_ne (not_lt.mp hneg) hx
      rw [abs_of_pos (by linarith), abs_of_neg hx'] at hb2
      rw [abs_of_pos (by linarith)] at hb1
      have h' : x = -1 := by linarith
      exact hx1 (by rw [h']; norm_num)
    have hP1 : (1 : ℝ) ≤ P := by
      have h' : 0 < (P : ℝ) := (mul_pos_iff_of_pos_right hxpos).mp hPx
      have h'' : 0 < P := by exact_mod_cast h'
      have h3 : (1 : ℤ) ≤ P := h''
      exact_mod_cast h3
    have hQ1 : (1 : ℝ) ≤ Q := by
      have h' : 0 < (Q : ℝ) := (mul_pos_iff_of_pos_right hxpos).mp hQx
      have h'' : 0 < Q := by exact_mod_cast h'
      have h3 : (1 : ℤ) ≤ Q := h''
      exact_mod_cast h3
    rw [abs_of_pos hxpos] at hb2
    have hx3 : 1 / 3 ≤ x := by
      have := (abs_le.mp hb2).2
      linarith
    have hx3' : x ≤ 3 := by
      have := (abs_le.mp hb1).1
      linarith
    have hK : (0 : ℝ) < (K : ℝ) ^ 2 := by
      have : (K : ℝ) ≠ 0 := by exact_mod_cast hK0
      positivity
    have h5 : (2 * (K : ℝ) ^ 2 + (P : ℝ) ^ 2) * 2 ≤ (2 * (K : ℝ) ^ 2 + (P : ℝ) ^ 2) * (P + Q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : (K : ℝ) ^ 2 * (4 * x) ≤ (K : ℝ) ^ 2 * (x - 1) ^ 2 := by
      rw [hR4]
      have h7 : 4 * (K : ℝ) ^ 2 ≤ (2 * (K : ℝ) ^ 2 + (P : ℝ) ^ 2) * (P + Q) + 2 * (P : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (P : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_left h7 hxpos.le]
    have h8 : 4 * x ≤ (x - 1) ^ 2 := le_of_mul_le_mul_left h6 hK
    nlinarith [mul_nonneg (sub_nonneg.mpr hx3) (sub_nonneg.mpr hx3')]
  · -- `s = -1`
    simp only [Int.cast_neg, Int.cast_one] at hb1 hb2
    have hP1 : 0 < (P : ℝ) := by
      have h' : (1 : ℤ) ≤ P := by linarith
      have h'' : (1 : ℝ) ≤ P := by exact_mod_cast h'
      linarith
    have hxpos : 0 < x := (mul_pos_iff_of_pos_left hP1).mp hPx
    rw [abs_of_pos hxpos, abs_of_neg (by linarith)] at hb2
    rw [abs_of_pos (by linarith)] at hb1
    have h' : x = 1 := by linarith
    exact hx1 (by rw [h']; norm_num)

/-- The numbers of a modular datum whose Galois permutation exchanges the unit with a label
`x` of twist one: there are none. -/
private theorem false_of_twist_eq_one {s : ℤ} (hs : s = 1 ∨ s = -1) {x a b c : ℝ} {P Q : ℤ}
    {K nab : ℕ} {θa θb θc p : ℂ}
    (hx : x ≠ 0) (hx1 : x ^ 2 ≠ 1) (hxs : x - s ≠ 0) (hP0 : P ≠ 0) (hK0 : K ≠ 0)
    (hnab0 : nab ≠ 0)
    (hR1 : (P : ℝ) * c = K * (x - s))
    (hR3a : (2 * (K : ℝ) ^ 2 + (P : ℝ) ^ 2) * x = P * a ^ 2)
    (hR3b : (2 * (K : ℝ) ^ 2 + (P : ℝ) ^ 2) * Q * x = (P : ℝ) ^ 2 * b ^ 2)
    (hR4 : (K : ℝ) ^ 2 * (x - s) ^ 2 = x * ((2 * (K : ℝ) ^ 2 + (P : ℝ) ^ 2)
        * ((P : ℝ) + (Q : ℝ)) + 2 * s * (P : ℝ) ^ 2))
    (hPQ : P * Q = (nab : ℤ) ^ 2)
    (hT1 : θc * (1 - s * x + θc * (s * x - 1)) = p)
    (hT3 : 1 + (x : ℂ) ^ 2 + a ^ 2 * θa + b ^ 2 * θb + c ^ 2 * θc = p)
    (hT4 : 2 * (x : ℂ) + s * a ^ 2 * θa + s * b ^ 2 * θb - s * c ^ 2 * θc = p * x)
    {ma mb mc : ℕ} (hma : 0 < ma) (hθa : θa ^ ma = 1) (hmb : 0 < mb) (hθb : θb ^ mb = 1)
    (hmc : 0 < mc) (hθc : θc ^ mc = 1) : False := by
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs2
  have hsz : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hθa0 : θa ≠ 0 := by
    rintro rfl
    simp [hma.ne'] at hθa
  have hθb0 : θb ≠ 0 := by
    rintro rfl
    simp [hmb.ne'] at hθb
  have hθc0 : θc ≠ 0 := by
    rintro rfl
    simp [hmc.ne'] at hθc
  have hna : ‖θa‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hθa hma.ne'
  have hnb : ‖θb‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hθb hmb.ne'
  have hnc : ‖θc‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hθc hmc.ne'
  have hP0' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0
  have hP0'' : (P : ℂ) ≠ 0 := by exact_mod_cast hP0
  have hc2 : (P : ℝ) ^ 2 * c ^ 2 = (K : ℝ) ^ 2 * (x - s) ^ 2 := by
    linear_combination ((P : ℝ) * c + K * (x - s)) * hR1
  have hc2' : (P : ℂ) ^ 2 * (c : ℂ) ^ 2 = (K : ℂ) ^ 2 * ((x : ℂ) - s) ^ 2 := by
    exact_mod_cast hc2
  have hXc : ((x : ℂ) - s) ^ 2 ≠ 0 := by
    have h' : ((x - s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxs
    push_cast at h'
    exact pow_ne_zero 2 h'
  -- the twist of `c` is a primitive cube root of unity
  have e' : (P : ℂ) ^ 2 * (θc - θc ^ 2 - 1) = 2 * (K : ℂ) ^ 2 * θc := by
    have e : ((x : ℂ) - s) ^ 2 * ((P : ℂ) ^ 2 * (θc - θc ^ 2 - 1) - 2 * (K : ℂ) ^ 2 * θc) = 0 := by
      linear_combination ((P : ℂ) ^ 2 * s) * hT4 - ((P : ℂ) ^ 2 * s ^ 2) * hT3
        - ((P : ℂ) ^ 2 * s * (x - s)) * hT1
        - ((P : ℂ) ^ 2 * (-(x : ℂ) ^ 2 - 2 * c ^ 2 * θc + x * (x - s) * θc * (1 - θc))) * hs2'
        + 2 * θc * hc2'
    have h' := (mul_eq_zero.mp e).resolve_left hXc
    linear_combination h'
  have hq : θc + θc⁻¹ = (((P ^ 2 - 2 * (K : ℤ) ^ 2 : ℤ) : ℚ) / ((P ^ 2 : ℤ) : ℚ) : ℚ) := by
    push_cast
    field_simp
    linear_combination -e'
  obtain ⟨n, hn, hn1, hn2⟩ := Complex.exists_int_eq_add_inv_of_pow_eq_one hmc hθc hq
  have hn' : P ^ 2 - 2 * (K : ℤ) ^ 2 = n * P ^ 2 := by
    have hP2 : ((P ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hP0
    rw [div_eq_iff hP2] at hn
    exact_mod_cast hn
  have hK0' : (K : ℤ) ≠ 0 := by exact_mod_cast hK0
  have hKP : (K : ℤ) ^ 2 = P ^ 2 := by
    interval_cases n
    · exfalso
      have h' : IsSquare (3 / 2 : ℚ) := by
        refine ⟨(K : ℚ) / P, ?_⟩
        have hP0q : (P : ℚ) ≠ 0 := by exact_mod_cast hP0
        have h3 : 3 * P ^ 2 = 2 * (K : ℤ) ^ 2 := by linarith
        have h'' : (3 : ℚ) * P ^ 2 = 2 * (K : ℚ) ^ 2 := by exact_mod_cast h3
        field_simp
        linear_combination h''
      norm_num at h'
    · linarith
    · exfalso
      have h' : IsSquare (2 : ℚ) := by
        refine ⟨(P : ℚ) / K, ?_⟩
        have hK0q : (K : ℚ) ≠ 0 := by exact_mod_cast hK0
        have h3 : P ^ 2 = 2 * (K : ℤ) ^ 2 := by linarith
        have h'' : (P : ℚ) ^ 2 = 2 * (K : ℚ) ^ 2 := by exact_mod_cast h3
        field_simp
        linear_combination -h''
      norm_num at h'
    · exfalso
      have h' : (K : ℤ) ^ 2 = 0 := by linarith
      exact hK0' (pow_eq_zero_iff two_ne_zero |>.mp h')
    · exfalso
      have h' : P ^ 2 = 0 := by nlinarith [sq_nonneg P, sq_nonneg (K : ℤ)]
      exact hP0 (pow_eq_zero_iff two_ne_zero |>.mp h')
  have hKP' : (K : ℝ) ^ 2 = (P : ℝ) ^ 2 := by exact_mod_cast hKP
  have hKPc : (K : ℂ) ^ 2 = (P : ℂ) ^ 2 := by exact_mod_cast hKP
  have hω : θc ^ 2 + θc + 1 = 0 := by
    have h' : (P : ℂ) ^ 2 * (θc ^ 2 + θc + 1) = 0 := by
      rw [hKPc] at e'
      linear_combination -e'
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hP0'')
  have ha2 : a ^ 2 = 3 * P * x := by
    have h' : (P : ℝ) * (a ^ 2 - 3 * P * x) = 0 := by
      rw [hKP'] at hR3a
      linear_combination -hR3a
    have h'' := (mul_eq_zero.mp h').resolve_left hP0'
    linarith
  have hb2 : b ^ 2 = 3 * Q * x := by
    have h' : (P : ℝ) ^ 2 * (b ^ 2 - 3 * Q * x) = 0 := by
      rw [hKP'] at hR3b
      linear_combination -hR3b
    have h'' := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hP0')
    linarith
  have hc2'' : c ^ 2 = (x - s) ^ 2 := by
    have h' : (P : ℝ) ^ 2 * (c ^ 2 - (x - s) ^ 2) = 0 := by
      rw [hKP'] at hc2
      linear_combination hc2
    have h'' := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hP0')
    linarith
  have hW : x ^ 2 + 1 = x * (3 * ((P : ℝ) + Q) + 4 * s) := by
    have h' : (P : ℝ) ^ 2 * (x ^ 2 + 1 - x * (3 * ((P : ℝ) + Q) + 4 * s)) = 0 := by
      rw [hKP'] at hR4
      linear_combination hR4 - (P : ℝ) ^ 2 * hs2
    have h'' := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hP0')
    linarith
  have ha2' : (a : ℂ) ^ 2 = 3 * P * x := by exact_mod_cast ha2
  have hb2' : (b : ℂ) ^ 2 = 3 * Q * x := by exact_mod_cast hb2
  have hc2c : (c : ℂ) ^ 2 = ((x : ℂ) - s) ^ 2 := by exact_mod_cast hc2''
  have hWc : (x : ℂ) ^ 2 + 1 = x * (3 * ((P : ℂ) + Q) + 4 * s) := by exact_mod_cast hW
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  -- the sum of the twists of `a` and `b`
  have hE1 : 3 * (x : ℂ) * (P * θa + Q * θb) = (1 - (x : ℂ) ^ 2) * θc - x * (x + s) := by
    rw [ha2', hb2', hc2c] at hT3
    linear_combination hT3 - hT1 + (-(1 : ℂ) + s * x) * hω - θc * hs2'
  have hE1' : 3 * (x : ℂ) * (P * θa⁻¹ + Q * θb⁻¹) = (1 - (x : ℂ) ^ 2) * θc⁻¹ - x * (x + s) := by
    have h' := congrArg (starRingEnd ℂ) hE1
    simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, Complex.conj_ofReal,
      map_intCast] at h'
    rw [← Complex.inv_eq_conj hna, ← Complex.inv_eq_conj hnb, ← Complex.inv_eq_conj hnc] at h'
    exact h'
  have hia : θa * θa⁻¹ = 1 := mul_inv_cancel₀ hθa0
  have hib : θb * θb⁻¹ = 1 := mul_inv_cancel₀ hθb0
  have hic : θc * θc⁻¹ = 1 := mul_inv_cancel₀ hθc0
  have hsum : θc + θc⁻¹ + 1 = 0 := by
    have h' : θc * (θc + θc⁻¹ + 1) = 0 := by linear_combination hω + hic
    exact (mul_eq_zero.mp h').resolve_left hθc0
  have hρ : (P : ℂ) * Q * (θa * θb⁻¹ + θb * θa⁻¹) = 2 * P * Q + 3 * s * (P + Q) + 2 := by
    have step1 : 9 * (x : ℂ) ^ 2 * ((P : ℂ) ^ 2 + (Q : ℂ) ^ 2 + P * Q * (θa * θb⁻¹ + θb * θa⁻¹))
        = ((1 - (x : ℂ) ^ 2) * θc - x * (x + s)) * ((1 - (x : ℂ) ^ 2) * θc⁻¹ - x * (x + s)) := by
      linear_combination (3 * (x : ℂ) * (P * θa⁻¹ + Q * θb⁻¹)) * hE1
        + ((1 - (x : ℂ) ^ 2) * θc - x * (x + s)) * hE1' - 9 * (x : ℂ) ^ 2 * (P : ℂ) ^ 2 * hia
        - 9 * (x : ℂ) ^ 2 * (Q : ℂ) ^ 2 * hib
    have step2 : ((1 - (x : ℂ) ^ 2) * θc - x * (x + s)) * ((1 - (x : ℂ) ^ 2) * θc⁻¹ - x * (x + s))
        = (1 - (x : ℂ) ^ 2) ^ 2 + x * (x + s) * (1 - (x : ℂ) ^ 2) + (x : ℂ) ^ 2 * (x + s) ^ 2 := by
      linear_combination (1 - (x : ℂ) ^ 2) ^ 2 * hic - x * (x + s) * (1 - (x : ℂ) ^ 2) * hsum
    have step3 : (1 - (x : ℂ) ^ 2) ^ 2 + x * (x + s) * (1 - (x : ℂ) ^ 2) + (x : ℂ) ^ 2 * (x + s) ^ 2
        = 9 * (x : ℂ) ^ 2 * ((P : ℂ) ^ 2 + (Q : ℂ) ^ 2 + 2 * P * Q + 3 * s * (P + Q) + 2) := by
      linear_combination ((x : ℂ) ^ 2 + 1 + s * x + x * (3 * ((P : ℂ) + Q) + 4 * s)) * hWc
        + 21 * (x : ℂ) ^ 2 * hs2'
    have h' : 9 * (x : ℂ) ^ 2 * ((P : ℂ) * Q * (θa * θb⁻¹ + θb * θa⁻¹)
        - (2 * P * Q + 3 * s * (P + Q) + 2)) = 0 := by
      linear_combination step1 + step2 + step3
    have h'' := (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hxc))
    linear_combination h''
  -- the quotient of the twists of `a` and `b`
  have hPQ0 : P * Q ≠ 0 := by
    rw [hPQ]
    exact pow_ne_zero 2 (by exact_mod_cast hnab0)
  have hPQ0' : ((P * Q : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hPQ0
  have hq' : θa * θb⁻¹ + (θa * θb⁻¹)⁻¹
      = (((2 * P * Q + 3 * s * (P + Q) + 2 : ℤ) : ℚ) / ((P * Q : ℤ) : ℚ) : ℚ) := by
    rw [mul_inv, inv_inv, mul_comm θa⁻¹ θb]
    push_cast
    push_cast at hPQ0'
    rw [eq_div_iff hPQ0']
    linear_combination hρ
  have hζ : (θa * θb⁻¹) ^ (ma * mb) = 1 := by
    rw [mul_pow, inv_pow, pow_mul, hθa, one_pow, mul_comm ma mb, pow_mul, hθb, one_pow, inv_one,
      mul_one]
  obtain ⟨n', hn', hn1', hn2'⟩ :=
    Complex.exists_int_eq_add_inv_of_pow_eq_one (Nat.mul_pos hma hmb) hζ hq'
  have hn'' : 2 * P * Q + 3 * s * (P + Q) + 2 = n' * (P * Q) := by
    have hPQq : ((P * Q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hPQ0
    rw [div_eq_iff hPQq] at hn'
    exact_mod_cast hn'
  -- the integers `-s P` and `-s Q` are both one
  have hpq : (-s * P) * (-s * Q) = (nab : ℤ) ^ 2 := by
    rw [← hPQ]
    linear_combination P * Q * hsz
  have hpos : 0 < (-s * P) * (-s * Q) := by
    rw [hpq]
    exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hnab0) 2
  have heq : (2 - n') * ((-s * P) * (-s * Q)) + 2 = 3 * (-s * P + -s * Q) := by
    linear_combination hn'' + (2 - n') * P * Q * hsz
  have hp0 : 0 < -s * P ∧ 0 < -s * Q := by
    rcases mul_pos_iff.mp hpos with h' | h'
    · exact h'
    · exfalso
      have h1 : 0 ≤ (2 - n') * ((-s * P) * (-s * Q)) := mul_nonneg (by linarith) hpos.le
      linarith [h'.1, h'.2]
  obtain ⟨p', hp'⟩ := Int.eq_ofNat_of_zero_le hp0.1.le
  obtain ⟨q', hq''⟩ := Int.eq_ofNat_of_zero_le hp0.2.le
  obtain ⟨m', hm'⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ 2 - n')
  rw [hp', hq'', hm'] at heq
  rw [hp', hq''] at hpq
  have hd := eq_one_of_mul_add_two_eq (m := m') (p := p') (q := q') (k := nab)
    (by
      have h' : (m' : ℤ) ≤ 4 := by rw [← hm']; linarith
      exact_mod_cast h')
    (by
      have h' : (0 : ℤ) < p' := by rw [← hp']; exact hp0.1
      exact_mod_cast h')
    (by
      have h' : (0 : ℤ) < q' := by rw [← hq'']; exact hp0.2
      exact_mod_cast h')
    (by
      have h' : (m' : ℤ) * p' * q' + 2 = 3 * (p' + q') := by linear_combination heq
      exact_mod_cast h')
    (by
      have h' : (p' : ℤ) * q' = nab * nab := by linear_combination hpq
      exact_mod_cast h')
  have hP1 : (P : ℝ) = -s := by
    have h' : -s * P = 1 := by rw [hp', hd.1]; rfl
    have h'' : P = -s := by linear_combination -s * h' - P * hsz
    exact_mod_cast h''
  have hQ1 : (Q : ℝ) = -s := by
    have h' : -s * Q = 1 := by rw [hq'', hd.2]; rfl
    have h'' : Q = -s := by linear_combination -s * h' - Q * hsz
    exact_mod_cast h''
  rw [hP1, hQ1] at hW
  have hfin : (x + s) ^ 2 = 0 := by linear_combination hW + hs2
  have hxs' : x = -s := by
    have := pow_eq_zero_iff two_ne_zero |>.mp hfin
    linarith
  exact hx1 (by rw [hxs']; linear_combination hs2)

/-- The numbers of a modular datum on the labels `1`, `x`, `a`, `b`, `c` with a Galois
permutation that exchanges the unit with `x` and fixes the other labels, with signs `s`, `s`
and `-s` at `a`, `b` and `c`: there are none.  Here `E` is the global dimension, `p` the Gauss
sum, and the natural numbers are the multiplicities of `a` in `x a`, of `b` in `x b`, of `b` in
`x a` and of `a` in `c a`. -/
private theorem false_of_swap_mixed {s : ℤ} (hs : s = 1 ∨ s = -1) {x a b c E : ℝ}
    {nxa nxb nab nca : ℕ} {θx θa θb θc p : ℂ} {σ : ℂ ≃+* ℂ}
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx1 : x ^ 2 ≠ 1) (hE : 0 < E)
    (hEc : E = 2 * c ^ 2 + (x - s) ^ 2) (hab : a ^ 2 + b ^ 2 = c ^ 2 - 2 * s * x)
    (h1 : E * (nxa - s) * x = a ^ 2 * (x - s) ^ 2)
    (h2 : E * (nxb - s) * x = b ^ 2 * (x - s) ^ 2)
    (h3 : E * nab * x = a * b * (x - s) ^ 2)
    (h4 : E * nca * x = c * a ^ 2 * (x - s))
    (hT1 : θc * (1 - s * x * θx + θc * (s * x - 1)) = p)
    (hT2 : θx * θc * (-(s * x) + θx + θc * (s * x - 1)) = p)
    (hT3 : 1 + x ^ 2 * θx + a ^ 2 * θa + b ^ 2 * θb + c ^ 2 * θc = p)
    (hT4 : θx * (x + x * θx + s * a ^ 2 * θa + s * b ^ 2 * θb - s * c ^ 2 * θc) = p * x)
    {mx ma mb mc : ℕ} (hmx : 0 < mx) (hθx : θx ^ mx = 1) (hma : 0 < ma) (hθa : θa ^ ma = 1)
    (hmb : 0 < mb) (hθb : θb ^ mb = 1) (hmc : 0 < mc) (hθc : θc ^ mc = 1)
    (hσx : σ (x : ℂ) * x = 1) : False := by
  obtain ⟨hxs, hP0, hK0, hnab0, hR1, hR3a, hR3b, hR4, hPQ⟩ :=
    swap_mixed_relations hs hx ha hb hc hx1 hE hEc hab h1 h2 h3 h4
  set P : ℤ := (nxa : ℤ) - s with hP
  set Q : ℤ := (nxb : ℤ) - s with hQ
  have hPc : (P : ℝ) = nxa - s := by rw [hP]; push_cast; ring
  have hQc : (Q : ℝ) = nxb - s := by rw [hQ]; push_cast; ring
  rw [← hPc] at h1
  rw [← hQc] at h2
  have hθc0 : θc ≠ 0 := by
    rintro rfl
    simp [hmc.ne'] at hθc
  have hnx : ‖θx‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hθx hmx.ne'
  have hnc : ‖θc‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hθc hmc.ne'
  have hXpos : 0 < (x - s) ^ 2 := by positivity
  have hkey : (1 - θx) * (1 + θx + θc * (s * x - 1)) = 0 := by
    have h' : θc * ((1 - θx) * (1 + θx + θc * (s * x - 1))) = 0 := by
      linear_combination hT1 - hT2
    exact (mul_eq_zero.mp h').resolve_left hθc0
  rcases mul_eq_zero.mp hkey with hθx1 | hB1
  · -- the twist of `x` is one
    have hθx1' : θx = 1 := by linear_combination -hθx1
    subst hθx1'
    exact false_of_twist_eq_one (p := p) hs hx hx1 hxs hP0 hK0 hnab0 hR1 hR3a hR3b hR4 hPQ
      (by linear_combination hT1) (by linear_combination hT3) (by linear_combination hT4)
      hma hθa hmb hθb hmc hθc
  · -- the twist of `x` is not one
    have e1 : θc * ((1 - s * x : ℝ) : ℂ) = 1 + θx := by
      push_cast
      linear_combination -hB1
    have hle : ∀ z : ℂ, ‖z‖ = 1 → ‖1 + z‖ ≤ 2 := fun z hz => by
      calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 2 := by rw [norm_one, hz]; norm_num
    have hb1 : |1 - s * x| ≤ 2 := by
      have h' := congrArg norm e1
      rw [norm_mul, hnc, one_mul, Complex.norm_real, Real.norm_eq_abs] at h'
      rw [h']
      exact hle _ hnx
    have e2 := congrArg σ hB1
    simp only [map_add, map_mul, map_sub, map_one, map_intCast, map_zero] at e2
    have e3 : σ θc * ((s - x : ℝ) : ℂ) = -(x : ℂ) * (1 + σ θx) := by
      push_cast
      linear_combination (x : ℂ) * e2 - σ θc * s * hσx
    have hnσc : ‖σ θc‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hθc, map_one]) hmc.ne'
    have hnσx : ‖σ θx‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hθx, map_one]) hmx.ne'
    have hb2 : |s - x| ≤ 2 * |x| := by
      have h' := congrArg norm e3
      rw [norm_mul, hnσc, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs] at h'
      rw [h']
      exact mul_comm 2 |x| ▸ mul_le_mul_of_nonneg_left (hle _ hnσx) (abs_nonneg x)
    have hPx : 0 < (P : ℝ) * x := by
      have h' : 0 < E * ((P : ℝ) * x) := by
        rw [← mul_assoc, h1]
        positivity
      exact (mul_pos_iff_of_pos_left hE).mp h'
    have hQx : 0 < (Q : ℝ) * x := by
      have h' : 0 < E * ((Q : ℝ) * x) := by
        rw [← mul_assoc, h2]
        positivity
      exact (mul_pos_iff_of_pos_left hE).mp h'
    exact false_of_abs_le hs hx hx1 hK0 (by rw [hP]; simp) hPx hQx hR4 hb1 hb2

/-- The numbers of a modular datum on the labels `1`, `x`, `a`, `b`, `c` with a Galois
permutation that exchanges the unit with `x` and fixes the other labels, with the same sign `s`
at `a`, `b` and `c`: there are none.  The natural numbers are the multiplicities of `a` in
`x a`, of `b` in `x b` and of `c` in `x c`. -/
private theorem false_of_swap_eq {s : ℤ} (hs : s = 1 ∨ s = -1) {x a b c : ℝ} {na nb nc : ℕ}
    (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h1 : ((na : ℝ) - s) * x = a ^ 2)
    (h2 : ((nb : ℝ) - s) * x = b ^ 2) (h3 : ((nc : ℝ) - s) * x = c ^ 2)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = -2 * s * x) : False := by
  have h' : ((na : ℝ) + nb + nc - s) * x = 0 := by linear_combination h1 + h2 + h3 + hsum
  have h'' : (na : ℝ) + nb + nc = s := by
    have := (mul_eq_zero.mp h').resolve_right hx
    linarith
  have h4 : (na : ℤ) + nb + nc = s := by exact_mod_cast h''
  rcases hs with rfl | rfl
  · have h5 : na = 1 ∨ nb = 1 ∨ nc = 1 := by omega
    rcases h5 with h0 | h0 | h0
    · rw [h0] at h1
      simp only [Nat.cast_one, Int.cast_one, sub_self, zero_mul] at h1
      exact ha (pow_eq_zero_iff two_ne_zero |>.mp h1.symm)
    · rw [h0] at h2
      simp only [Nat.cast_one, Int.cast_one, sub_self, zero_mul] at h2
      exact hb (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
    · rw [h0] at h3
      simp only [Nat.cast_one, Int.cast_one, sub_self, zero_mul] at h3
      exact hc (pow_eq_zero_iff two_ne_zero |>.mp h3.symm)
  · omega

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The relation `s t s = t⁻¹ s t⁻¹ C` of the modular group without denominators. -/
private theorem theta_mul_theta_mul_sum (h : IsCongruenceData N dual one S d θ D γ) (u y : I) :
    θ u * θ y * ∑ v, S u v * θ v * S v y = γ ^ 3 * D * conj (S u y) := by
  have key := h.sum_s_mul_t_mul_s u y
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  have hu := h.pre.hθ0 u
  have hy := h.pre.hθ0 y
  have h1 : ∑ v, S u v / D * (θ v / γ) * (S v y / D)
      = (∑ v, S u v * θ v * S v y) / (D ^ 2 * γ) := by
    rw [sum_div]
    exact sum_congr rfl fun v _ => by field_simp
  rw [h1, ← h.conj_S] at key
  field_simp at key
  linear_combination key

/-- The columns of the `S`-matrix are orthogonal, of square norm `D ^ 2`. -/
private theorem sum_S_mul_conj_S_left (h : IsCongruenceData N dual one S d θ D γ) (z w : I) :
    ∑ v, S v z * conj (S v w) = if z = w then D ^ 2 else 0 := by
  rw [← h.sum_S_mul_conj_S z w]
  exact sum_congr rfl fun v _ => by rw [h.pre.hsymm v z, h.pre.hsymm v w]

/-- The Verlinde formula, with the characters `S v y / d v` and complex conjugates. -/
private theorem verlinde_conj (h : IsCongruenceData N dual one S d θ D γ) (y z w : I) :
    ∑ v, S v y / d v * (S v z * conj (S v w)) = D ^ 2 * N y z w := by
  rw [← h.verlinde y z w]
  exact sum_congr rfl fun v _ => by rw [h.conj_S]; ring

section Five

variable {x a b c : I}

/-- A sum over five labels. -/
private theorem sum_five {M : Type*} [AddCommMonoid M] (hcard : Fintype.card I = 5)
    (hnd : [one, x, a, b, c].Nodup) (f : I → M) :
    ∑ w, f w = f one + f x + f a + f b + f c := by
  have huniv : (univ : Finset I) = [one, x, a, b, c].toFinset := by
    symm
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd, hcard]
    rfl
  rw [huniv, List.sum_toFinset _ hnd]
  simp [add_assoc]

/-- With five labels, every label is one of five distinct labels. -/
private theorem eq_or_of_card_eq_five (hcard : Fintype.card I = 5) (hnd : [one, x, a, b, c].Nodup)
    (z : I) : z = one ∨ z = x ∨ z = a ∨ z = b ∨ z = c := by
  have huniv : ([one, x, a, b, c].toFinset : Finset I) = univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hcard]; rfl)
  have h' : z ∈ [one, x, a, b, c].toFinset := by rw [huniv]; exact mem_univ z
  simpa using h'

/-- With five labels, no Galois permutation exchanges the unit with a label `x` that is not
invertible and fixes the other labels `a`, `b`, `c` with the same sign at `a` and `b` and the
other sign at `c`. -/
private theorem false_of_swap_of_sign_ne (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (hnd : [one, x, a, b, c].Nodup)
    (hninv : ∃ z, z ≠ one ∧ N x x z ≠ 0)
    {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ} (hε : ∀ y, ε y = 1 ∨ ε y = -1)
    (hσ : ∀ u y, σ (S u y / D) = ε u * (S (π u) y / D)) (hπ1 : π one = x)
    (hπa : π a = a) (hπb : π b = b) (hπc : π c = c) (hab : ε a = ε b) (hac : ε a ≠ ε c) :
    False := by
  have hp := h.pre
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨h1x, h1a, h1b, h1c⟩, ⟨hxa, hxb, hxc⟩, ⟨hab', hac'⟩, hbc'⟩ := hnd'
  have hD := h.D_ne_zero
  have hdx := hp.hd x
  have hda := hp.hd a
  have hdb := hp.hd b
  have hdc := hp.hd c
  -- the sign
  obtain ⟨s, hs, hsa⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ε one * ε a = s := by
    rcases hε one with h1 | h1 <;> rcases hε a with h2 | h2 <;> rw [h1, h2]
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
    · exact ⟨1, Or.inl rfl, by norm_num⟩
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hεc : ε c = -ε a := by
    rcases hε a with h1 | h1 <;> rcases hε c with h2 | h2
    · exact absurd (h1.trans h2.symm) hac
    · rw [h1, h2]
    · rw [h1, h2, neg_neg]
    · exact absurd (h1.trans h2.symm) hac
  -- the row of `x`
  have hrow := h.galois_S_one hε hσ
  rw [hπ1] at hrow
  have hSxa : S x a = s * d a := by rw [hrow, hπa, hsa]
  have hSxb : S x b = s * d b := by rw [hrow, hπb, ← hab, hsa]
  have hSxc : S x c = -s * d c := by rw [hrow, hπc, hεc, ← hsa]; ring
  have hSac : S a c = 0 := by
    have h' := h.galois_symm hσ a c
    rw [hπc, hπa] at h'
    have h'' : (ε c - ε a) * S a c = 0 := by linear_combination h'
    exact (mul_eq_zero.mp h'').resolve_left (sub_ne_zero.mpr (Ne.symm hac))
  have hSbc : S b c = 0 := by
    have h' := h.galois_symm hσ b c
    rw [hπc, hπb] at h'
    have h'' : (ε c - ε b) * S b c = 0 := by linear_combination h'
    exact (mul_eq_zero.mp h'').resolve_left (sub_ne_zero.mpr (Ne.symm (hab ▸ hac)))
  have hS1 : ∀ y, S one y = d y := fun y => by rw [hp.hsymm, hp.hone]
  have hSax : S a x = s * d a := by rw [hp.hsymm, hSxa]
  have hSbx : S b x = s * d b := by rw [hp.hsymm, hSxb]
  have hScx : S c x = -s * d c := by rw [hp.hsymm, hSxc]
  have hSca : S c a = 0 := by rw [hp.hsymm, hSac]
  have hScb : S c b = 0 := by rw [hp.hsymm, hSbc]
  have hcd := h.conj_dim
  -- the entry of `c`
  have hScc : S c c = s * d x - 1 := by
    have h' := h.sum_dim_mul_S c
    rw [sum_five hcard hnd, if_neg (Ne.symm h1c)] at h'
    rw [hS1, hp.hd1, hSxc, hSac, hSbc] at h'
    have h'' : d c * (S c c - (s * d x - 1)) = 0 := by linear_combination h'
    have h3 := (mul_eq_zero.mp h'').resolve_left hdc
    linear_combination h3
  have hSxx : S x x = 1 := by
    have h' := h.sum_S_mul_conj_S x c
    rw [sum_five hcard hnd, if_neg hxc] at h'
    simp only [hp.hone, hSca, hScb, hScx, hSxc, hScc, map_mul, map_neg, map_sub, map_one,
      map_zero, hcd, map_intCast, mul_zero, add_zero] at h'
    have h'' : d c * s * (1 - S x x) = 0 := by linear_combination h' + d c * d x * hs2
    have h3 : (s : ℂ) ≠ 0 := by
      rintro h0
      rw [h0] at hs2
      norm_num at hs2
    have h4 := (mul_eq_zero.mp h'').resolve_left (mul_ne_zero hdc h3)
    linear_combination -h4
  -- the global dimension
  have hDc : D ^ 2 = 2 * d c ^ 2 + (d x - s) ^ 2 := by
    have h' := h.sum_S_mul_conj_S c c
    rw [sum_five hcard hnd, if_pos rfl] at h'
    simp only [hp.hone, hSca, hScb, hScx, hScc, map_mul, map_neg, map_sub, map_one,
      map_zero, hcd, map_intCast, mul_zero, add_zero] at h'
    linear_combination -h' + (d c ^ 2 + d x ^ 2 - 1) * hs2
  have hDsum : D ^ 2 = 1 + d x ^ 2 + d a ^ 2 + d b ^ 2 + d c ^ 2 := by
    rw [h.sq, sum_five hcard hnd, hp.hd1]
    ring
  -- the Verlinde formula for the products with `x`
  have hχa : S a x / d a = s := by rw [hSax, mul_div_assoc, div_self hda, mul_one]
  have hχb : S b x / d b = s := by rw [hSbx, mul_div_assoc, div_self hdb, mul_one]
  have hχc : S c x / d c = -s := by rw [hScx, mul_div_assoc, div_self hdc, mul_one]
  have hxcast : d x * (1 / d x) = 1 := by field_simp
  have key : ∀ z w, D ^ 2 * (N x z w : ℂ) * d x = s * (if z = w then D ^ 2 else 0) * d x
      + (d x - s) * d x * (d z * d w) + (1 - s * d x) * (S x z * conj (S x w))
      - 2 * s * d x * (S c z * conj (S c w)) := by
    intro z w
    have h1 := h.verlinde_conj x z w
    have h2 := h.sum_S_mul_conj_S_left z w
    rw [sum_five hcard hnd] at h1 h2
    rw [hS1, hS1, hS1, hp.hd1, div_one, hcd, hSxx, hχa, hχb, hχc] at h1
    rw [hS1, hS1, hcd] at h2
    linear_combination -d x * h1 + s * d x * h2 + (S x z * conj (S x w)) * hxcast
  have hVaa : D ^ 2 * ((N x a a : ℂ) - s) * d x = d a ^ 2 * (d x - s) ^ 2 := by
    have h' := key a a
    rw [if_pos rfl, hSxa, hSca] at h'
    simp only [map_mul, map_zero, hcd, map_intCast, mul_zero, sub_zero] at h'
    linear_combination h' - d a ^ 2 * s * d x * hs2
  have hVbb : D ^ 2 * ((N x b b : ℂ) - s) * d x = d b ^ 2 * (d x - s) ^ 2 := by
    have h' := key b b
    rw [if_pos rfl, hSxb, hScb] at h'
    simp only [map_mul, map_zero, hcd, map_intCast, mul_zero, sub_zero] at h'
    linear_combination h' - d b ^ 2 * s * d x * hs2
  have hVab : D ^ 2 * (N x a b : ℂ) * d x = d a * d b * (d x - s) ^ 2 := by
    have h' := key a b
    rw [if_neg hab', hSxa, hSxb, hSca] at h'
    simp only [map_mul, hcd, map_intCast, mul_zero, sub_zero, zero_mul, zero_add] at h'
    linear_combination h' - d a * d b * s * d x * hs2
  have hVxx : D ^ 2 * (N x x x : ℂ) * d x = (d x ^ 2 - 1) ^ 2 := by
    have h' := key x x
    rw [if_pos rfl, hSxx, hScx] at h'
    simp only [map_mul, map_neg, map_one, hcd, map_intCast, mul_one] at h'
    linear_combination h' + s * d x * hDc - 2 * d x * d c ^ 2 * s * hs2
      + (d x * s - 2 * d x ^ 2) * hs2
  have hVxa : D ^ 2 * (N x x a : ℂ) * d x = d a * (d x ^ 2 - 1) * (d x - s) := by
    have h' := key x a
    rw [if_neg hxa, hSxx, hSxa, hScx, hSca] at h'
    simp only [map_mul, map_zero, hcd, map_intCast, mul_zero, sub_zero, zero_mul, zero_add,
      one_mul] at h'
    linear_combination h' - d a * d x * hs2
  have hVxb : D ^ 2 * (N x x b : ℂ) * d x = d b * (d x ^ 2 - 1) * (d x - s) := by
    have h' := key x b
    rw [if_neg hxb, hSxx, hSxb, hScx, hScb] at h'
    simp only [map_mul, map_zero, hcd, map_intCast, mul_zero, sub_zero, zero_mul, zero_add,
      one_mul] at h'
    linear_combination h' - d b * d x * hs2
  have hVxc : D ^ 2 * (N x x c : ℂ) * d x = d c * (d x ^ 2 - 1) * (d x + s) := by
    have h' := key x c
    rw [if_neg hxc, hSxx, hSxc, hScx, hScc] at h'
    simp only [map_mul, map_neg, map_sub, map_one, hcd, map_intCast, one_mul] at h'
    linear_combination h' + d c * d x * hs2 + (2 * d x ^ 2 * s * d c - 2 * d x * d c) * hs2
  -- the label `x` is not invertible
  have hD2 : D ^ 2 * d x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hD) hdx
  have hx1 : d x ^ 2 ≠ 1 := by
    intro h1
    have hzero : ∀ {n : ℕ} {t : ℂ}, D ^ 2 * (n : ℂ) * d x = t * (d x ^ 2 - 1) → n = 0 := by
      intro n t ht
      rw [h1, sub_self, mul_zero, mul_right_comm] at ht
      exact_mod_cast (mul_eq_zero.mp ht).resolve_left hD2
    obtain ⟨z, hz1, hz⟩ := hninv
    rcases eq_or_of_card_eq_five hcard hnd z with h0 | h0 | h0 | h0 | h0
    · exact hz1 h0
    · rw [h0] at hz
      exact hz (hzero (t := d x ^ 2 - 1) (by rw [hVxx]; ring))
    · rw [h0] at hz
      exact hz (hzero (t := d a * (d x - s)) (by rw [hVxa]; ring))
    · rw [h0] at hz
      exact hz (hzero (t := d b * (d x - s)) (by rw [hVxb]; ring))
    · rw [h0] at hz
      exact hz (hzero (t := d c * (d x + s)) (by rw [hVxc]; ring))
  -- the product of `c` and `a`
  have hVca : D ^ 2 * (N c a a : ℂ) * d x = d c * d a ^ 2 * (d x - s) := by
    have h' := h.verlinde_conj c a a
    rw [sum_five hcard hnd] at h'
    rw [hS1, hS1, hp.hd1, div_one, hcd, hSxc, hSxa, hSac, hSbc, hSca] at h'
    simp only [map_mul, hcd, map_intCast, zero_div, zero_mul, mul_zero, add_zero] at h'
    have h'' : d x * (-s * d c / d x) = -s * d c := by field_simp
    linear_combination -d x * h' + s * d a * (s * d a) * h'' - d c * d a ^ 2 * hs2
      + (d a ^ 2 * d c - s * d a ^ 2 * d c) * hs2
  -- the twists
  have hT1 : θ c * (1 - s * d x * θ x + θ c * (s * d x - 1)) = γ ^ 3 * D := by
    have h' := h.theta_mul_theta_mul_sum one c
    rw [sum_five hcard hnd] at h'
    rw [hS1, hS1, hS1, hS1, hS1, hp.hd1, hp.hθ1, hcd, hSxc, hSac, hSbc, hScc] at h'
    have h'' : d c * (θ c * (1 - s * d x * θ x + θ c * (s * d x - 1)) - γ ^ 3 * D) = 0 := by
      linear_combination h'
    have h3 := (mul_eq_zero.mp h'').resolve_left hdc
    linear_combination h3
  have hT2 : θ x * θ c * (-(s * d x) + θ x + θ c * (s * d x - 1)) = γ ^ 3 * D := by
    have h' := h.theta_mul_theta_mul_sum x c
    rw [sum_five hcard hnd] at h'
    rw [hp.hone, hS1, hSxx, hSxc, hSac, hSbc, hScc, hp.hθ1] at h'
    simp only [map_mul, map_neg, hcd, map_intCast] at h'
    have h'' : d c * (θ x * θ c * (-(s * d x) + θ x + θ c * (s * d x - 1)) - γ ^ 3 * D) = 0 := by
      linear_combination -s * h' - (γ ^ 3 * D * d c) * hs2 + (d c * θ x * θ c ^ 2
        - d c * θ x * θ c ^ 2 * s * d x - d c * θ x ^ 2 * θ c + 2 * d c * γ ^ 3 * D) * hs2
    have h3 := (mul_eq_zero.mp h'').resolve_left hdc
    linear_combination h3
  have hT3 : 1 + d x ^ 2 * θ x + d a ^ 2 * θ a + d b ^ 2 * θ b + d c ^ 2 * θ c = γ ^ 3 * D := by
    rw [h.cube, sum_five hcard hnd, hp.hd1, hp.hθ1]
    ring
  have hT4 : θ x * (d x + d x * θ x + s * d a ^ 2 * θ a + s * d b ^ 2 * θ b - s * d c ^ 2 * θ c)
      = γ ^ 3 * D * d x := by
    have h' := h.theta_mul_theta_mul_sum one x
    rw [sum_five hcard hnd] at h'
    rw [hS1, hS1, hS1, hS1, hS1, hp.hd1, hp.hθ1, hcd, hSxx, hSax, hSbx, hScx] at h'
    linear_combination h'
  have habc : d a ^ 2 + d b ^ 2 = d c ^ 2 - 2 * s * d x := by
    linear_combination hDc - hDsum + hs2
  have hσx : σ (d x) * d x = 1 := by
    have h' := h.galois_dim_eq_div hσ x
    rw [hπ1, hSxx] at h'
    rw [h']
    field_simp
  -- the dimensions are real
  obtain ⟨rx, hrx⟩ := Complex.conj_eq_iff_real.mp (hcd x)
  obtain ⟨ra, hra⟩ := Complex.conj_eq_iff_real.mp (hcd a)
  obtain ⟨rb, hrb⟩ := Complex.conj_eq_iff_real.mp (hcd b)
  obtain ⟨rc, hrc⟩ := Complex.conj_eq_iff_real.mp (hcd c)
  obtain ⟨rD, hrD⟩ := Complex.conj_eq_iff_real.mp h.conj_D
  rw [hrx] at hdx hx1 hσx
  rw [hra] at hda
  rw [hrb] at hdb
  rw [hrc] at hdc
  rw [hrD] at hD
  rw [hrx, hrc, hrD] at hDc
  rw [hrx, hra, hrb, hrc] at habc hT3 hT4
  rw [hrx, hra, hrD] at hVaa
  rw [hrx, hrb, hrD] at hVbb
  rw [hrx, hra, hrb, hrD] at hVab
  rw [hrx, hra, hrc, hrD] at hVca
  rw [hrx] at hT1 hT2
  obtain ⟨mx, hmx, hθx⟩ := h.twist x
  obtain ⟨ma, hma, hθa⟩ := h.twist a
  obtain ⟨mb, hmb, hθb⟩ := h.twist b
  obtain ⟨mc, hmc, hθc⟩ := h.twist c
  have hrD0 : rD ≠ 0 := by exact_mod_cast hD
  exact false_of_swap_mixed (s := s) hs (x := rx) (a := ra) (b := rb) (c := rc) (E := rD ^ 2)
    (nxa := N x a a) (nxb := N x b b) (nab := N x a b) (nca := N c a a) (p := γ ^ 3 * D)
    (σ := σ) (by exact_mod_cast hdx) (by exact_mod_cast hda) (by exact_mod_cast hdb)
    (by exact_mod_cast hdc) (by exact_mod_cast hx1) (by positivity) (by exact_mod_cast hDc)
    (by exact_mod_cast habc) (by exact_mod_cast hVaa) (by exact_mod_cast hVbb)
    (by exact_mod_cast hVab) (by exact_mod_cast hVca) hT1 hT2 hT3 hT4 hmx hθx hma hθa hmb hθb
    hmc hθc hσx

/-- With five labels, no Galois permutation exchanges the unit with a label `x` and fixes the
other labels `a`, `b`, `c` with the same sign. -/
private theorem false_of_swap_of_sign_eq (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) (hnd : [one, x, a, b, c].Nodup)
    {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ} (hε : ∀ y, ε y = 1 ∨ ε y = -1)
    (hσ : ∀ u y, σ (S u y / D) = ε u * (S (π u) y / D)) (hπ1 : π one = x) (hπx : π x = one)
    (hπa : π a = a) (hπb : π b = b) (hπc : π c = c) (hab : ε a = ε b) (hac : ε a = ε c) :
    False := by
  have hp := h.pre
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨h1x, h1a, h1b, h1c⟩, ⟨hxa, hxb, hxc⟩, ⟨hab', hac'⟩, hbc'⟩ := hnd'
  have hD := h.D_ne_zero
  have hdx := hp.hd x
  have hda := hp.hd a
  have hdb := hp.hd b
  have hdc := hp.hd c
  have hsign : ∀ y, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ε one * ε y = s := by
    intro y
    rcases hε one with h1 | h1 <;> rcases hε y with h2 | h2 <;> rw [h1, h2]
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
    · exact ⟨1, Or.inl rfl, by norm_num⟩
  obtain ⟨s, hs, hsa⟩ := hsign a
  obtain ⟨t, ht, htx⟩ := hsign x
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the row of `x`
  have hrow := h.galois_S_one hε hσ
  rw [hπ1] at hrow
  have hSxa : S x a = s * d a := by rw [hrow, hπa, hsa]
  have hSxb : S x b = s * d b := by rw [hrow, hπb, ← hab, hsa]
  have hSxc : S x c = s * d c := by rw [hrow, hπc, ← hac, hsa]
  have hSxx : S x x = t := by rw [hrow, hπx, hp.hd1, mul_one, htx]
  have hS1 : ∀ y, S one y = d y := fun y => by rw [hp.hsymm, hp.hone]
  have hSax : S a x = s * d a := by rw [hp.hsymm, hSxa]
  have hSbx : S b x = s * d b := by rw [hp.hsymm, hSxb]
  have hScx : S c x = s * d c := by rw [hp.hsymm, hSxc]
  have hcd := h.conj_dim
  -- the dimensions are real
  obtain ⟨rx, hrx⟩ := Complex.conj_eq_iff_real.mp (hcd x)
  obtain ⟨ra, hra⟩ := Complex.conj_eq_iff_real.mp (hcd a)
  obtain ⟨rb, hrb⟩ := Complex.conj_eq_iff_real.mp (hcd b)
  obtain ⟨rc, hrc⟩ := Complex.conj_eq_iff_real.mp (hcd c)
  have hrx0 : rx ≠ 0 := by
    rintro rfl
    exact hdx (by rw [hrx]; simp)
  have hra0 : ra ≠ 0 := by
    rintro rfl
    exact hda (by rw [hra]; simp)
  have hrb0 : rb ≠ 0 := by
    rintro rfl
    exact hdb (by rw [hrb]; simp)
  have hrc0 : rc ≠ 0 := by
    rintro rfl
    exact hdc (by rw [hrc]; simp)
  -- the entry `S x x` is one
  have hO : d x * (1 + t) + s * (d a ^ 2 + d b ^ 2 + d c ^ 2) = 0 := by
    have h' := h.sum_dim_mul_S x
    rw [sum_five hcard hnd, if_neg (Ne.symm h1x), hS1, hp.hd1, hSxx, hSax, hSbx, hScx] at h'
    linear_combination h'
  have ht1 : t = 1 := by
    rcases ht with rfl | rfl
    · rfl
    · exfalso
      have h' : (s : ℂ) * (d a ^ 2 + d b ^ 2 + d c ^ 2) = 0 := by
        push_cast at hO
        linear_combination hO
      have h'' : d a ^ 2 + d b ^ 2 + d c ^ 2 = 0 := by
        linear_combination (s : ℂ) * h' - (d a ^ 2 + d b ^ 2 + d c ^ 2) * hs2
      rw [hra, hrb, hrc] at h''
      have h3 : ra ^ 2 + rb ^ 2 + rc ^ 2 = 0 := by exact_mod_cast h''
      have h4 : 0 < ra ^ 2 := by positivity
      nlinarith [sq_nonneg rb, sq_nonneg rc]
  subst ht1
  simp only [Int.cast_one] at hO hSxx
  have hsum : d a ^ 2 + d b ^ 2 + d c ^ 2 = -2 * s * d x := by
    linear_combination (s : ℂ) * hO - (d a ^ 2 + d b ^ 2 + d c ^ 2) * hs2
  have hDx : D ^ 2 = (d x - s) ^ 2 := by
    rw [h.sq, sum_five hcard hnd, hp.hd1]
    linear_combination hsum - hs2
  -- the Verlinde formula
  have hχa : S a x / d a = s := by rw [hSax, mul_div_assoc, div_self hda, mul_one]
  have hχb : S b x / d b = s := by rw [hSbx, mul_div_assoc, div_self hdb, mul_one]
  have hχc : S c x / d c = s := by rw [hScx, mul_div_assoc, div_self hdc, mul_one]
  have hxcast : d x * (1 / d x) = 1 := by field_simp
  have key : ∀ r, S x r = s * d r → ((N x r r : ℂ) - s) * d x = d r ^ 2 := by
    intro r hr
    have h1 := h.verlinde_conj x r r
    have h2 := h.sum_S_mul_conj_S_left r r
    rw [sum_five hcard hnd] at h1 h2
    rw [hS1, hS1, hp.hd1, div_one, hcd, hSxx, hχa, hχb, hχc, hr] at h1
    rw [hS1, hcd, hr, if_pos rfl] at h2
    simp only [map_mul, hcd, map_intCast] at h1 h2
    have h3 : D ^ 2 * (((N x r r : ℂ) - s) * d x - d r ^ 2) = 0 := by
      rw [hDx] at h1 h2 ⊢
      linear_combination -d x * h1 + s * d x * h2 + d r ^ 2 * s ^ 2 * hxcast
        - d r ^ 2 * s * d x * hs2
    have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hD)
    linear_combination h4
  have h1 := key a hSxa
  have h2 := key b hSxb
  have h3 := key c hSxc
  rw [hrx, hra] at h1
  rw [hrx, hrb] at h2
  rw [hrx, hrc] at h3
  rw [hrx, hra, hrb, hrc] at hsum
  exact false_of_swap_eq hs hrx0 hra0 hrb0 hrc0 (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3) (by exact_mod_cast hsum)

end Five

/-- **Rank five, a Galois transposition.**  Modular data with five labels in which the unit is
the only invertible label have no Galois permutation that exchanges the unit with another label
and fixes the three remaining labels. -/
theorem false_of_card_eq_five_of_swap (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0)
    {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ} (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (hπ1 : π one ≠ one)
    (hπ : ∀ y, y ≠ one → y ≠ π one → π y = y) : False := by
  obtain ⟨x, hx⟩ : ∃ x, π one = x := ⟨_, rfl⟩
  have hx1 : x ≠ one := hx ▸ hπ1
  rw [hx] at hπ
  -- the three other labels
  obtain ⟨a, b, c, hnd⟩ : ∃ a b c, [one, x, a, b, c].Nodup := by
    have hc : ((univ.erase one).erase x).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hx1, mem_univ x⟩), card_erase_of_mem (mem_univ one),
        card_univ, hcard]
    obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := card_eq_three.mp hc
    have hmem : ∀ z, z ∈ (univ.erase one).erase x ↔ z = a ∨ z = b ∨ z = c := fun z => by
      rw [habc]
      simp
    simp only [mem_erase, mem_univ, and_true] at hmem
    have ha := (hmem a).mpr (Or.inl rfl)
    have hb := (hmem b).mpr (Or.inr (Or.inl rfl))
    have hc' := (hmem c).mpr (Or.inr (Or.inr rfl))
    refine ⟨a, b, c, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hx1.symm, ha.2.symm, hb.2.symm, hc'.2.symm⟩, ⟨ha.1.symm, hb.1.symm, hc'.1.symm⟩,
      ⟨hab, hac⟩, hbc⟩
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨h1x, h1a, h1b, h1c⟩, ⟨hxa, hxb, hxc⟩, ⟨hab, hac⟩, hbc⟩ := hnd'
  have hπa : π a = a := hπ a (Ne.symm h1a) (Ne.symm hxa)
  have hπb : π b = b := hπ b (Ne.symm h1b) (Ne.symm hxb)
  have hπc : π c = c := hπ c (Ne.symm h1c) (Ne.symm hxc)
  have hπx : π x = one := by
    rcases eq_or_of_card_eq_five hcard hnd (π x) with h0 | h0 | h0 | h0 | h0
    · exact h0
    · exact absurd (π.injective (h0.trans hx.symm)) hx1
    · exact absurd (π.injective (h0.trans hπa.symm)) hxa
    · exact absurd (π.injective (h0.trans hπb.symm)) hxb
    · exact absurd (π.injective (h0.trans hπc.symm)) hxc
  -- the label `x` is self-dual
  have hdual : dual x = x := by
    have hεc : ∀ y, conj (ε y) = ε y := fun y => by
      rcases hε y with h' | h' <;> rw [h'] <;> simp
    refine h.div_dim_injective (funext fun y => ?_)
    have h' := h.galois_S_one hε hσ y
    rw [hx] at h'
    change S (dual x) y / d (dual x) = S x y / d x
    rw [h.pre.hddual, ← h.S_dual_right, ← h.conj_S, h', map_mul, map_mul, hεc, hεc, h.conj_dim]
  have hninvx : ∃ z, z ≠ one ∧ N x x z ≠ 0 := by
    have h' := hninv x hx1
    rwa [hdual] at h'
  -- the signs of the three other labels
  by_cases h1 : ε a = ε b
  · by_cases h2 : ε a = ε c
    · exact false_of_swap_of_sign_eq h hcard hnd hε hσ hx hπx hπa hπb hπc h1 h2
    · exact false_of_swap_of_sign_ne h hcard hnd hninvx hε hσ hx hπa hπb hπc h1 h2
  · by_cases h2 : ε a = ε c
    · have hnd2 : [one, x, a, c, b].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨h1x, h1a, h1c, h1b⟩, ⟨hxa, hxc, hxb⟩, ⟨hac, hab⟩, Ne.symm hbc⟩
      exact false_of_swap_of_sign_ne h hcard hnd2 hninvx hε hσ hx hπa hπc hπb h2 h1
    · have h3 : ε b = ε c := by
        rcases hε a with ha' | ha' <;> rcases hε b with hb' | hb' <;> rcases hε c with hc' | hc'
        all_goals first
          | exact absurd (ha'.trans hb'.symm) h1
          | exact absurd (ha'.trans hc'.symm) h2
          | exact hb'.trans hc'.symm
      have hnd3 : [one, x, b, c, a].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨h1x, h1b, h1c, h1a⟩, ⟨hxb, hxc, hxa⟩, ⟨hbc, Ne.symm hab⟩, Ne.symm hac⟩
      exact false_of_swap_of_sign_ne h hcard hnd3 hninvx hε hσ hx hπb hπc hπa h3 (Ne.symm h1)

end ModularData.IsCongruenceData
